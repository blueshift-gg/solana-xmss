use serde_json::Value;
use std::vec::Vec;

use solana_winternitz::{
    SALT_LEN, TARGET_SUM,
    hazmat::{Leaves, sample_salt},
    primitives::ELEMENT_LEN,
};

/// The default encoding and the length of its chain elements.
type Sum = crate::TargetSum<TARGET_SUM>;
const ELEMENTS_LEN: usize = <Sum as crate::Encoding>::ELEMENTS_LEN;

use crate::hazmat::{RawKey, SEED_LEN, SecretKey};
use crate::{
    Error, Keccak256, LEAVES, MESSAGE_LEN, PARAMETER_LEN, PUBLIC_KEY_LEN, SIGNATURE_LEN,
    SigningError, SigningKey, VerifyingKey,
};

type Tree = SecretKey<Keccak256, Sum>;

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn to_hex(b: &[u8]) -> std::string::String {
    b.iter().map(|x| std::format!("{x:02x}")).collect()
}

/// Public test seeds only.
fn seed(tag: u8) -> [u8; SEED_LEN] {
    [tag; SEED_LEN]
}

fn key(tag: u8) -> Tree {
    Tree::from_seed(&seed(tag))
}

/// The first accepted counter, LE32 padded to 25 bytes.
fn salt(parameter: &[u8; PARAMETER_LEN], leaf: u32, message: &[u8; MESSAGE_LEN]) -> [u8; SALT_LEN] {
    let mut counter = 0u32;
    sample_salt::<crate::Keccak256, Sum>(parameter, leaf, message, |salt| {
        salt.fill(0);
        salt[..4].copy_from_slice(&counter.to_le_bytes());
        counter += 1;
        Ok(())
    })
    .unwrap()
    .try_into()
    .unwrap()
}

/// A salt whose digest misses the target sum, so encoding refuses it.
fn bad_salt(parameter: &[u8; PARAMETER_LEN], leaf: u32, m: &[u8; MESSAGE_LEN]) -> [u8; SALT_LEN] {
    (0u32..)
        .find_map(|counter| {
            let mut salt = [0xa5; SALT_LEN];
            salt[..4].copy_from_slice(&counter.to_le_bytes());
            <Sum as crate::Encoding>::encode::<crate::Keccak256>(parameter, leaf, &salt, m)
                .is_none()
                .then_some(salt)
        })
        .unwrap()
}

fn sign(key: &Tree, leaf: u32, message: &[u8; MESSAGE_LEN]) -> Vec<u8> {
    key.sign_with_salt(leaf, message, &salt(key.parameter(), leaf, message))
        .unwrap()
}

/// Pad a test tag to the fixed message length.
fn message(tag: &[u8]) -> [u8; MESSAGE_LEN] {
    let mut m = [0u8; MESSAGE_LEN];
    m[..tag.len()].copy_from_slice(tag);
    m
}

fn temp_dir(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(std::format!("solana-xmss-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn encodings_have_their_documented_sizes() {
    assert_eq!(PUBLIC_KEY_LEN, 50);
    assert_eq!(SIGNATURE_LEN, 1437);
    assert_eq!(SIGNATURE_LEN, 4 + SALT_LEN + ELEMENTS_LEN + 8 * ELEMENT_LEN);
}

/// An independent implementation checks the hash layouts and verification path.
#[test]
fn reference_signatures_verify() {
    let vectors: Value = serde_json::from_str(include_str!("../tests/hash-sig.json")).unwrap();
    let field = |v: &Value, k: &str| hex(v[k].as_str().unwrap());
    let pk = VerifyingKey::try_from(field(&vectors, "public_key").as_slice()).unwrap();
    let cases = vectors["signatures"].as_array().unwrap();
    assert!(!cases.is_empty());
    for v in cases {
        let leaf = v["leaf"].as_u64().unwrap() as u32;
        let message: [u8; MESSAGE_LEN] = field(v, "message").try_into().unwrap();
        let mut bytes = leaf.to_be_bytes().to_vec();
        bytes.extend(field(v, "salt"));
        bytes.extend(field(v, "elements"));
        bytes.extend(field(v, "path"));
        assert_eq!(pk.verify(&message, &bytes), Ok(leaf));
        let mut other = message;
        other[0] ^= 1;
        assert_eq!(pk.verify(&other, &bytes), Err(Error::InvalidSignature));
    }
}

/// Another hash is another scheme: its tree signs and verifies on its own, and a
/// key of a different scheme with the same bytes refuses its signatures.
#[test]
fn schemes_do_not_mix() {
    use crate::{Sha256, generic};
    let sk = SecretKey::<Sha256, crate::TargetSum<300>>::from_seed(&seed(9));
    let pk = sk.verifying_key();
    let m = message(b"schemes");
    let mut counter = 0u64;
    let sig = sk
        .sign(7, &m, |salt| {
            counter += 1;
            salt.fill(0);
            salt[..8].copy_from_slice(&counter.to_le_bytes());
            Ok(())
        })
        .unwrap();
    assert_eq!(pk.verify(&m, &sig), Ok(7));
    let bytes = *pk.as_bytes();
    for refused in [
        generic::VerifyingKey::<Sha256, crate::TargetSum<301>>::from(bytes).verify(&m, &sig),
        generic::VerifyingKey::<Keccak256, crate::TargetSum<300>>::from(bytes).verify(&m, &sig),
    ] {
        assert_eq!(refused, Err(Error::InvalidSignature));
    }

    // The tree over classical Winternitz: no salt, and a longer signature.
    type Classical = crate::Checksum<4>;
    let sk = SecretKey::<Sha256, Classical>::from_seed(&seed(9));
    let pk = sk.verifying_key();
    let sig = sk.sign(200, &m, |_| Ok(())).unwrap();
    assert_eq!(sig.len(), crate::signature_len::<Classical>());
    assert_eq!(pk.verify(&m, &sig), Ok(200));
    let mut tampered = sig.clone();
    *tampered.last_mut().unwrap() ^= 1;
    assert_eq!(pk.verify(&m, &tampered), Err(Error::InvalidSignature));
    assert_eq!(
        pk.verify(&message(b"other"), &sig),
        Err(Error::InvalidSignature)
    );
}

#[test]
fn roundtrip_every_leaf() {
    let sk = key(3);
    let pk = sk.verifying_key();
    for leaf in 0..LEAVES {
        let m = message(&leaf.to_le_bytes());
        let sig = sign(&sk, leaf, &m);
        assert_eq!(pk.verify(&m, &sig), Ok(leaf));
    }
    for leaf in [LEAVES, LEAVES + 1, u32::MAX] {
        let m = message(b"bounds");
        assert!(sk.sign_with_salt(leaf, &m, &[0; SALT_LEN]).is_none());
        let mut sig = [0; SIGNATURE_LEN];
        sig[..4].copy_from_slice(&leaf.to_be_bytes());
        assert_eq!(pk.verify(&m, &sig), Err(Error::InvalidSignature));
    }
}

/// The tree's leaf-0 one-time signature, alone or relabelled, is no tree
/// signature, and the tree's is no one-time signature under its key bytes.
#[test]
fn one_time_and_tree_signatures_are_not_interchangeable() {
    let tree = key(4);
    let m = message(b"cross");
    let accepted = salt(tree.parameter(), 0, &m);
    let once_sig = Leaves::<Keccak256, Sum>::new(&seed(4), 8)
        .sign(0, &m, &accepted)
        .unwrap();
    let tree_sig = sign(&tree, 0, &m);

    // Same chains, salt and elements; only the tree's path differs.
    let mut relabelled = [0; SIGNATURE_LEN];
    relabelled[4..PATH_START].copy_from_slice(&once_sig);
    assert_eq!(&relabelled[..PATH_START], &tree_sig[..PATH_START]);
    assert_eq!(
        tree.verifying_key().verify(&m, &relabelled),
        Err(Error::InvalidSignature)
    );
    assert_eq!(
        solana_winternitz::VerifyingKey::from(*tree.verifying_key().as_bytes())
            .verify(&m, &tree_sig[4..PATH_START]),
        Err(Error::InvalidSignature)
    );
}

const PATH_START: usize = 4 + SALT_LEN + ELEMENTS_LEN;

#[test]
fn tampering_is_rejected() {
    let m = message(b"tamper");
    let sk = key(2);
    let pk = sk.verifying_key();
    let sig = sign(&sk, 77, &m);
    for i in 0..SIGNATURE_LEN {
        let mut t = sig.clone();
        t[i] ^= 1;
        assert_eq!(pk.verify(&m, &t), Err(Error::InvalidSignature), "byte {i}");
    }
    for i in 0..PUBLIC_KEY_LEN {
        let mut p = *pk.as_bytes();
        p[i] ^= 1;
        assert_eq!(
            VerifyingKey::from(p).verify(&m, &sig),
            Err(Error::InvalidSignature)
        );
    }
    assert_eq!(pk.verify(&m, &sig[1..]), Err(Error::InvalidLength));
}

#[test]
fn signer_allocates_leaves() {
    let dir = temp_dir("signer");
    let path = dir.join("tree.key");
    let (a, b) = (message(b"a"), message(b"b"));
    let mut signer = SigningKey::create(&path, &seed(1), 0).unwrap();
    let pk = signer.verifying_key();
    assert_eq!(pk, key(1).verifying_key());
    let sig_a = signer.sign(&a).unwrap();
    assert_eq!(pk.verify(&a, &sig_a), Ok(0));
    assert_eq!(signer.sign(&a).unwrap(), sig_a);
    let sig_b = signer.sign(&b).unwrap();
    assert_eq!(pk.verify(&b, &sig_b), Ok(1));
    assert_eq!(signer.remaining(), LEAVES - 2);
    drop(signer);

    let mut signer = SigningKey::open(&path).unwrap();
    assert_eq!(signer.verifying_key(), pk);
    assert_eq!(signer.sign(&b).unwrap(), sig_b);
    drop(signer);
    assert!(matches!(
        solana_winternitz::SigningKey::open(&path),
        Err(SigningError::Corrupt)
    ));

    // Restored from its seed after the chain accepted leaf 1.
    let restored = dir.join("restored.key");
    let mut signer = SigningKey::create(&restored, &seed(1), 2).unwrap();
    assert_eq!(pk.verify(&a, &signer.sign(&a).unwrap()), Ok(2));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Seed-derived keys and accepted salts pin signing in both languages.
#[test]
fn sampled_vectors_are_reproduced() {
    let vectors: Value = serde_json::from_str(include_str!("../tests/sampled.json")).unwrap();
    let sk = key(7);
    let pk =
        VerifyingKey::try_from(hex(vectors["public_key"].as_str().unwrap()).as_slice()).unwrap();
    assert_eq!(sk.verifying_key(), pk);
    for v in vectors["signatures"].as_array().unwrap() {
        let leaf = v["leaf"].as_u64().unwrap() as u32;
        let m = message(&leaf.to_le_bytes());
        let sig = hex(v["signature"].as_str().unwrap());
        assert_eq!(sign(&sk, leaf, &m), sig);
        assert_eq!(pk.verify(&m, &sig), Ok(leaf));
    }
}

/// Regenerate `tests/sampled.json`.
#[test]
#[ignore]
fn regenerate_sampled_vectors() {
    let sk = key(7);
    // Complementary leaf bits exercise both path orientations at every level.
    let signatures: Vec<Value> = [127, 128u32].into_iter().map(|leaf| {
        serde_json::json!({ "leaf": leaf, "signature": to_hex(&sign(&sk, leaf, &message(&leaf.to_le_bytes()))) })
    }).collect();
    std::fs::write("tests/sampled.json", serde_json::to_string_pretty(&serde_json::json!({
        "test_inputs": "Public test data only: the tree of seed 0x07 repeated 32 times; message = leaf LE32 padded to 32 bytes; salt = first accepted counter LE32 padded to 25 bytes.",
        "public_key": to_hex(sk.verifying_key().as_bytes()), "signatures": signatures,
    })).unwrap() + "\n").unwrap();
}

#[test]
fn sdk_encoding_contract() {
    let key = VerifyingKey::from([7; PUBLIC_KEY_LEN]);
    assert_eq!(VerifyingKey::try_from(&key.as_bytes()[..]), Ok(key));
    assert_eq!(
        VerifyingKey::try_from(&[0u8; 49][..]),
        Err(Error::InvalidLength)
    );
    let m = [0; MESSAGE_LEN];
    assert_eq!(
        key.verify(&m, &[0; SIGNATURE_LEN]),
        Err(Error::InvalidSignature)
    );
    assert_eq!(key.verify(&m, &[0; 1040]), Err(Error::InvalidLength));
}

/// Verify-only known answers, checked byte for byte by the Rust and
/// TypeScript verifiers: valid signatures at both ends of the tree and
/// mutations each verifier must refuse.
#[test]
fn verify_vectors() {
    let vectors: Value = serde_json::from_str(include_str!("../tests/vectors.json")).unwrap();
    let pk =
        VerifyingKey::try_from(hex(vectors["public_key"].as_str().unwrap()).as_slice()).unwrap();
    let cases = vectors["cases"].as_array().unwrap();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let m: [u8; MESSAGE_LEN] = hex(case["message"].as_str().unwrap()).try_into().unwrap();
        let sig = hex(case["signature"].as_str().unwrap());
        let expected = if case["valid"].as_bool().unwrap() {
            Ok(())
        } else {
            Err(Error::InvalidSignature)
        };
        assert_eq!(pk.verify(&m, &sig).map(|_| ()), expected, "{name}");
    }
    assert_eq!(cases.len(), 11);
}

/// Regenerate `tests/vectors.json`.
#[test]
#[ignore]
fn regenerate_verify_vectors() {
    fn case(name: &str, m: &[u8; MESSAGE_LEN], sig: &[u8], valid: bool) -> Value {
        serde_json::json!({ "name": name, "message": to_hex(m), "signature": to_hex(sig), "valid": valid })
    }
    let tree = key(7);
    let tree_pk = tree.verifying_key();
    let mut cases: Vec<Value> = [0u32, 1, 127, 128, 254, 255]
        .into_iter()
        .map(|leaf| {
            let m = message(&leaf.to_le_bytes());
            case(
                &std::format!("valid at leaf {leaf}"),
                &m,
                &sign(&tree, leaf, &m),
                true,
            )
        })
        .collect();
    let m = message(&0u32.to_le_bytes());
    let leaf0 = sign(&tree, 0, &m);
    let mut wrong_leaf = leaf0.clone();
    wrong_leaf[..4].copy_from_slice(&1u32.to_be_bytes());
    let mut out_of_range = leaf0.clone();
    out_of_range[..4].copy_from_slice(&LEAVES.to_be_bytes());
    let mut bad_sum = leaf0.clone();
    bad_sum[4..4 + SALT_LEN].copy_from_slice(&bad_salt(tree_pk.parameter(), 0, &m));
    let m255 = message(&255u32.to_le_bytes());
    let mut path = sign(&tree, 255, &m255);
    *path.last_mut().unwrap() ^= 1;
    let mut other = m;
    other[0] ^= 1;
    cases.extend([
        case(
            "leaf 0 signature relabelled as leaf 1",
            &m,
            &wrong_leaf,
            false,
        ),
        case("leaf 256 is out of range", &m, &out_of_range, false),
        case("salt misses the target sum", &m, &bad_sum, false),
        case("top authentication path byte flipped", &m255, &path, false),
        case("other message", &other, &leaf0, false),
    ]);
    std::fs::write(
        "tests/vectors.json",
        serde_json::to_string_pretty(&serde_json::json!({
            "test_inputs": "Public test data only, as tests/sampled.json: the tree of seed 0x07 repeated 32 times; salt = first accepted counter LE32 padded to 25 bytes. Every invalid case must fail verification.",
            "public_key": to_hex(tree_pk.as_bytes()),
            "cases": cases,
        }))
        .unwrap()
            + "\n",
    )
    .unwrap();
}

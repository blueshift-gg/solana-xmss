//! Raw signing with caller-managed leaf usage.
//!
//! Prefer [`crate::SigningKey`]. A raw key permits signing the same leaf
//! repeatedly. The caller must enforce one attempt per leaf and persist its
//! allocation before releasing a signature; importing secrets does not
//! restore that usage state.
//!
//! [`RawKey::generate`] is Construction 3 Gen; [`RawKey::sign_at`] samples a
//! salt and signs. [`RawKey::sign_at_with_salt`] only reproduces a signature
//! from an already accepted salt, as stored in a retry record.

pub use solana_winternitz::hazmat::RawKey;
use solana_winternitz::{
    TARGET_SUM,
    hazmat::Secrets,
    primitives::{self, ELEMENT_LEN, Node},
};

use crate::{
    Error, HEIGHT, Hash, Keccak256, LEAVES, MESSAGE_LEN, PARAMETER_LEN, TargetSum, TreeEncoding,
    generic::VerifyingKey,
};

/// The raw key of the default scheme: Keccak-256 with target sum 388.
pub type SecretKey = key::SecretKey<Keccak256, TargetSum<TARGET_SUM>>;

pub(crate) mod key {
    use super::*;

    /// Construction 3 key generation and signing with caller-managed leaf
    /// allocation, through [`RawKey`]. Caches the Merkle tree; use
    /// [`crate::SigningKey`] for durable usage state.
    pub struct SecretKey<H, E> {
        hash: core::marker::PhantomData<H>,
        secrets: Secrets<E>,
        /// Level-major: leaves first, root last.
        nodes: [Node; 2 * LEAVES as usize - 1],
    }

    impl<H: Hash, E: TreeEncoding> SecretKey<H, E> {
        /// Where level `l` starts in `nodes`.
        const fn level(l: usize) -> usize {
            2 * LEAVES as usize - (2 << (HEIGHT - l))
        }
    }

    impl<H: Hash, E: TreeEncoding> RawKey for SecretKey<H, E> {
        type Hash = H;
        type Encoding = E;
        type Signature = E::TreeSignature;
        type VerifyingKey = VerifyingKey<H, E>;
        const LEAVES: u32 = LEAVES;
        const HEIGHT: u8 = HEIGHT as u8;

        fn from_secrets(secrets: &[u8], parameter: [u8; PARAMETER_LEN]) -> Result<Self, Error> {
            let secrets = Secrets::from_bytes(LEAVES, secrets, parameter)?;
            let mut nodes = [[0u8; ELEMENT_LEN]; 2 * LEAVES as usize - 1];
            for leaf in 0..LEAVES {
                nodes[leaf as usize] = secrets.leaf::<H>(leaf);
            }
            for l in 1..=HEIGHT {
                for i in 0..(LEAVES as usize >> l) {
                    let child = Self::level(l - 1) + 2 * i;
                    nodes[Self::level(l) + i] = primitives::node::<H>(
                        &parameter,
                        l as u8,
                        i as u32,
                        &nodes[child],
                        &nodes[child + 1],
                    );
                }
            }
            Ok(Self {
                hash: core::marker::PhantomData,
                secrets,
                nodes,
            })
        }

        fn secrets(&self) -> &[u8] {
            self.secrets.as_bytes()
        }

        fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.secrets.parameter()
        }

        /// `root ‖ P`.
        fn verifying_key(&self) -> VerifyingKey<H, E> {
            VerifyingKey::new(&self.nodes[Self::level(HEIGHT)], self.secrets.parameter())
        }

        fn sign_at_with_salt(
            &self,
            leaf: u32,
            message: &[u8; MESSAGE_LEN],
            salt: &[u8],
        ) -> Option<E::TreeSignature> {
            let mut signature = leaf.to_be_bytes().to_vec();
            signature.extend(self.secrets.sign::<H>(leaf, message, salt)?);
            for l in 0..HEIGHT {
                let sibling = ((leaf as usize) >> l) ^ 1;
                signature.extend(self.nodes[Self::level(l) + sibling]);
            }
            E::TreeSignature::try_from(&signature).ok()
        }
    }
}

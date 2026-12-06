#![doc = include_str!("../README.md")]
#![no_std]
#![deny(missing_docs, clippy::undocumented_unsafe_blocks)]

use core::marker::PhantomData;

use solana_winternitz::{
    TARGET_SUM,
    primitives::{self, ELEMENT_LEN},
};

pub use solana_winternitz::{
    Checksum, Encoding, Error, Hash, Keccak256, MESSAGE_LEN, PARAMETER_LEN, Sha256, TargetSum,
};

#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
extern crate std;
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub mod hazmat;
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub use solana_winternitz::SigningError;

#[cfg(test)]
mod tests;

/// Tree height `h`.
pub const HEIGHT: usize = 8;
/// Maximum signing attempts per key.
pub const LEAVES: u32 = 1 << HEIGHT;
/// `pk = (root, P)` of Construction 3.
pub const PUBLIC_KEY_LEN: usize = ELEMENT_LEN + PARAMETER_LEN;
/// `(ep, ρ, σ_OTS, path_ep)` of Construction 3 under encoding `E`, `ep` as u32
/// big-endian.
pub const fn signature_len<E: Encoding>() -> usize {
    LEAF_LEN + E::SIGNATURE_LEN + HEIGHT * ELEMENT_LEN
}
/// The default scheme's signature length, 1,437 bytes.
pub const SIGNATURE_LEN: usize = signature_len::<TargetSum<TARGET_SUM>>();

const LEAF_LEN: usize = 4;

/// The default scheme's key file: Definition 8 signing state, exclusively locked.
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub type SigningKey =
    solana_winternitz::hazmat::SigningKey<hazmat::SecretKey<Keccak256, TargetSum<TARGET_SUM>>>;

/// The public key of the default scheme: Keccak-256 with target sum 388.
pub type VerifyingKey = generic::VerifyingKey<Keccak256, TargetSum<TARGET_SUM>>;

/// The tree over any [`Hash`] and [`Encoding`], as in `solana_winternitz::generic`:
/// a key of one scheme is a different type from a key of another, and neither a
/// key nor a signature carries over.
pub mod generic {
    use super::*;

    /// `root ‖ P`, 50 bytes, of the tree over hash `H` and encoding `E`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct VerifyingKey<H, E>([u8; PUBLIC_KEY_LEN], PhantomData<(H, E)>);

    impl<H, E> VerifyingKey<H, E> {
        /// The encoded bytes.
        pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_LEN] {
            &self.0
        }
    }

    impl<H, E> From<[u8; PUBLIC_KEY_LEN]> for VerifyingKey<H, E> {
        /// Wrap an encoding. Validity is checked by verification.
        fn from(bytes: [u8; PUBLIC_KEY_LEN]) -> Self {
            Self(bytes, PhantomData)
        }
    }

    impl<H, E> TryFrom<&[u8]> for VerifyingKey<H, E> {
        type Error = Error;
        /// Copy an encoding, after checking its exact length.
        fn try_from(bytes: &[u8]) -> Result<Self, Error> {
            Ok(Self(
                bytes.try_into().map_err(|_| Error::InvalidLength)?,
                PhantomData,
            ))
        }
    }

    impl<H: Hash, E: Encoding> VerifyingKey<H, E> {
        /// Verify the chains and authentication path of a signature,
        /// [`signature_len`] bytes, over an application-supplied 32-byte digest
        /// (Construction 3, Ver), and return the leaf it was signed at.
        /// Stateless: the application must refuse leaves it has already accepted.
        #[inline]
        pub fn verify(&self, digest: &[u8; MESSAGE_LEN], signature: &[u8]) -> Result<u32, Error> {
            if signature.len() != signature_len::<E>() {
                return Err(Error::InvalidLength);
            }
            let (leaf, rest) = signature.split_at(LEAF_LEN);
            let leaf = u32::from_be_bytes(leaf.try_into().unwrap());
            if leaf >= LEAVES {
                return Err(Error::InvalidSignature);
            }
            let (one_time, path) = rest.split_at(E::SIGNATURE_LEN);
            let (salt, elements) = one_time.split_at(E::SALT_LEN);
            let parameter = self.parameter();
            let mut current = primitives::leaf::<H, E>(parameter, leaf, salt, elements, digest)
                .ok_or(Error::InvalidSignature)?;
            for i in 0..HEIGHT {
                let sibling = (&path[i * ELEMENT_LEN..][..ELEMENT_LEN])
                    .try_into()
                    .unwrap();
                let level = i as u8 + 1;
                let index = leaf >> level;
                current = if (leaf >> (level - 1)) & 1 == 0 {
                    primitives::node::<H>(parameter, level, index, &current, sibling)
                } else {
                    primitives::node::<H>(parameter, level, index, sibling, &current)
                };
            }
            if current == self.0[..ELEMENT_LEN] {
                Ok(leaf)
            } else {
                Err(Error::InvalidSignature)
            }
        }

        /// The public parameter `P`.
        #[inline(always)]
        pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.0[ELEMENT_LEN..].try_into().unwrap()
        }
    }
}

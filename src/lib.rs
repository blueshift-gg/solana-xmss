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
/// The default scheme's signature length.
pub const SIGNATURE_LEN: usize = signature_len::<TargetSum<TARGET_SUM>>();

const LEAF_LEN: usize = 4;

/// An [`Encoding`] the tree signs with: it names the tree's signature type,
/// [`generic::Signature`] at [`signature_len`].
pub trait TreeEncoding: Encoding {
    /// `ep ‖ ρ ‖ σ_OTS ‖ path`.
    type TreeSignature: Copy + AsRef<[u8]> + AsMut<[u8]> + for<'a> TryFrom<&'a [u8]>;
}

// Every target sum has the default's length; a generic `T` cannot name it.
impl<const T: u16> TreeEncoding for TargetSum<T> {
    type TreeSignature = generic::Signature<SIGNATURE_LEN>;
}
impl TreeEncoding for Checksum<4> {
    type TreeSignature = generic::Signature<{ signature_len::<Checksum<4>>() }>;
}
impl TreeEncoding for Checksum<8> {
    type TreeSignature = generic::Signature<{ signature_len::<Checksum<8>>() }>;
}

/// Definition 8 signing state made durable in an exclusively locked key file.
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub type SigningKey = solana_winternitz::hazmat::SigningKey<hazmat::SecretKey>;

/// The public key of the default scheme: Keccak-256 with target sum 388.
pub type VerifyingKey = generic::VerifyingKey<Keccak256, TargetSum<TARGET_SUM>>;

/// A signature of the default scheme under one leaf, 1,437 bytes.
pub type Signature = <TargetSum<TARGET_SUM> as TreeEncoding>::TreeSignature;

/// The tree over any [`Hash`] and [`Encoding`], as in `solana_winternitz::generic`:
/// a key of one scheme is a different type from a key of another, and neither a
/// key nor a signature carries over.
pub mod generic {
    use super::*;

    pub use solana_winternitz::generic::Signature;

    #[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
    pub use crate::hazmat::key::SecretKey;

    /// `root ‖ P`, 50 bytes, of the tree over hash `H` and encoding `E`.
    #[repr(transparent)]
    pub struct VerifyingKey<H, E>(pub(crate) [u8; PUBLIC_KEY_LEN], PhantomData<(H, E)>);

    impl<H, E> VerifyingKey<H, E> {
        /// Wrap an encoding. Validity is checked by verification.
        #[inline(always)]
        pub const fn from_bytes(bytes: &[u8; PUBLIC_KEY_LEN]) -> Self {
            Self(*bytes, PhantomData)
        }

        /// Borrow an encoding in place, after checking its exact length.
        pub fn ref_from_bytes(bytes: &[u8]) -> Result<&Self, Error> {
            let bytes: &[u8; PUBLIC_KEY_LEN] =
                bytes.try_into().map_err(|_| Error::InvalidLength)?;
            // SAFETY: `Self` is a `repr(transparent)` wrapper of this byte array (the
            // `PhantomData` is zero-sized), alignment one.
            Ok(unsafe { &*(bytes as *const [u8; PUBLIC_KEY_LEN] as *const Self) })
        }

        /// The encoded bytes.
        pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_LEN] {
            &self.0
        }
    }

    impl<H, E> TryFrom<&[u8]> for VerifyingKey<H, E> {
        type Error = Error;
        /// Copy an encoding, after checking its exact length.
        fn try_from(bytes: &[u8]) -> Result<Self, Error> {
            Ok(Self::from_bytes(
                bytes.try_into().map_err(|_| Error::InvalidLength)?,
            ))
        }
    }

    impl<H, E> AsRef<[u8]> for VerifyingKey<H, E> {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    impl<H, E> From<VerifyingKey<H, E>> for [u8; PUBLIC_KEY_LEN] {
        fn from(key: VerifyingKey<H, E>) -> Self {
            key.0
        }
    }

    // Written out: a derive would ask the markers `H` and `E`, never stored, for each trait.
    impl<H, E> Clone for VerifyingKey<H, E> {
        fn clone(&self) -> Self {
            *self
        }
    }
    impl<H, E> Copy for VerifyingKey<H, E> {}
    impl<H, E> PartialEq for VerifyingKey<H, E> {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl<H, E> Eq for VerifyingKey<H, E> {}
    impl<H, E> core::hash::Hash for VerifyingKey<H, E> {
        fn hash<S: core::hash::Hasher>(&self, state: &mut S) {
            self.0.hash(state)
        }
    }
    impl<H, E> core::fmt::Debug for VerifyingKey<H, E> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            self.0.fmt(f)
        }
    }

    impl<H: Hash, E: TreeEncoding> VerifyingKey<H, E> {
        /// Verify the chains and authentication path over an application-supplied
        /// 32-byte digest (Construction 3, Ver), and return the leaf it was signed
        /// at. Stateless: the application must refuse leaves it has already
        /// accepted.
        #[inline]
        pub fn verify(
            &self,
            digest: &[u8; MESSAGE_LEN],
            signature: &E::TreeSignature,
        ) -> Result<u32, Error> {
            let mut signature = *signature;
            assert!(signature.as_ref().len() == signature_len::<E>());
            let (leaf, rest) = signature.as_mut().split_at_mut(LEAF_LEN);
            let leaf = u32::from_be_bytes((&*leaf).try_into().unwrap());
            if leaf >= LEAVES {
                return Err(Error::InvalidSignature);
            }
            let (one_time, path) = rest.split_at_mut(E::SIGNATURE_LEN);
            let (salt, elements) = one_time.split_at_mut(E::SALT_LEN);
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

        #[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
        pub(crate) fn new(root: &primitives::Node, parameter: &[u8; PARAMETER_LEN]) -> Self {
            let mut pk = [0; PUBLIC_KEY_LEN];
            pk[..ELEMENT_LEN].copy_from_slice(root);
            pk[ELEMENT_LEN..].copy_from_slice(parameter);
            Self(pk, PhantomData)
        }

        /// The public parameter `P`.
        #[inline(always)]
        pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.0[ELEMENT_LEN..].try_into().unwrap()
        }
    }
}

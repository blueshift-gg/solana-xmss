//! Raw signing with caller-managed leaf usage.
//!
//! Prefer [`crate::SigningKey`]. A raw key signs any leaf as often as asked:
//! the caller must enforce one attempt per leaf and persist it before
//! releasing a signature.

pub use solana_winternitz::hazmat::{RawKey, SEED_LEN};
use solana_winternitz::{
    hazmat::Leaves,
    primitives::{self, ELEMENT_LEN, Node},
};
use std::vec::Vec;

use crate::{Encoding, HEIGHT, Hash, LEAVES, MESSAGE_LEN, PARAMETER_LEN, generic::VerifyingKey};

/// The tree's 256 one-time keys, derived from a seed at height 8, and its
/// cached Merkle tree.
pub struct SecretKey<H, E> {
    leaves: Leaves<H, E>,
    /// Level-major: leaves first, root last.
    nodes: [Node; 2 * LEAVES as usize - 1],
}

impl<H, E> SecretKey<H, E> {
    /// Where level `l` starts in `nodes`.
    const fn level(l: usize) -> usize {
        2 * LEAVES as usize - (2 << (HEIGHT - l))
    }
}

impl<H: Hash, E: Encoding> RawKey for SecretKey<H, E> {
    type Hash = H;
    type Encoding = E;
    type VerifyingKey = VerifyingKey<H, E>;
    const HEIGHT: u8 = HEIGHT as u8;

    fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        let leaves = Leaves::<H, E>::new(seed, Self::HEIGHT);
        let mut nodes = [[0u8; ELEMENT_LEN]; 2 * LEAVES as usize - 1];
        for leaf in 0..LEAVES {
            nodes[leaf as usize] = leaves.leaf(leaf);
        }
        for l in 1..=HEIGHT {
            for i in 0..(LEAVES as usize >> l) {
                let child = Self::level(l - 1) + 2 * i;
                nodes[Self::level(l) + i] = primitives::node::<H>(
                    leaves.parameter(),
                    l as u8,
                    i as u32,
                    &nodes[child],
                    &nodes[child + 1],
                );
            }
        }
        Self { leaves, nodes }
    }

    fn seed(&self) -> &[u8; SEED_LEN] {
        self.leaves.seed()
    }

    fn parameter(&self) -> &[u8; PARAMETER_LEN] {
        self.leaves.parameter()
    }

    /// `root ‖ P`.
    fn verifying_key(&self) -> VerifyingKey<H, E> {
        let mut pk = [0; crate::PUBLIC_KEY_LEN];
        pk[..ELEMENT_LEN].copy_from_slice(&self.nodes[Self::level(HEIGHT)]);
        pk[ELEMENT_LEN..].copy_from_slice(self.leaves.parameter());
        pk.into()
    }

    fn sign_with_salt(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<Vec<u8>> {
        let mut signature = leaf.to_be_bytes().to_vec();
        signature.extend(self.leaves.sign(leaf, message, salt)?);
        for l in 0..HEIGHT {
            let sibling = ((leaf as usize) >> l) ^ 1;
            signature.extend(self.nodes[Self::level(l) + sibling]);
        }
        Some(signature)
    }
}

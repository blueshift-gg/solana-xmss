#!/usr/bin/env bash
# Regenerate everything generated under formal/: the Aeneas extraction of this crate together
# with the solana-winternitz code it calls, and a copy of that crate's Lean (specs, models of
# what Aeneas leaves external, correspondence lemmas). CI runs it and fails on any diff. The
# copy exists because both harnesses own a Lake library called `Spec`, so neither can
# `require` the other; the lemmas are re-checked here against this extraction.
#
#   AENEAS=<aeneas checkout> WINTERNITZ=<solana-winternitz checkout> formal/extract.sh [dest]
set -euo pipefail
: "${AENEAS:?set AENEAS to the Aeneas checkout (README.md pins the commit)}"
: "${WINTERNITZ:?set WINTERNITZ to the solana-winternitz checkout Cargo resolves}"
root=$(cd "$(dirname "$0")/.." && pwd); dest=${1:-$root/formal}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT

(cd "$root" && "$AENEAS/charon/bin/charon" cargo --preset=aeneas \
  --include 'solana_winternitz' \
  --opaque 'solana_winternitz::hash' --opaque 'solana_winternitz::syscalls' \
  --exclude 'solana_xmss::_::ref_from_bytes' --exclude 'solana_winternitz::_::ref_from_bytes' \
  --dest-file "$tmp/solana_xmss.llbc" >/dev/null)
"$AENEAS/bin/aeneas" -backend lean -split-files -use-lean-modules false -all-computable \
  -dest "$dest" -subdir Spec/Extracted/SolanaXmss "$tmp/solana_xmss.llbc" >/dev/null
rm -f "$dest"/Spec/Extracted/SolanaXmss/*_Template.lean
# Source comments name the dependency by where Cargo found it; make that location-free.
wsrc=$(cd "$root" && cargo metadata --format-version 1 | python3 -c \
  'import json,sys,os;print(os.path.dirname(next(p["manifest_path"] for p in json.load(sys.stdin)["packages"] if p["name"]=="solana-winternitz")))')
# The Lean copied below must be the Lean of the Rust extracted above.
diff -r "$wsrc/src" "$WINTERNITZ/src" >/dev/null || { echo "WINTERNITZ is not the solana-winternitz Cargo resolves ($wsrc)" >&2; exit 1; }
sed -i.bak "s|$wsrc/|solana-winternitz/|g" "$dest"/Spec/Extracted/SolanaXmss/{Types,Funs}.lean
rm -f "$dest"/Spec/Extracted/SolanaXmss/*.bak

# The Winternitz functions are extracted above as `solana_xmss.solana_winternitz.*`, so the
# copied files import this extraction and open that namespace; nothing else changes.
w=$WINTERNITZ/formal; mkdir -p "$dest/Proofs/SolanaWinternitz"
cp "$w"/Spec/{Keccak,Winternitz,Bridge}.lean "$dest/Spec/"
mkdir -p "$dest/Spec/Vectors" && cp "$w/Spec/Vectors/Keccak.lean" "$dest/Spec/Vectors/"
python3 "$root/formal/vectors.py" "$root/tests/vectors.json" "$dest/Spec/Vectors.lean"
retarget() { sed -e 's/Spec\.Extracted\.SolanaWinternitz\./Spec.Extracted.SolanaXmss./' \
  -e 's/^\(open .*\) solana_winternitz$/\1 solana_xmss solana_xmss.solana_winternitz/' \
  -e 's/^namespace solana_winternitz$/namespace solana_xmss/' \
  -e 's/^end solana_winternitz$/end solana_xmss/' \
  -e 's/^def hash\.hashv /def solana_winternitz.hash.hashv /' "$1" > "$2"; }
retarget "$w/Spec/Extracted/SolanaWinternitz/FunsExternal.lean" "$dest/Spec/Extracted/SolanaXmss/FunsExternal.lean"
retarget "$w/Proofs/SolanaWinternitz/Lemmas.lean" "$dest/Proofs/SolanaWinternitz/Lemmas.lean"

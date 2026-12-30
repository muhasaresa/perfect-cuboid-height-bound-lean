# Comparing independently compiled Lean objects

Two builds can agree on a public statement and disagree on the proof stored in a private file. Conversely, a difference in file bytes may record the directory in which Lean emitted a diagnostic. We check both the declarations and the file bytes. These checks supplement [type checking](RECHECK.md) and [export verification](EXTERNAL.md).

## Running the comparison

Use two trusted, complete strict builds of the same sources with the pinned Linux x86-64 toolchain, Bash, GNU find, diff and Python 3. The root of each build contains lakefile.toml. Run the following from a checkout containing [compare.sh](verification/compare.sh). Set `A` and `B` to the two absolute roots, or adjust the arguments for separately prepared dependencies.

```bash
set -euo pipefail
bash verification/compare.sh "$A/.local/abc" "$B/.local/abc"
bash verification/compare.sh "$A/.local/kernel-sato" "$B/.local/kernel-sato"
bash verification/compare.sh "$A" "$B"
```

The list of modules must agree. This includes all compiled modules in the directories compared, even those outside the dependency graph of the public theorems. The pinned Mathlib package cache and Lean distribution are outside these directories. Their reachable declarations enter the [kernel replay](scripts/recheck.lean).

1. [Compare.lean](verification/Compare.lean) loads each module's public file and any accompanying server and private files together with [readModuleDataParts](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean#L2123-L2140). It compares module flags, imports, constant names, extra names and every constant record in order. In addition to Lean's constant comparison it uses [Expr.equal](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Expr.lean#L803-L818) on types, values including theorem and opaque bodies, and recursor right-hand sides. This accounts for binder names and annotations. A record may occur in more than one file. These are counts of records, distinct from counts of reachable declarations.
2. [objects.py](verification/objects.py) requires byte equality for each main `.olean` file. It hashes the sorted list of their SHA-256 values and paths relative to `.lake/build/lib/lean`, with two spaces before each path and an LF after it. A module with two further files must have both in both builds. If the server files agree, the private files must also agree.
3. If a server file differs, the program looks for the unique absolute path ending in that module's source name. It checks the [string lengths and padding](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/compact.cpp#L279-L289), and compares all remaining words. Every changed word must be an aligned address in the portion of the server region after the string, translated by the exact change in the size of that region. In the corresponding private file one such word must change if the size changes, and no words otherwise. The program uses the [v2 header](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/library/module.cpp#L107-L144) and a little-endian 64-bit layout.

The byte test describes the observed files on this platform. A different toolchain or layout could fail it even for proofs that type check. It reads no editor extension as a mathematical premise. Neither comparison certifies source provenance or correctness of a theorem. Use the source checks and the kernel for those purposes. Only read objects you trust.

## A control with a different proof

Run the following from the project directory in a new Bash process with the pinned `lean` on PATH. Two sources prove the same proposition by different terms. Both type check and have the same public file. The comparison must accept the second copy of the original and identify the changed proof by name.

```bash
set -euo pipefail
driver=$(realpath verification/compare.sh)
temp=$(mktemp -d)
cd "$temp"
for case in a b c; do
  mkdir -p "$case/.lake/build/lib/lean"
  cat >"$case/Example.lean" <<'LEAN'
module
public section
namespace CuboidHeight
theorem same (p : Prop) (h : p) : p := h
end CuboidHeight
LEAN
  if [[ $case == b ]]; then sed -i 's/:= h$/:= id h/' "$case/Example.lean"; fi
  (cd "$case" && lean -j1 -o .lake/build/lib/lean/Example.olean Example.lean)
done
bash "$driver" a c
cmp a/.lake/build/lib/lean/Example.olean b/.lake/build/lib/lean/Example.olean
if bash "$driver" a b >test.log 2>&1; then exit 1; fi
grep -F 'different declaration Example.olean: CuboidHeight.same' test.log
```

## Observations

For a clean checkout and a ZIP build with the two [frozen manifests](DISTRIBUTION.md), all 1,434 abc-lean modules, 626 modules in the patched Sato build and 86 local modules matched at the declaration level. Every main object was byte-identical. The comparisons covered 93,468 constant records, of which 17,543 were in private parts.

In the patched build 33 modules contained a diagnostic path that depended on the build directory. Where its padded length changed, the associated offsets also changed. No type or proof expression changed. The empty-kernel replay checked the declarations in the proof closure separately.

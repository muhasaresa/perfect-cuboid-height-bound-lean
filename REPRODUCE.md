# Reproducing the verification

Start in a new directory. Follow one source route, then the strict build. The supplementary commands check the statements, the exported proof terms and agreement between builds. None runs a search with the theoretical cutoff.

## Requirements

Use **Linux x86-64** with Bash, Git, GNU coreutils, diffutils, findutils, grep, sed, awk, Python 3.9 or later, tar, zstd, curl and working TLS certificates. Use LF line endings. Internet access is needed for the pinned inputs. The reference environment had Bash 5.1.16, Git 2.34.1 and Python 3.10.12.

Install the official [Lean 4.36.0 Linux distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0). The full bundle includes Lake, LeanExport, Nanoda and Lean4Lean. If using an existing installation, confirm the compiler revision and the [three additional executable digests](EXTERNAL.md). To install locally without changing a system default, in a fresh shell run

```bash
set -euo pipefail
url=https://github.com/leanprover/lean4/releases/download/v4.36.0
bundle=lean-4.36.0-linux.tar.zst
curl -fLSs --retry 3 "$url/$bundle" -o "$bundle"
printf '%s  %s\n' 2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb "$bundle" | sha256sum -c -
tar --zstd -xf "$bundle"
export PATH="$PWD/lean-4.36.0-linux/bin:$PATH"
lean --version
lake --version
```

The Lean revision is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Keep the bundle outside the project. Keep this shell open or restore the same search path in a later session. Only use trusted tools, source and objects. Inspect the scripts before running them. Run as an ordinary user in an isolated directory.

## Git checkout

```bash
set -euo pipefail
git -c core.autocrlf=false clone --branch main --depth 1 https://github.com/muhasaresa/perfect-cuboid-height-bound-lean.git
cd perfect-cuboid-height-bound-lean
git rev-parse HEAD
python3 -B tools/distribution.py --fresh --git
```

Record the commit for comparison. This candidate precedes the tagged release.

## Source ZIP

You can also [recreate the ZIP](DISTRIBUTION.md) from a clean Git checkout. Verify it with the distribution tool before starting the build.

## Strict build

Run the following from the project root, the directory containing `lean-toolchain`. The first three manifest checks require neither network access nor Lean.

```bash
set -euo pipefail
sha256sum -c --quiet manifests/primary.sha256
sha256sum -c --quiet manifests/supplementary.sha256
sha256sum -c --quiet manifests/distribution.sha256
export LEAN_NUM_THREADS=2
python3 -B tools/fetch_pins.py
lake exe cache get
python3 scripts/check_pins.py
bash scripts/replay.sh --kernel
bash scripts/lean.sh Tests/Standalone.lean
```

1. [fetch_pins.py](tools/fetch_pins.py) creates shallow Git checkouts of the nine packages from [lake-manifest.json](lake-manifest.json). Use this optional shortcut once, before Lake populates the directory. The usual `lake exe cache get` can also obtain the packages itself. The cache is Mathlib's public cache. A comment in the replay script refers to a local copy of it.
2. [replay.sh](scripts/replay.sh) checks versions and tracked sources. It prepares [abc-lean and the bridges](scripts/prepare_inputs.py) in `.local/abc` and [the strict Sato port](scripts/prepare_sato.py) in `.local/kernel-sato`. These share this checkout's pinned package directory. A fresh build needs no other sources or credentials. See [Third-party material](THIRD_PARTY.md) for upstream terms.
3. The script compiles the proofs and runs the [ordered checks](RECHECK.md). Three `#check_failure` tests deliberately look up missing solution names before the imports that prove them. A successful run exits zero and reports `Kernel replay passed for 56 theorems`. A bare `lake build` stops short of the integration proofs.
4. [Standalone.lean](Tests/Standalone.lean) imports only `Inputs.Main` and proves the seven-variable conclusion with a tower defined by iteration. Expect `propext`, `Classical.choice` and `Quot.sound` for `Independent.strict`. Check additional clients with `bash scripts/lean.sh YourFile.lean` from this directory.

The strict run generates `.lake/build/` logs for interfaces, certificates, the release audit, proof paths, body audit and kernel replay. The [axiom list](evidence/axioms.txt) is the sorted set of `AUDIT` lines. To check the output against the recorded evidence, run

```bash
set -euo pipefail
out=.lake/build
grep '^AUDIT ' "$out/release-audit.log" | LC_ALL=C sort | diff -u evidence/axioms.txt -
diff -u evidence/routes.txt "$out/routes.log"
diff -u evidence/kernel.txt "$out/empty-kernel.log"
python3 -B scripts/audit_release.py "$out/release-audit.log" --standard-only
python3 -B scripts/test_audit.py "$out/release-audit.log" --standard-only
```

### Additional statement checks

```bash
set -euo pipefail
lake env python3 verification/specification.py | tee .lake/build/specification.log
diff -u evidence/specification.txt .lake/build/specification.log
python3 readers/correspondence.py
bash scripts/lean.sh readers/Jacobian.lean
```

Expect 15 expression matches and 16 rejected changes, then 72 rows, 180 names and 74 modules. The last client checks the place weights and the full statement of the logarithmic Jacobian input. Its axioms are printed separately. See the [index](CORRESPONDENCE.md) for the scope of each check.

## Inspect the export

The full command runs its own positive and negative controls. `bash verification/run.sh --controls` is a short check of tool availability if needed. For the full comparison, run the following in one Bash session after the strict build.

```bash
set -euo pipefail
bash verification/run.sh | tee .lake/build/external.log
out=$(sed -n 's/^Reports in //p' .lake/build/external.log)
test -n "$out" && test -s "$out/all.zst"
diff -u evidence/inventory.txt "$out/inventory.log"
zstd -qdc "$out/all.zst" | python3 readers/export.py
```

Look for `External checks passed`, 160,631 declarations from Nanoda and 155,941 additions from Lean4Lean. The two counts reflect how each checker groups declarations. The [independent Python reader](readers/export.py) checks the uncompressed stream digest and compares 51 declarations, including implicit arithmetic arguments. It should reject 26 deliberate changes. This checks selected expressions separately from proof validity. [External checks](EXTERNAL.md) explains the shared inputs and limitations.

## Further comparisons

* [Metrics](METRICS.md) gives the full module inventory command and the expected digest. [Build comparison](BUILD_COMPARISON.md) compares all compiled objects, including private parts, in two independent strict builds.
* For the original native computations use a **separate fresh copy**. Repeat the package preparation there and substitute `bash scripts/replay.sh --reference` for the strict command. This retains Sato's original decision proofs on the common Mathlib pin. It has extra native axioms and omits the final empty-kernel check. See [the negative control](RECHECK.md#empty-kernel-replay). Keep these objects separate from the strict run.
* The [integrity workflow](.github/workflows/integrity.yml) checks the distribution, local links and recorded evidence. It omits the large proof build. See [Distribution](DISTRIBUTION.md) for an offline rebuild of the exact archive.

## Resource planning and troubleshooting

Allow about 35 GiB of free disk for a single run and 16 GiB of memory with swap available. One installation occupied about 3 GiB. The package cache used about 7 GiB and the local and two dependency builds about 1.7 GiB excluding temporary Lake setup files. The latter files added about 10.5 GiB before compression. The compressed proof export occupies about 302 MiB. Leave both numerical cutoffs symbolic.

On two Linux reference builds with the nine packages ready, the strict pass took about 83–93 minutes and the external checks 34–36 minutes. The peak resident set reported by GNU time was under 10 GiB in those runs, including mapped files. Allow extra time for downloads and [supplementary checks](FORMAL_VERIFICATION.md).

* **Interrupted checkout or digest failure.** Check the URL, revision, line endings and disk space. Use a fresh directory for an interrupted preparation. Preserve the original manifest and expected hashes. A source mismatch needs investigation before a build can be trusted.
* **Missing modules.** Confirm that `lean --version` reports the expected revision and that the strict script completed. Use the wrapper to import `Inputs.Main` because these modules have separate build directories.
* **Limited memory.** Keep other builds separate. Reduce `LEAN_NUM_THREADS` to one if needed. The external script already uses one thread per checker. A timeout or an interrupted check is inconclusive.

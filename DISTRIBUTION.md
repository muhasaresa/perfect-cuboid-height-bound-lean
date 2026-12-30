# Distribution and integrity

Each release associates one Git commit with a reproducible `cuboid-height-lean.zip`. The [release page](https://github.com/muhasaresa/perfect-cuboid-height-bound-lean/releases/tag/v1.0.0) records the full commit and SHA-256. The ZIP contains exactly the tracked file bytes under a single `lean_height_bound/` prefix. The Git checkout itself is already the project root.

## Unchanged proof inputs

The public edition preserves the verified Lean sources, settings, proof preparation, build scripts, audits and supplementary checkers byte for byte. The two manifests fix their path sets as well as their contents. Each line is the lowercase SHA-256 of the file, two spaces, its ASCII project-relative path and LF. Entries are sorted by path. There is no line-ending conversion in the digest calculation.

| Input set | Files | SHA-256 of manifest |
|---|---:|---|
| [Primary](manifests/primary.sha256) | 161 | `c5e9fe273bc64fcdac019e08a00a56301caa7af0c2cccbbfecb24bf496b362b9` |
| [Supplementary](manifests/supplementary.sha256) | 10 | `5b440f69e2a08b3c0a9196aa09833f253973466301359e6c5cd4d81230d40130` |

The first set comprises the local library, integrations, certificates, tests, audit programs, preparation scripts, toolchain and Lake inputs. The second set contains the contents of `verification/`. Together they include 135 Lean files. [Metrics](METRICS.md) explains the totals and reproduces the first manifest.

The public edition adds documentation, attribution, manifests, selected verification records, tools for distribution and four optional [reader files](readers). Two of the latter are Lean clients. No additional file is imported into the main proof. Dependency checkouts, compiled objects, upstream bridge files, proof exports, the manuscript and build logs are excluded. The full archive therefore has its own digest.

[distribution.sha256](manifests/distribution.sha256) covers every tracked file except itself. The release checksums cover the ZIP and the separately supplied manifests. All Git paths are regular files. There are no submodules. The two small Git configuration files and the [integrity workflow](.github/workflows/integrity.yml) are deliberate inclusions.

## Rebuild the ZIP

Run at the root of a fresh checkout of the selected commit. Choose a new output path. No build or network access is required.

```bash
set -euo pipefail
python3 -B tools/distribution.py --git --fresh --write-zip ../rebuilt.zip
sha256sum ../rebuilt.zip
python3 -B tools/check_docs.py
```

To compare the curated release file at `../cuboid-height-lean.zip` with the checkout, use

```bash
python3 -B tools/distribution.py --git --check-zip ../cuboid-height-lean.zip
```

[distribution.py](tools/distribution.py) reads only manifest-listed inputs and the distribution manifest itself. It checks both frozen manifests, compares the Git path set, file modes and blob identifiers with HEAD when requested, constructs the ZIP in memory and checks its CRCs, paths and bytes. The archive uses ASCII names in sorted order, no directory entries, no compression, no comments, no extra fields, regular Unix mode 0644, and a timestamp of 1 January 1980 at midnight for every entry. Invoke shell scripts with Bash.

Use `--fresh` before building to reject extra files. Use `--git` only in a Git checkout. Omit both switches after extracting and building if only the listed source files should be checked. The [reproduction instructions](REPRODUCE.md) include an outside-Git check of a clean extraction.

The [workflow](.github/workflows/integrity.yml) uses a standard GitHub-hosted Linux runner to compare Git and ZIP inputs, verify local documentation links and signatures, and exercise the recorded axiom data and negative controls. This gives a quick integrity test. It does not type check the Lean proof. For that, follow the [strict replay](REPRODUCE.md#strict-build) with the pinned dependencies.

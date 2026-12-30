# Size and direct dependencies of the verified development

The first table describes the [primary manifest](manifests/primary.sha256). A declaration count measures the size of a proof dependency closure. A module count uses distinct source modules of declarations in it. The totals include generated declarations and imported results.

## Primary build inputs

| Group | Files | Physical lines | Nonblank |
|---|---:|---:|---:|
| CuboidHeight, including the root module | 46 | 4,024 | 3,356 |
| Inputs, including the comparison and integration proofs | 30 | 2,000 | 1,656 |
| HeightKernel, supporting certificate proofs | 16 | 1,176 | 955 |
| Tests, including independent mathematical specifications | 37 | 1,324 | 1,169 |
| Lean audit tools in scripts | 3 | 259 | 231 |
| **Primary Lean sources** | **132** | **8,783** | **7,367** |
| Python preparation and proof generation | 4 | 618 | 508 |
| Python checks | 6 | 359 | 313 |
| Bash build and audit commands | 14 | 254 | 253 |

The first three groups contain 7,200 lines of mathematical development and integration. The count is by file, including imports and comments. External sources, documentation, logs and generated files are excluded. The five additional HeightKernel modules produced in the dependency directory include extracted upstream definitions and generated proofs. They are excluded from tracked Lean lines. Lean fragments embedded in the proof generator count only as Python file lines. The 161-file hash below adds the two checked text files, Lean toolchain, Lake file and package manifest to the source files.

From the project directory, the expected source manifest SHA-256 with Git line endings is `c5e9fe273bc64fcdac019e08a00a56301caa7af0c2cccbbfecb24bf496b362b9`.

```bash
python3 - <<'PY'
from pathlib import Path
import hashlib
groups = {
    'CuboidHeight': [Path('CuboidHeight.lean'), *sorted(Path('CuboidHeight').glob('*.lean'))],
    'Inputs': sorted(Path('Inputs').glob('*.lean')),
    'HeightKernel': sorted(Path('HeightKernel').glob('*.lean')),
    'Tests': sorted(Path('Tests').glob('*.lean')),
    'Lean checks': sorted(Path('scripts').glob('*.lean')),
    'Python preparation': sorted(Path('scripts') / x for x in (
        'prepare_inputs.py','prepare_sato.py','kernel_overlay.py','residue_witnesses.py')),
    'Bash': sorted(Path('scripts').glob('*.sh')),
}
groups['Python checks'] = sorted(set(Path('scripts').glob('*.py')) - set(groups['Python preparation']))
for category,files in groups.items():
    lines = [s for p in files for s in p.read_text(encoding='utf-8').splitlines()]
    print(category, len(files), len(lines), sum(bool(s.strip()) for s in lines))
lean = [p for f in groups.values() for p in f if p.suffix=='.lean']
print('Tracked Lean',len(lean),sum(len(p.read_text(encoding="utf-8").splitlines()) for p in lean))
files = [p for f in groups.values() for p in f]+[Path(n) for n in (
    'Tests/Interfaces.sha256','scripts/sato_native.txt','lakefile.toml','lean-toolchain','lake-manifest.json')]
hashlist=''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n'
                 for p in sorted(files,key=lambda f:f.as_posix()))
print('Source manifest',len(files),hashlib.sha256(hashlist.encode()).hexdigest())
PY
```

## Additional verification files

The [external checks](EXTERNAL.md) and [build comparisons](BUILD_COMPARISON.md) are outside the 161-file build manifest. They add [Visit.lean](verification/Visit.lean) with 96 physical lines (88 nonblank), [Compare.lean](verification/Compare.lean) with 59 (49 nonblank) and [Specification.lean](verification/Specification.lean) with 117 (99 nonblank). Together the six Lean audit programs contain 531 lines, and the [two frozen manifests](DISTRIBUTION.md) together contain **135 Lean sources with 9,055 lines** (7,603 nonblank). The 7,200 lines of development and integration and the 1,324 lines of tests are unchanged. The supplement also adds 285 lines of Python, 52 lines of Bash and a 28-line JSON configuration. These programs are run after building. None is a dependency of a mathematical proof.

```bash
python3 - <<'PY'
from pathlib import Path
for p in sorted(Path('verification').iterdir()):
    if p.is_file():
        lines = p.read_text(encoding='utf-8').splitlines()
        print(p.name, len(lines), sum(bool(s.strip()) for s in lines))
PY
```

The public edition also provides two optional clients, [Names.lean](readers/Names.lean) (31 lines, 27 nonblank) and [Jacobian.lean](readers/Jacobian.lean) (61 lines, 54 nonblank). They are separate from both frozen sets. Including these clients, the distribution contains 137 Lean files with 9,147 lines, of which 7,684 are nonblank. [Run the examples](CORRESPONDENCE.md#checking-the-index) after the main checks. None is imported by the proof.

## Which modules supply the proof?

The table counts distinct modules and declarations in the three graphs. It uses the module recorded by the Lean environment for each reachable declaration, including generated declarations and the root. Mutual definitions and quotient primitives are included by the [body traversal](scripts/body_audit.lean). Repeated references count once per graph. An imported module that supplies no reachable declarations contributes zero. These are **module origins**, so a proof replacement inside a CuboidCurves file stays in that row.

| Module family | Theorem 1 modules | Declarations | §7 decision modules | Declarations | Union modules | Declarations |
|---|---:|---:|---:|---:|---:|---:|
| Lean Init and Std | 199 | 10,263 | 199 | 10,290 | 200 | 10,334 |
| Mathlib, Batteries and Aesop | 3,396 | 116,690 | 3,396 | 116,692 | 3,430 | 118,072 |
| abc-lean | 646 | 16,900 | 646 | 16,900 | 686 | 17,820 |
| AAC statements and Sutherland bridge and final modules | 3 | 48 | 3 | 48 | 9 | 302 |
| CuboidCurves, patched | 438 | 8,253 | 438 | 8,253 | 540 | 9,982 |
| RiemannRoch | 22 | 831 | 22 | 831 | 27 | 1,007 |
| HeightKernel, including generated modules | 18 | 495 | 18 | 495 | 18 | 495 |
| CuboidHeight | 36 | 462 | 40 | 587 | 44 | 634 |
| Inputs | 22 | 169 | 22 | 172 | 23 | 191 |
| Tests | 0 | 0 | 0 | 0 | 10 | 36 |
| **Total** | **4,780** | **154,111** | **4,784** | **154,268** | **4,987** | **158,873** |

The two individual roots are `CuboidHeight.theoremOne` and `CuboidHeight.ByBody.decision`. The union spans all 56 audit targets. The bare module `Statements` belongs to abc-lean. Modules named `Statements.*` use the separate AAC statements. The three bridge-related modules on the main path are Statements.EffectiveMordell, Bridges.EffectiveMordell and Final.EffectiveMordell. The surface argument uses the earlier log-Jacobian estimate in abc-lean. See the [dependency ledger](DEPENDENCIES.md).

### Reproducing the attribution

Run the following in Bash after the strict replay. It uses the existing graph builder and counts the module indices for the marked vertices. The seven graphs in the sorted file include four further named results and the union. The expected 33,531-line file has SHA-256 `317aaff4ae613de993980fd9db7ad17cdbbdb4a18cb309a7ebcf8a8ef36d8f9e`. The [compact table](evidence/dependencies.tsv) gives dependency counts for all individual roots.

```bash
set -eu -o pipefail
abc=${CUBOID_ABC:-"$PWD/.local/abc"}
sato=${CUBOID_SATO:-"$PWD/.local/kernel-sato"}
export LEAN_NUM_THREADS=1
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mapfile -t roots < <(python3 -c 'import sys; sys.path.insert(0,"scripts"); import audit_release; print(*audit_release.REFERENCE,sep="\n")')
test ${#roots[@]} -eq 56
mkdir -p .lake/build
src=.lake/build/Origins.lean
report=.lake/build/origins.tsv
sed '/^def testRoots/,$d' scripts/body_audit.lean > "$src"
cat >> "$src" <<'LEAN'
def origins (roots : Array Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Tests.Release }] {} (trustLevel := 0)
    (loadExts := false) (level := .private)
  let g ← graph env roots
  let mut origin : Array Name := #[]
  for n in g.names do
    let some m := env.getModuleIdxFor? n | throw <| IO.userError s!"unknown source {n}"
    origin := origin.push env.header.moduleNames[m.toNat]!
  for r in [`CuboidHeight.theoremOne, `CuboidHeight.body_diagonal_lt, `CuboidHeight.ByBody.decision, `CuboidHeight.ByBody.enumeration, `CuboidHeight.propositionNine_rational, `CuboidHeight.finite_similarity, `all] do
    let mask ← if r == `all then pure (Array.replicate g.names.size true) else do
      let some i := roots.idxOf? r | throw <| IO.userError s!"unknown target {r}"
      pure (reachable g i).1
    let mut counts : Std.HashMap Name Nat := {}
    for j in [:g.names.size] do
      if mask[j]! then
        let m := origin[j]!
        counts := counts.insert m (counts.getD m 0 + 1)
    for (m,k) in counts do
      IO.println s!"{r}\t{m}\t{k}"

end CuboidHeight.BodyAudit

def main (args : List String) : IO Unit :=
  CuboidHeight.BodyAudit.origins (args.map String.toName).toArray
LEAN
lean -j1 --run "$src" "${roots[@]}" | LC_ALL=C sort > "$report"
sha256sum "$report"
python3 - "$report" <<'PY'
from pathlib import Path
import collections,hashlib,sys
files = Path(sys.argv[1])
category = {m:k for k,ms in [
 ("Lean",["Init","Std"]),
 ("Mathlib",["Mathlib","Batteries","Aesop"]),
 ("abc",["New","Lib","Definitions","Theorems"]),
 ("Bridges",["Final","Statements","Bridges"]),
 ("Sato",["CuboidCurves"]),
 ("RiemannRoch",["RiemannRoch"]),
 ("HeightKernel",["HeightKernel"]),
 ("CuboidHeight",["CuboidHeight"]),
 ("Inputs",["Inputs"]),
 ("Tests",["Tests"])] for m in ms}
d=collections.defaultdict(collections.Counter)
c=collections.defaultdict(collections.Counter)
seen=set()
mods=collections.defaultdict(set)
for row in files.read_text().splitlines():
 r,m,n=row.split("\t")
 assert (r,m) not in seen
 seen.add((r,m))
 key="abc" if m=="Statements" else category[m.split(".")[0]]
 d[r][key]+=int(n)
 c[r][key]+=1
 mods[r].add(m)
for r in d:
 print(r,sum(d[r].values()),sum(c[r].values()))
 assert mods[r]<=mods["all"]
for g in dict.fromkeys(category.values()):
 print(g,*[x for r in ('CuboidHeight.theoremOne','CuboidHeight.ByBody.decision','all') for x in (c[r][g],d[r][g])])
PY
```

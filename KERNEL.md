# Replacing Sato's inherited native decisions

The default build uses a proof overlay. The original release remains available in reference mode. The overlay applies to a **fresh** copy of Sato v1.0.0 after checking the manifest and file hashes. It does not edit the release, the reference proof or any shared dependency. All new mathematical declarations are in `CuboidHeight.Certificate`. The patch replaces proofs in their original modules where downstream declarations use the same names.

From the project directory with the pinned packages available, a targeted build is

```bash
export LEAN_NUM_THREADS=2
python3 scripts/prepare_sato.py --kernel .local/kernel-sato
(cd .local/kernel-sato && lake --fail-fast build \
  +CuboidCurves.PlaneInteriorInvolution +CuboidCurves.CuspMotionCongruence \
  +CuboidCurves.MirrorOrbitReduction +CuboidCurves.LinearSystemCharts \
  +CuboidCurves.CuspTubeCover +CuboidCurves.CuspTubeDepth \
  +CuboidCurves.CongruenceSubgroups +CuboidCurves.ProjectiveCongruence +HeightKernel.Upper)
bash scripts/check_certificates.sh .local/kernel-sato
```

## Scalar equivalence

[Canonical.lean](HeightKernel/Canonical.lean) proves that the residue key is injective for positive moduli at most four. Each entry is one base-16 digit and the numbers of rows and columns are fixed. The fold used to select a representative minimizes this key. Multiplication by a Gaussian scalar unit permutes the possible scalings. A kernel check on the four integer units suffices for all the residue rings by reduction.

Thus `canonical_scale` holds for **all** matrices. The two specialized representative maps and their compatibility square in ProjectiveCongruence no longer require `stableFourTable`, `stableTwoFromFourTable` or a table-membership hypothesis. [KernelScalar.lean](Tests/KernelScalar.lean) prints their axiom lists.

## Bounding the two congruence groups

The preparation script extracts the column and norm conditions and their necessity proofs from Sato's Completeness module into HeightKernel.UpperInputs, stopping before the full level-four enumeration. It exposes Sato's lemma on multiplication by scalar units. [Counts.lean](HeightKernel/Counts.lean) kernel-checks the lengths 96 for the level-two list and 512 for the level-four list above the raw identity. These are list lengths. No assertion of uniqueness is required.

[Upper.lean](HeightKernel/Upper.lean) injects the product of the level-two image with a two-element set into the first list's support. A representative and its multiple by i are distinct because the matrix is invertible. For the kernel of reduction from four to two, the raw level-two reduction is a scalar rotation. For each possible rotation two integral units undo that rotation modulo two while remaining distinct modulo four. The same injection now uses the second list. This proves finiteness and the bounds 48 and 256. The quotient formula gives the bound 12,288.

## Exactness and smaller tables

[The generator](scripts/residue_witnesses.py) uses Sato's four matrices and exact integer arithmetic. It supplies 48 and 512 candidate pairs of residue key and integral lift, then eight square products. Each Gaussian component of a lift is stored in a byte with offset 128. The residue keys use Sato's base-16 convention. The generated Numbers and Verified modules live only in the private dependency build. The generator, the decoding algorithm and the claimed counts have no logical authority.

[Checks](HeightKernel/Checks.lean) tests the integral columns against the Hermitian form, recomputes the canonical reduction and re-encodes the result. The generated proofs use Lean's kernel on batches of eight. [Coverage](HeightKernel/Coverage.lean) checks strict ordering of keys and proves that distinct valid representatives meeting an upper bound exhaust the image.

[Exact](HeightKernel/Exact.lean) first proves the level-two group has order 48. The distinguished rotation z₂ commutes with all its elements. Commuting with the four displayed elements forces a representative to be the identity or z₂. This is a necessary test for centrality and uses no generation assumption. The inverse image of the center therefore has index at least 24. The upper bound 12,288 forces its size to be at most 512. The 512 witnesses attain this, so the full order is 12,288 and the reduction kernel has order 256.

[Tiny](HeightKernel/Tiny.lean) checks that the eight representatives are closed and each is a product of two squares. The 512 checks include membership of every square. The identification of the square subgroup then follows by Sato's subgroup argument. The exact indices of Γ_P, Λ in Γ_P and Λ in Γ_1 are 24, 64 and 1,536.

[Involutions](HeightKernel/Involutions.lean) proves the characteristic and determinant assertions, including the two controls. The checks for Γ_P are part of the 512 batches. Those for Λ require only the eight square-subgroup elements and their scalar lifts.

## Cusp motions

[Motion](HeightKernel/Motion.lean) checks every rotation, horizontal pair and vertical parameter modulo four in batches of sixteen. In the level-four central preimage, membership is equivalent to evenness of the three parameters. In the square subgroup it is equivalent to a real rotation, equal even horizontal coordinates and a zero vertical parameter. These finite equivalences hold even before imposing the even-norm condition. Sato's reduction from integral parameters is retained.

The cusp image is represented by an explicit list of [eight keys](HeightKernel/CuspData.lean). [CuspImage](HeightKernel/CuspImage.lean) proves both inclusions, checking a witness for each key and every motion of even norm, as well as containment of the center. [CuspTables](HeightKernel/CuspTables.lean) recovers the full translation, central and rotation tables by substituting the proved membership rules. Sato's statements for the actual groups then use these results directly.

## Other finite computations in the same files

The selected build also included four native checks outside the transitive axiom lists of the public statements. [Filter](HeightKernel/Filter.lean) transfers the origin and mirror tests from a hash set to the 48-element certified list. Order independence follows from permutation of the distinct lists. This keeps Sato's test predicates and witnesses.

For the remaining two cusp computations, [CuspDecode](HeightKernel/CuspDecode.lean) changes a projective matrix back into the cusp basis and uses the first diagonal entry to cancel its scalar. This gives an inverse on the allowed parameter tuples. [CuspFour](HeightKernel/CuspFour.lean) counts 128 distinct tuples and four elements of the intersection of their image H with F. Since F is normal and has order eight, the relative index of F in the join is 128/4 = 32 and the join has order 256. This removes both the product enumeration and the membership test in the large G₄ table.

## Generic point of a linear system

The first attempt to replay the proof bodies in an empty kernel exhausted the local memory budget. The diagnostic trace isolated `CuboidCurves.LinearSystem.generic_eq` in LinearSystemCharts. The [overlay](scripts/kernel_overlay.py) factors its proof through `CuboidHeight.Certificate.generic_product`. Each chart is compared to the same chart of the product of the two generators. Commutativity allows the opposite order, and transitivity proves the original equality. This changes the proof term only. Among the 56 [audited roots](RECHECK.md), the geometric-open comparison and its rational specialization use this lemma. The public height bound uses Sato's function-field theorem and does not require the lemma. In a separate test using Lean's kernel, the original proof hit a 1,650 MiB cap. The replacement bodies each checked in less than a tenth of a second.

## Cusp chart comparisons

Three further proof bodies were expensive in an empty kernel. Their statements are unchanged.

* `CuspFootDisc.cuspTubeCover_mapsTo` and `CuspFootDisc.chart_cuspTubeCover` both need to transport membership of a horizontal disc from a completed level-four tube to a level-two tube. The map sends $(z,w)$ to $(z,w^2)$. The original proof lets definitional equality identify the first coordinates. This forced a very expensive comparison of subtype expressions during replay. The new lemma `CuboidHeight.Certificate.tube_horizontal` first passes to the underlying pair, then takes its first projection. A rewrite by this lemma proves exactly the needed membership.
* `translatedCuspTubeOverlap_mem_deeper_iff` concerns a translated horoball and a deeper one. For the homeomorphism e from the base horoball to the translated one, the proof now pulls x back by the inverse. Applying the projection to the equality $e(e^{-1}x)=x$ identifies the underlying points. The translation equivalence transfers membership of the deeper set, and the formula for the composite homeomorphism identifies the radial coordinate. The original base-geometry estimate finishes the proof.

[The reproducible changes](scripts/kernel_overlay.py) apply to CuspTubeCover and CuspTubeDepth. The original reference mode does not apply them.

## Comparing the four statements

After either complete build, run the following in that project. In reference mode set `export CUBOID_SATO=.local/sato` in the environment first. The reference and strict builds gave byte-identical output on the pinned Linux toolchain. The 32-line report had SHA-256 `68d71a9113c78ab61db1de653505e3fa0a780614d94c746c008f9e65036fb56a`.

```bash
bash scripts/lean.sh --stdin <<'LEAN'
import CuboidCurves.LinearSystemCharts
import CuboidCurves.CuspTubeCover
import CuboidCurves.CuspTubeDepth
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 120
#check @CuboidCurves.LinearSystem.generic_eq
#check @CuboidCurves.Cusps.CuspFootDisc.cuspTubeCover_mapsTo
#check @CuboidCurves.Cusps.CuspFootDisc.chart_cuspTubeCover
#check @CuboidCurves.Cusps.translatedCuspTubeOverlap_mem_deeper_iff
LEAN
```

## Scope of the port

The overlay replaces the definitions of the small computational tables by hash sets of explicit lists and center2 by a two-element list. It proves the corresponding membership characterizations for the actual groups. PlaneOrbitReduction uses an explicit proof of center containment independent of the old filter. The original level-four generator is retained where used for soundness. Its exhaustive enumeration, the histogram theorem and the separate normalized determinant result used only by GeodesicMirrorDet are outside this target. The port builds selected modules for the height theorem. It is not a replacement for Sato's full distribution. The original path is untouched.

## Verification

The selected port now has 626 source files, with 576 CuboidCurves files, 29 RiemannRoch files and 21 certificate modules. [The port fingerprint](scripts/audit_port.py) checks a SHA-256 digest of their sorted individual hashes, the absence of native decisions and the presence of all corresponding objects after the build. Other, unselected Sato files remain in the prepared tree. The [certificate audit](scripts/check_certificates.sh) checks 64 declarations about the finite computations and six about [the chart comparisons](Tests/KernelCharts.lean). See [the 70 checks](evidence/certificates.txt) and [the full kernel replay](evidence/kernel.txt).

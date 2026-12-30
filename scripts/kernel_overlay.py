"""Local, reproducible changes to the verified Sato sources.

Called only on newly prepared copies by prepare_sato.py --kernel.
Never edit the extracted release or its existing build.
"""
from pathlib import Path
from shutil import copytree

from residue_witnesses import generate


def replace(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"anchor mismatch: {before}")
    return text.replace(before, after)


def block(text, start, end, new):
    i = text.index(start)
    j = text.index(end, i)
    return replace(text, text[i:j], new.rstrip() + "\n\n")


def finite_groups(src):
    src = replace(src, "public import CuboidCurves.Gaussian",
                  "public import CuboidCurves.Gaussian\npublic import HeightKernel.Decode")
    src = block(src, "def g2 :", "/-- The (i)-reflection", """open CuboidHeight.Certificate

def g2 : ResidueSet 2 := Std.HashSet.ofList (smallKeys.map (decode 2))

def k4 : ResidueSet 4 := Std.HashSet.ofList (bigKeys.map (decode 4))

def f4 : ResidueSet 4 := Std.HashSet.ofList (tiny.map (decode 4))""")
    src = replace(src, "def cosetKey (",
                  "def center2 : List (ResidueMatrix 2) := [scalarOne 2, z2]\n\ndef cosetKey (")
    return block(src, "/-- All order, center and reduction", "end CuboidCurves",
                 """theorem z2_mem_center : z2 ∈ center2 := by simp [center2]

theorem z2_ne_one : z2 ≠ scalarOne 2 := by decide +kernel""")


def projective(src):
    src = replace(src, "public import CuboidCurves.CongruenceTable\n", "")
    src = block(src, "private theorem canonical_rawFour_mem", "private theorem stableFourTable", "")
    src = block(src, "theorem representativeFour_mem (", "theorem exists_representativeFour_of_mem", "")
    src = replace(src, "(g4_table_exact A).mp hA", "g4_mem_is_projective_reduction A hA")
    src = block(src, "theorem congruenceFour_card", "end ComplexBall", "")
    src = replace(src, "public import CuboidCurves.ProjectiveArithmetic",
                  "public import CuboidCurves.ProjectiveArithmetic\npublic import HeightKernel.Canonical")
    src = block(src, "private theorem stableFourTable", "private theorem rawTwo_eq_scale_modTwo",
                """theorem canonical_four_scale (g : integralUnitary) {u : Gaussian (ZMod 4)}
    (hu : u ∈ scalarUnits (ZMod 4)) : canonical (scale u (rawResidue 4 g)) = canonical (rawResidue 4 g) :=
  CuboidHeight.Certificate.canonical_scale (by decide) _ hu""")
    src = block(src, "theorem canonical_two_scale", "def projectiveRepresentative",
                """theorem canonical_two_scale (g : integralUnitary) {u : Gaussian (ZMod 2)}
    (hu : u ∈ scalarUnits (ZMod 2)) : canonical (scale u (rawResidue 2 g)) = canonical (rawResidue 2 g) :=
  CuboidHeight.Certificate.canonical_scale (by decide) _ hu""")
    return replace(src, "canonical_two_from_four_stable _ (canonical_rawFour_mem g) _ hu",
                   "CuboidHeight.Certificate.canonical_scale (by decide) _ hu, projectiveModTwo")


def upper_inputs(out):
    """Keep Sato's necessary column conditions, without his large final table."""
    text = (out / "CuboidCurves/Completeness.lean").read_text(encoding="utf-8")
    text = text[:text.index("/-- First enumerate all possible reductions modulo two")]
    text = replace(text, "namespace CuboidCurves",
                   "open CuboidCurves\n\nnamespace CuboidHeight.Certificate")
    text = text.replace("private def ", "def ")
    for decl in ["theorem mem_upper2", "theorem mem_liftColumn", "theorem reduceColumn_four_two",
                 "theorem column_reduction", "theorem admits_actual_reduction"]:
        text = replace(text, "private " + decl + " ", decl + " ")
    (out / "HeightKernel/UpperInputs.lean").write_text(
        text + "end CuboidHeight.Certificate\n", encoding="utf-8")


def subgroups(src):
    src = replace(src, "public import CuboidCurves.ProjectiveCongruence",
                  "public import HeightKernel.Exact\npublic import HeightKernel.Tiny")
    src = block(src, "theorem mem_g2_iff", "/-- K₄ is the inverse image",
                """open CuboidHeight.Certificate

theorem mem_g2_iff (A : ResidueMatrix 2) :
    A ∈ g2 ↔ ∃ x : CongruenceImage 2, representativeTwo x = A :=
  two_exact.2 A

theorem representativeTwo_mem (x : CongruenceImage 2) : representativeTwo x ∈ g2 :=
  (mem_g2_iff _).mpr ⟨x, rfl⟩

theorem congruenceTwo_card : Nat.card (CongruenceImage 2) = 48 := two_exact.1

theorem congruenceFour_card : Nat.card (CongruenceImage 4) = 12288 := four_exact

theorem representativeTwo_mem_center_iff (x : CongruenceImage 2) :
    representativeTwo x ∈ center2 ↔ x ∈ Subgroup.center (CongruenceImage 2) :=
  central_test x""")
    src = block(src, "private theorem mem_k4_iff", "theorem representativeFour_mem_f4_iff",
                """theorem representativeFour_mem_k4_iff (x : CongruenceImage 4) :
    representativeFour x ∈ k4 ↔ x ∈ KFour := by
  rw [preimage_exact.2]
  constructor
  · rintro ⟨y, h⟩
    exact representativeFour_injective h ▸ y.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

theorem kFour_card : Nat.card KFour = 512 := preimage_exact.1

private theorem f4_has_square_group_lift (A : ResidueMatrix 4) (hA : A ∈ f4) :
    ∃ x : KFour, x ∈ Uniformization.squares KFour ∧ representativeFour x.val = A := by
  obtain ⟨B, hB, C, hC, h⟩ := lifts_f4 A hA
  obtain ⟨x, rfl⟩ := (preimage_exact.2 B).mp hB
  obtain ⟨y, rfl⟩ := (preimage_exact.2 C).mp hC
  refine ⟨x^2 * y^2, Subgroup.mul_mem _ (Uniformization.sq_mem_squares (G := KFour) x)
    (Uniformization.sq_mem_squares (G := KFour) y), ?_⟩
  change representativeFour (x.val^2 * y.val^2) = A
  simpa only [pow_two, representativeFour_mul] using h""")
    src = replace(src, "exact f4_generators_and_closure.1", "exact one_f4")
    src = block(src, "      have h := List.all_eq_true.mp (List.all_eq_true.mp f4_generators",
                "    let H := subgroupOfIdempotent", "      exact mul_f4 ha hb")
    src = block(src, "      have hm := (mem_squareResidues_iff", "    exact hle hx",
                """      rw [pow_two, representativeFour_mul, mem_f4_key]
      have hx : representativeFour a.val ∈ table 4 bigKeys :=
        (representativeFour_mem_k4_iff _).mpr a.property
      obtain ⟨k, hk, he⟩ := mem_table.mp hx
      rw [← he]
      exact (big_spec k hk).2.2.2.2.2""")
    return replace(src, "finite_group_data.2.2.2.2.2.2.1", "size_f4")


def center_use(src):
    return src.replace("finite_group_data.2.2.2.2.1", "z2_ne_one").replace(
        "finite_group_data.2.2.2.1", "z2_mem_center")


def torsion_proof(src):
    # The checked target does not import GeodesicMirrorDet. Its independent
    # normalized determinant theorem remains in the unmodified release.
    src = src[src.index("theorem torsion_residue_checks"):src.index("theorem normalized_determinant_checks")]
    header = """module

public import HeightKernel.Involutions

@[expose] public section

namespace CuboidCurves

"""
    return header + replace(src, "  native_decide", "  exact CuboidHeight.Certificate.torsion_checked") + \
        "end CuboidCurves\n"


def involutions(src, proof):
    src = replace(src, "module\n", "module\n\npublic import HeightKernel.Involutions\n")
    return replace(src, "  native_decide", f"  exact CuboidHeight.Certificate.{proof}")


def cusp_base(out):
    src = (out / "CuboidCurves/Cusps.lean").read_text(encoding="utf-8")
    src = src[:src.index("theorem cusp_residue_tables")]
    src = replace(src, "module\n", "module\n\npublic import HeightKernel.CuspData\n")
    src = block(src, "def cuspImage :", "/-- Projective residues of", """def cuspImage : ResidueSet 2 :=
  Std.HashSet.ofList (CuboidHeight.Certificate.cuspKeys.map (CuboidHeight.Certificate.decode 2))""")
    (out / "HeightKernel/CuspBase.lean").write_text(
        src + "end CuboidCurves.Cusps\n", encoding="utf-8")


def cusps(src):
    header = """module

public import HeightKernel.CuspTables

@[expose] public section

open scoped Matrix

namespace CuboidCurves.Cusps

"""
    src = header + src[src.index("theorem cusp_residue_tables"):]
    src = src.replace("  native_decide", "  exact CuboidHeight.Certificate.full_cusp_tables", 1)
    return replace(src, "  native_decide", "  exact CuboidHeight.Certificate.translation_cases")


def cusp_count(src):
    src = replace(src, "module\n", "module\n\npublic import HeightKernel.CuspFour\n")
    src = block(src, "private def lambdaCuspTable :", "/-- The cuboid group has 48 orbits",
                """private theorem lambdaCuspReduction_card : Nat.card lambdaCuspReduction = 256 := by
  apply CuboidHeight.Certificate.count_cusp_join fFour_normal
  intro A
  rw [CuboidHeight.Certificate.motion_list]
  change A ∈ boundedFourCusps ↔ _
  rw [boundedFourCusps_exact]
  constructor
  · rintro ⟨g, hg, he⟩
    exact ⟨reduceFourProjective g, Subgroup.mem_map_of_mem reduceFourProjective hg, he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨g, hg, he⟩""")
    return replace(src, "  native_decide", """  exact ⟨CuboidHeight.Certificate.cusp_contains, CuboidHeight.Certificate.cusp_covered,
    CuboidHeight.Certificate.cusp_contains_center⟩""")


def orbit_table(src, mirror=False):
    src = replace(src, "module\n", "module\n\npublic import HeightKernel.Filter\n")
    size = """  · unfold centralSaturation
    rw [CuboidHeight.Certificate.filter_size]
    decide +kernel"""
    cover = """    apply CuboidHeight.Certificate.filter_all
    decide +kernel"""
    if mirror:
        proof = ("  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n" + size + "\n" + size +
                 "\n  · decide +kernel\n  · decide +kernel\n  · unfold covers\n" +
                 cover + "\n  · unfold covers\n" + cover)
    else:
        proof = "  constructor\n" + size + "\n  ·\n" + cover
    return replace(src, "  native_decide", proof)


def generic_point(src):
    # The single long rewrite in generic_eq grows during empty-kernel replay.
    # Compare each chart separately with the same product chart.
    return block(src, "theorem generic_eq ", "omit [IsDomain A] in\ntheorem irrelevant_span", """theorem _root_.CuboidHeight.Certificate.generic_product {i j : ι} (hi : s i ≠ 0)
    (hx : evaluate k s x ≠ 0) (hx₂ : x ∈ degree k s 2)
    (he : x = generator k s i * generator k s j) :
    generic k s hi = Spec.map (CommRingCat.ofHom (fraction k s hx)) ≫
      Proj.awayι (degree k s) x hx₂ (by decide) := by
  rw [generic,
    ← fraction_awayMap k s (eval_generator_ne_zero k s hi) hx (generator_mem_degree k s j) he,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, standard, Proj.SpecMap_awayMap_awayι]

theorem generic_eq {i j : ι} (hi : s i ≠ 0) (hj : s j ≠ 0) :
    generic k s hi = generic k s hj := by
  have hx : evaluate k s (generator k s i * generator k s j) ≠ 0 := by
    rw [map_mul, evaluate_generator, evaluate_generator]
    exact mul_ne_zero hi hj
  have hx₂ : generator k s i * generator k s j ∈ degree k s 2 :=
    SetLike.mul_mem_graded (generator_mem_degree k s i) (generator_mem_degree k s j)
  exact (CuboidHeight.Certificate.generic_product k s hi hx hx₂ (j := j) rfl).trans
    (CuboidHeight.Certificate.generic_product k s hj hx hx₂ (j := i) (mul_comm _ _)).symm""")


def tube_cover(src):
    # Keep the original chart arguments and compare first coordinates explicitly.
    marker = "theorem CuspFootDisc.cuspTubeCover_mapsTo "
    src = replace(src, marker, """theorem _root_.CuboidHeight.Certificate.tube_horizontal (R : ℝ) (p : CompletedCuspTube 4 R) :
    (completedCuspTubeSquare R p).val.1 = p.val.1 := by
  have hv : (completedCuspTubeSquare R p).val = cuspTubeSquare p.val := rfl
  have hf : ∀ q : ℂ × ℂ, (cuspTubeSquare q).1 = q.1 := fun _ => rfl
  exact (congrArg Prod.fst hv).trans (hf p.val)

""" + marker)
    horizontal = """  have hq : (completedCuspTubeSquare R p).val.1 ∈ Metric.ball D.center D.radius := by
    rw [CuboidHeight.Certificate.tube_horizontal]
    exact hp"""
    src = replace(src, """  rw [cuspTubeCover_apply]
  exact D.chart_source_mem plane_tubeLevel hp""", horizontal + """
  rw [cuspTubeCover_apply]
  exact D.chart_source_mem plane_tubeLevel hq""")
    return replace(src, "  have hq : (completedCuspTubeSquare R p).val.1 ∈ Metric.ball D.center D.radius := hp",
                   horizontal)


def tube_depth(src):
    # Pull x back by the homeomorphism, keeping the two subtypes distinct.
    return block(src, "  let e := (translateBallOrbitHomeomorph H g).subtype",
                 "end\nend CuboidCurves.Cusps", """  let e := (translateBallOrbitHomeomorph H g).subtype (mem_orbitHoroball_translate_iff H g R)
  have hval : translateBallOrbitHomeomorph H g (e.symm x).val = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hmem := mem_orbitHoroball_translate_iff H g S (e.symm x).val
  rw [hval] at hmem
  have hov : translatedCuspTubeOverlap H g m hm hCenter hR x =
      baseCuspTubeOverlap H m hm hCenter hR (e.symm x) :=
    Homeomorph.trans_apply e.symm (baseCuspTubeOverlap H m hm hCenter hR) x
  rw [hov]
  exact hmem.symm.trans (baseCuspTubeOverlap_mem_deeper_iff H m hm hCenter hR hRS (e.symm x))""")


def install(out):
    copytree(Path("HeightKernel"), out / "HeightKernel")
    with (out / "lakefile.toml").open("a") as lake:
        lake.write('\n[[lean_lib]]\nname = "HeightKernel"\n')
    upper_inputs(out)
    cusp_base(out)
    generate(out / "HeightKernel")
    torsion = out / "CuboidCurves/Torsion.lean"
    src = torsion.read_text(encoding="utf-8")
    cut = src.index("theorem torsion_residue_checks")
    (out / "HeightKernel/Characteristic.lean").write_text(
        src[:cut] + "end CuboidCurves\n", encoding="utf-8")
    for name, patch in [
        ("LinearSystemCharts", generic_point),
        ("CuspTubeCover", tube_cover),
        ("CuspTubeDepth", tube_depth),
        ("FiniteGroups", finite_groups),
        ("Soundness", lambda s: replace(s, "private theorem unitary_scalar",
                                        "theorem unitary_scalar")),
        ("ProjectiveCongruence", projective),
        ("CongruenceSubgroups", subgroups),
        ("PlaneOrbitReduction", lambda s: replace(s,
            "Std.HashSet.mem_toList.mp (List.mem_filter.mp hc).1",
            "CuboidHeight.Certificate.center_subset hc")),
        ("NegativeUnitOrbits", orbit_table),
        ("MirrorOrbitReduction", lambda s: orbit_table(s, True)),
        ("PlaneMirrorExistence", center_use),
        ("LauricellaGenerators", center_use),
        ("Torsion", torsion_proof),
        ("Cusps", cusps),
        ("CuspCounting", cusp_count),
        ("CuspMotionCongruence", lambda s: replace(s, "  native_decide",
            "  exact fun u a b t _ => CuboidHeight.Certificate.membership_cases u a b t")),
        ("LambdaInteriorInvolution", lambda s: involutions(s, "special_checked")),
        ("PlaneInteriorInvolution", lambda s: involutions(s, "plane_checked")),
    ]:
        file = out / "CuboidCurves" / (name + ".lean")
        file.write_text(patch(file.read_text(encoding="utf-8")), encoding="utf-8")
        print(f"Applied local proof changes to {name}")

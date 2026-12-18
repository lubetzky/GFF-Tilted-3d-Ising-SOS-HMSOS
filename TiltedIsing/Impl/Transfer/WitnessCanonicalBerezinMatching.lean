-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
public import TiltedIsing.Impl.RG.RGBerezin
import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertionNode

public section
namespace TiltedIsing.Impl.Transfer

open Classical Lozenge Dimers Grassmann RG

private theorem patternFamily_completion_empty_iff {T : RGTorusShape}
    (C : Finset (RGTorusPattern T)) (M : RGTorusPerfectEdgeMatching T) :
    IsRGBerezinInsertionCompletion ∅ C M ↔ IsAllowedRGFamily M.1 C := by
  let row (e : RGTorusEdgeOrbit T) := (rgBerezinOrbitPair e).1
  let ps := (Finset.univ : Finset (RGTorusPattern T)).toList.filter (fun P => P ∈ C)
  let es := ps.flatMap fun P => P.1.toList
  have hps (P : RGTorusPattern T) : P ∈ ps ↔ P ∈ C := by simp [ps]
  have hes (e : RGTorusEdgeOrbit T) : e ∈ es ↔ ∃ P ∈ C, e ∈ P.1 := by
    simp [es, List.mem_flatMap, hps]
  have hblack (e : RGTorusEdgeOrbit T) : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
    simp [rgTorusEdgeOrbitSupport]
  have hrow ⦃e f : RGTorusEdgeOrbit T⦄ (he : e ∈ M.1) (hf : f ∈ M.1)
      (h : row e = row f) : e = f := by
    have hcoord : e.1.1.1 = f.1.1.1 := by
      simpa [row, rgBerezinOrbitPair, rgBerezinBlackEndpoint] using
        congrArg (rgBerezinCoordinateIndex T) h
    have hend : e.1.1 = f.1.1 := Prod.ext hcoord (e.1.2.trans f.1.2.symm)
    by_contra hne
    exact (Finset.disjoint_left.mp (M.2.1 e he f hf hne)) (hblack e)
      (hend ▸ hblack f)
  have htest : IsRGBerezinInsertionCompletion ∅ C M ↔
      (es.map row).Nodup ∧ ∀ e ∈ es, e ∈ M.1 := by
    simp [IsRGBerezinInsertionCompletion, es, ps, row, rgInsertedPatternFamilyEdgeList,
      List.map_map, Function.comp_def]
  rw [htest]
  constructor
  · rintro ⟨hn, hsub⟩
    have hn' := List.nodup_flatMap.mp (List.Nodup.of_map row hn)
    intro P hP
    refine ⟨fun e he => hsub e ((hes e).2 ⟨P, hP, he⟩), ?_⟩
    intro Q hQ hne
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    obtain ⟨e, he, hev⟩ := Finset.mem_biUnion.mp hvP
    obtain ⟨f, hf, hfv⟩ := Finset.mem_biUnion.mp hvQ
    by_cases hef : e = f
    · subst f
      have hd := List.Pairwise.forall hn'.2 ((hps P).2 hP) ((hps Q).2 hQ) hne
      exact (List.disjoint_left.mp hd) (Finset.mem_toList.mpr he) (Finset.mem_toList.mpr hf)
    · exact (Finset.disjoint_left.mp (M.2.1 e (hsub e ((hes e).2 ⟨P,hP,he⟩))
        f (hsub f ((hes f).2 ⟨Q,hQ,hf⟩)) hef)) hev hfv
  · intro h
    have hsub (e : RGTorusEdgeOrbit T) (he : e ∈ es) : e ∈ M.1 := by
      obtain ⟨P, hP, heP⟩ := (hes e).1 he
      exact (h P hP).1 heP
    refine ⟨List.Nodup.map_on (fun e he f hf hef => hrow (hsub e he) (hsub f hf) hef) ?_, hsub⟩
    apply List.nodup_flatMap.mpr
    refine ⟨fun P _ => Finset.nodup_toList P.1, ?_⟩
    have hnd : ps.Nodup := (Finset.nodup_toList _).filter _
    refine hnd.imp_of_mem ?_
    intro P Q hP hQ hne
    apply List.disjoint_left.mpr
    intro e he hf
    exact (Finset.disjoint_left.mp ((h P ((hps P).1 hP)).2 Q ((hps Q).1 hQ) hne))
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_toList.mp he, hblack e⟩)
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_toList.mp hf, hblack e⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the matching-sum identity used in the proof of Theorem 5.39 [`thm:canonical-local-limit`].
The zero-source Berezin generating function equals the signed twisted
matching sum with the positive completion as amplitude (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).
The equality holds for every twist in the orientation convention, including
twists with a singular quadratic kernel. -/
theorem rgBerezin_zero_eq_witnessTwistedMatchingSum {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1) :
    rgBerezin D β hβ ξ hξ T hT w y hy (fun _ => 0) =
      witnessTwistedMatchingSum w
        (fun M => rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1) y := by
  let a := rgBerezinEdgeCoefficient T w y
  let K := rgBerezinWeightedKernel a
  have hK : rgBerezinTorusKernel w y = K := by
    ext row col
    rw [rgBerezinTorusKernel_apply_eq_directions]
    rfl
  have h := rgBerezin_fixedInsertion_source_expansion D β ξ hT w y K hK 1
  simp only [one_mul] at h
  unfold rgBerezin witnessTwistedMatchingSum
  rw [h]
  calc
    _ = ∑ C : Finset (RGTorusPattern T), ∑ M : RGTorusPerfectEdgeMatching T,
        if IsAllowedRGFamily M.1 C then
          (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
            rgInsertedPatternFamilyActivity D β ξ hT C else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      have hfactor := rgBerezin_markedMonomial_family_factor D β ξ hT w y 1 ∅ C
      simp only [Finset.toList_empty, List.map_nil, List.prod_nil, one_smul, one_mul,
        List.nil_append] at hfactor
      rw [hfactor, rgBerezin_forcedEdgeList_integral]
      apply Finset.sum_congr rfl
      intro M _
      have hequiv := patternFamily_completion_empty_iff C M
      simp only [IsRGBerezinInsertionCompletion, Finset.toList_empty, List.nil_append] at hequiv
      by_cases hallowed : IsAllowedRGFamily M.1 C
      · rw [if_pos (hequiv.mpr hallowed), if_pos hallowed]
        unfold rgBerezinMatchingSign rgBerezinMatchingEdgeWeight
        change _ * _ * (∏ e ∈ M.1, a e) = _ * (∏ e ∈ M.1, a e) * _
        ac_rfl
      · rw [if_neg (fun h => hallowed (hequiv.mp h)), if_neg hallowed]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro M _
      unfold rgTorusPatternCompletion
      rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro C _
      split_ifs
      · rw [rgInsertedPatternFamilyActivity, Complex.ofReal_prod]
      · simp

/-- Statement for `eq:twist-dominated-by-positive` (eq. (5.50) [`eq:twist-dominated-by-positive`]).
The left side is the actual zero-source Berezin partition at an arbitrary
unit character. The sum on the right is the positive canonical partition
with the same admissible coefficients, torus and liquid weights. -/
theorem rgBerezin_zero_norm_le_canonicalPartition {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
    ‖rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0)‖ ≤
      ∑' M : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w M := by
  rw [rgBerezin_zero_eq_witnessTwistedMatchingSum, tsum_fintype]
  simpa only [interactingWitnessCanonicalWeight_eq, mul_comm (rgTorusPatternCompletion _ _)] using
    witnessTwistedMatchingSum_norm_le w
      (fun M => rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1)
      (fun M => (D.torusWeight_positive β hβ ξ hξ T hT M).le) y hy

end TiltedIsing.Impl.Transfer

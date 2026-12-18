-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectSupport
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectWeight
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # The shell defect in a pinned exterior norm

At a fixed tuple the retained supports are subsets of the incoming
union. A spare diameter exponent pays the output weight, and the
valence reserve pays for the finite sum over retained coordinates.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

open Classical in
/-- The one-tuple shell defect has an inverse-square envelope in the
pinned output norm. The pin must belong to an incoming support. -/
theorem taylorTupleLiftDefect_pinned_le_of_valence
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {L : ℝ} (_hL : 0 < L) {N : ℕ} (_hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → ∀ {r : ℕ}
        (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
        (anchor : Fin (r+1) → ℝ × ℝ),
      let X := fun g : Fin (2*taylorJetDim N) =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
      (∀ i, anchor i ∈ (U i).image X) →
      ∀ {ρ : ℝ}, 1 ≤ ρ → ∀ g : Fin (2*taylorJetDim N),
      let ℓ := L / (2 : ℝ)^k
      let diameter (S : Finset (Fin (2*taylorJetDim N))) :=
        Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
      let n := ∑ i, (U i).card
      let A := (2 * max 1 ((taylorLiftGramBound P c0)^2))^n *
        (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) *
          ∏ i, Real.exp ((2*b + b/2) * diameter (U i)))
      let env x y := ENNReal.ofReal (taylorDefectLine C (b/2) ℓ (X x) (X y))
      let D := P.taylorTupleLiftDefect c0 L N k z U anchor
      (∑ S : Finset (Fin (2*taylorJetDim N)), if g ∈ S then
        ENNReal.ofReal (‖(monomialBasis (taylorJetDim N)).coord S D‖ * Real.exp ((b/2) * diameter S)) *
          ENNReal.ofReal (ρ^S.card)
        else 0) ≤
      if g ∈ Finset.univ.biUnion U then ENNReal.ofReal (2*ρ)^n *
        (ENNReal.ofReal A * ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
            (U (firstTreeLabelledParent T j)) (U j.succ))
      else 0 := by
  obtain ⟨C,b,K,hC,hb,hbc,hK,hbound⟩ := P.norm_taylorTupleDefect_readout_le_of_diameterBounds
    c0 hc hcap
  refine ⟨C,b,K,hC,hb,hbc,hK,?_⟩
  intro L hL N hN k z hz hℓ r U heven anchor X ha ρ hρ g ℓ diameter n A env D
  let T := Finset.univ.biUnion U
  let W (S : Finset (Fin (2*taylorJetDim N))) := Real.exp ((b/2) * diameter S)
  let M := ENNReal.ofReal A * ∑ tree : {tree : Finset (ForestPair (Fin (r+1))) // tree ∈ wickSpanningTrees},
    ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
      (U (firstTreeLabelledParent tree j)) (U j.succ)
  let q (S : Finset (Fin (2*taylorJetDim N))) := (monomialBasis (taylorJetDim N)).coord S
  let p (S : Finset (Fin (2*taylorJetDim N))) := (W S : ℂ) • q S
  have hW (S : Finset (Fin (2*taylorJetDim N))) (hS : S ⊆ T) : W S ≤ W T := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (half_pos hb).le
    apply Real.sqrt_le_sqrt
    exact Metric.diam_mono (Finset.coe_subset.mpr (Finset.image_subset_image hS))
      (T.image _).finite_toSet.isBounded
  have hw (S) : 0 ≤ W S := Real.exp_nonneg _
  have hcoord (S : Finset (Fin (2*taylorJetDim N))) (hS : S ⊆ T) :
      ENNReal.ofReal (‖q S D‖ * W S) ≤ M := by
    have h := hbound hL hN k hz hℓ U heven anchor ha (p S) 1 zero_le_one (fun E => ?_)
    · change ENNReal.ofReal ‖p S D‖ ≤ ENNReal.ofReal (1*A) *
        (∑ tree : {tree : Finset (ForestPair (Fin (r+1))) // tree ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
            (U (firstTreeLabelledParent tree j)) (U j.succ)) at h
      simpa only [p, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw S), mul_comm (W S), one_mul, M] using h
    · let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
      let f := tupleGen U ∘ firstTreeRoleExternalSlot role E.property
      change ‖p S (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
        (fun i => Pi.single (f i) 1))‖ ≤ 1 * W T
      have hu := firstTreeExternalBasisWord_coord_norm f S
      have hu' : ‖q S (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
          (fun i => Pi.single (f i) 1))‖ ≤ 1 := by
        have h1 := hu.trans (show (if S = Finset.univ.image f then (1 : ℝ) else 0) ≤ 1 by
          split_ifs <;> norm_num)
        simpa only [q, Function.comp_def, Pi.basisFun_apply] using h1
      simp only [p, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw S), one_mul]
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) hu').trans (hW S hS)
  change (∑ S, if g ∈ S then ENNReal.ofReal (‖q S D‖ * W S) * ENNReal.ofReal (ρ^S.card)
    else 0) ≤ if g ∈ T then ENNReal.ofReal (2*ρ)^n * M else 0
  have hzS (S : Finset (Fin (2*taylorJetDim N))) (hS : ¬S ⊆ T) : q S D = 0 :=
    P.coord_taylorTupleLiftDefect_eq_zero_of_not_subset c0 L N k z U heven anchor S hS
  split_ifs with hg
  · have hn : T.card ≤ n := Finset.card_biUnion_le
    calc
      _ ≤ ∑ S : Finset (Fin (2*taylorJetDim N)), if S ⊆ T then
          ENNReal.ofReal (ρ^n) * M else 0 := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hS : S ⊆ T
        · rw [ite_eq_left hS]
          split_ifs with hgs
          · rw [mul_comm (ENNReal.ofReal (‖q S D‖ * W S))]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (pow_le_pow_right₀ hρ ((Finset.card_le_card hS).trans hn))) (hcoord S hS)
          · exact zero_le
        · rw [ite_eq_right hS, hzS S hS]
          simp
      _ = (2 : ℝ≥0∞)^T.card * (ENNReal.ofReal (ρ^n) * M) := by
        rw [← Finset.sum_filter, Finset.sum_const]
        have hpow : Finset.univ.filter (fun S => S ⊆ T) = T.powerset := by ext S; simp
        rw [hpow, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_pow,
          ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (zero_le_one.trans hρ), mul_assoc]
        exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) hn) le_rfl
  · apply le_of_eq
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases hgs : g ∈ S
    · rw [ite_eq_left hgs, hzS S (fun h => hg (h hgs))]
      simp
    · exact ite_eq_right hgs

end TiltedIsing.Impl.Reference.GMT20Parameters

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedVariation
public import TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # The torus shell estimate on mixed incoming coefficient families -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The weighted BBF estimate for a balanced placement also
holds for arbitrary finite pinned input measures, including cutoff
differences in any prescribed input coordinate. -/
theorem referenceUV_torusMixedShellPlacement_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_restoreCoefficient L (K i)
    let D := fun (x : ∀ i, X i) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1) h M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
          ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  classical
  intro role m A E X μ D keep ν
  let T := ReferenceUVSquareTorus L
  let I : Fin (s+1) → Type := fun i => Fin (f' i) ⊕ Fin (q' i)
  let R := fun (p : (Fin (s+1) → T) × (∀ i, X i)) i =>
    referenceUV_restoreLift L (p.1 i,p.2 i)
  let slot := (jetKernelOneStepInputEnum f').symm ∘ firstTreeBalancedRoleEnum role hc
  let B := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd m k))
  let W := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd m k))
  let F := fun k : Fin (firstTreeRoleCount role .external) =>
    let z := slot (Fin.natAdd (m+m) k)
    (κ z.1 z.2).elim 0 E
  let K0 : Fin f ⊕ Fin q → Σ i, I i :=
    Sum.elim (fun z => ⟨(e z).1, .inl (e z).2.val⟩) (fun z => ⟨(t z).1, .inr (t z).2⟩)
  let B0 : Fin m → Σ i, I i := fun k => ⟨(B k).1, .inl (B k).2⟩
  let W0 : Fin m → Σ i, I i := fun k => ⟨(W k).1, .inl (W k).2⟩
  have hd : Continuous D :=
    referenceUV_torusPlacedCumulant_continuous L hL M (h-1) h β κ E ((monomialBasis d).coord u)
  have hH := referenceUV_torusRestoreProduct_weightedVariation_le L K D hd keep
    (referenceUV_torusRetainedSlots_measurable _ e t) a
    (referenceUV_torusSteinerWeight L δ) (referenceUV_torusSteinerWeight_measurable L δ)
  refine hH.trans ?_
  have hr (x : ∀ i, X i) : D x = gaussianMarkedTreeCoefficient A id id F
      (referenceUV_torusOccurrenceCovariance L hL M (h-1) 1
        (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
        (fun k => x (B k).1 (.inl (B k).2)) (fun k => x (W k).1 (.inl (W k).2))) u := by
    have hin := referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M (h-1) 1 β κ E heven hc x u
    have hstep : h - 1 + (↑(1 : ℕ) : ℤ) = h := by omega
    dsimp only at hin
    change (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL (h-1)
        (h-1 + (↑(1 : ℕ) : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i))) = _ at hin
    rw [hstep] at hin
    exact hin
  have hk (x : ∀ i, X i) : keep x = fun z => x (K0 z).1 (K0 z).2 := by
    funext z
    cases z <;> rfl
  have hbbf := referenceUV_torusShellBBF_integral_le L hL hL₁ M h hh hM δ hδ (K0 a).1
    B0 W0 (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
    A rfl rfl F u K0 (fun i => (K i).variation) η hη
  refine le_trans ?_ (hbbf.trans ?_)
  · apply lintegral_mono
    intro p
    change ‖D (R p)‖ₑ * referenceUV_torusSteinerWeight L δ
      (referenceUV_wrapReanchor L a (keep (R p))) ≤ _
    rw [referenceUV_torusSteinerWeight_wrap, hr, hk]
    exact le_of_eq (mul_comm _ _)
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun H hH' => ?_
  have hF (k : Fin (firstTreeRoleCount role .external)) : ∃ l, F k = E l := by
    let z := slot (Fin.natAdd (m+m) k)
    have hr := firstTreeBalancedRoleEnum_external role hc k
    change (match κ z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then .fastBlack else .fastWhite) = .external at hr
    cases hd : κ z.1 z.2 with
    | none =>
      simp only [hd] at hr
      split at hr <;> contradiction
    | some l => exact ⟨l, by simp [F, z, hd]⟩
  choose c hc using hF
  have heF : F = (Pi.basisFun ℂ (Fin (2*d))) ∘ (b ∘ c) := funext hc
  have hnorm : ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ _ F)‖ ≤ 1 := by
    rw [heF]
    exact (firstTreeExternalBasisWord_coord_norm (b ∘ c) u).trans (by split <;> norm_num)
  gcongr
  exact mul_le_of_le_one_right (by positivity) hnorm

/-- Restoring the cutoff difference agrees with subtracting the
restored measures, including the signs on the lift. -/
theorem referenceUV_restoreCoefficient_sub
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    referenceUV_restoreCoefficient L (μ-ν) =
      referenceUV_restoreCoefficient L μ - referenceUV_restoreCoefficient L ν := by
  haveI : IsFiniteMeasure (μ-ν).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have h := referenceUV_restoreCoefficient_add L (μ-ν) ν
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- An actual difference of two restored spatial contractions
splits into terms with one differenced pinned input and the
appropriate one of the two cutoffs at every other input. -/
theorem referenceUV_torusRestoreWeightedPushforward_sub_eq_sum
    {b : ℕ} {f' q' : Fin b → ℕ} {Y : Type*} [MeasurableSpace Y]
    (L : ℝ) [Fact (0 < L)]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (D : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → ℂ) (hD : Continuous D)
    (keep : (∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) → Y) :
    let W (i j : Fin b) := if j = i then K j - J j else if j < i then K j else J j
    let P (X : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      (((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (X i))).withDensity
        D (ContinuousLinearMap.mul ℝ ℂ)).map keep)
    P K-P J = ∑ i, P (W i) := by
  classical
  intro W P
  let μ (i : Fin b) := referenceUV_restoreCoefficient L (K i)
  let ν (i : Fin b) := referenceUV_restoreCoefficient L (J i)
  let U (i j : Fin b) := if j = i then μ j - ν j else if j < i then μ j else ν j
  haveI (i j : Fin b) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  haveI (j : Fin b) : IsFiniteMeasure (μ j).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L (K j))
  haveI (j : Fin b) : IsFiniteMeasure (ν j).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L (J j))
  have hU (i : Fin b) : U i = fun j => referenceUV_restoreCoefficient L (W i j) := by
    funext j
    unfold U W
    split_ifs
    · exact (referenceUV_restoreCoefficient_sub L (K j) (J j)).symm
    · rfl
    · rfl
  have hI (i : Fin b) : (referenceUV_coefficientProduct (U i)).Integrable D := by
    rw [hU]
    exact referenceUV_torusRestoreProduct_integrable L (W i) D hD
  have h := referenceUV_weightedContraction_sub_eq_sum μ ν D keep
    (referenceUV_torusRestoreProduct_integrable L K D hD)
    (referenceUV_torusRestoreProduct_integrable L J D hD) hI
  let E (κ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
    ((referenceUV_coefficientProduct κ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
  change E μ-E ν = ∑ i, E (U i) at h
  simp_rw [hU] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual balanced placement difference pays the BBF estimate
with exactly one differenced input measure. No comparison of the
total variations of the two incoming kernels is needed. -/
theorem referenceUV_torusPlacedDifference_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X i := (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let D (x : ∀ i, X i) := (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL (h-1) h M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let P (V : ∀ i, VectorMeasure (X i) ℂ) :=
      ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
        D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    letI : DecidableRel ((· = ·) : Fin (s+1) → Fin (s+1) → Prop) := inferInstance
    let W (i j : Fin (s+1)) := if i = j then K j - J j else if j < i then K j else J j
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y
      ∂(referenceUV_wrappedCoefficientReanchor L a (P K - P J)).variation) ≤
      ∑ i : Fin (s+1), ∑ S ∈ wickSpanningTrees,
        ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          ((∏ j, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(W i j).variation) *
            ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
            ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  classical
  intro role m A E X D keep P W
  have hD : Continuous D :=
    referenceUV_torusPlacedCumulant_continuous L hL M (h-1) h β κ E ((monomialBasis d).coord u)
  have hTel : P K - P J = ∑ i, P (W i) := by
    have ht := referenceUV_torusRestoreWeightedPushforward_sub_eq_sum L K J D hD keep
    change _ = ∑ i : Fin (s+1), P (fun j => if j = i then K j - J j else if j < i then K j else J j) at ht
    exact ht.trans (Finset.sum_congr rfl (fun i _ => congrArg P (funext (fun j => by simp [W, eq_comm]))))
  rw [hTel, map_sum]
  refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  haveI (j : Fin (s+1)) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  exact referenceUV_torusMixedShellPlacement_steinerVariation_le (s := s) L hL hL₁ M h hh hM
    q' f' (W i) β κ e t u b a heven hc δ hδ η hη

/-- The absolute history sum for one placed and color-matched term.
Its incoming mass can be a product or a sum of products with one
differenced block. -/
@[expose] noncomputable def referenceUV_torusPlacementHistoryBudget
    {b t : ℕ} (F : Fin b → ℕ) (G : ℝ) (η : ℝ≥0∞)
    (W : ℝ≥0∞) (α : Fin t → Bool × Bool)
    (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin t)) : ℝ≥0∞ := by
  classical
  exact if hk : referenceUV_hasUniquePlacementLabels κ then
    let e := referenceUV_placedSlotEquiv κ hk
    if ∀ l, α l = β (e l).1 (e l).2.val then
      let role := referenceUV_torusPlacedRole β κ
      if hl : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily F)
          (firstTreeBalancedRoleEnum role hl)
        ∑ T ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories T.toList A.blackVertex A.whiteVertex,
          W * η^(b-1) * ENNReal.ofReal (G^(firstTreeRoleCount role .fastBlack - (b-1)))
      else 0
    else 0
  else 0

end TiltedIsing.Impl.RG

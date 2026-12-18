-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegral
import Mathlib.Tactic

/-! # Fourier readout of the placements of one family of incoming words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- For one choice of incoming words, their Fourier-tested substituted
cumulant pairs exactly with the sum of retained-slot pushforwards.
The complete placement expansion discards repeated, missing and
mismatched fermion labels. -/
theorem referenceUV_torusShellWord_pair_fourier_eq_placements
    {b q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (r' q' f' : Fin b → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ a, Measurable (φ a)) (bφ : ∀ a y, ‖φ a y‖ ≤ 1)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let C := -referenceUV_bandCovariance L hL h k M
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let P := referenceUV_fourierTestMap L hL M α p E
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M k n (j i)
    let Q := fun i (x : X i) l => referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l))
    let F := fun i (x : X i) => ∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (x (.inr a))
    let B := fun i (x : X i) => F i x • ExteriorAlgebra.ιMulti ℂ (f' i)
      (fun l => (Q i x l, P (Q i x l)))
    let ψ := fun a y => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p a).val (if (α a).2 then y else -y))
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))
    let τ := referenceUV_coefficientProduct μ
    let A := ∀ i, Fin (f' i) → Option (Fin u.card)
    letI : DecidablePred (fun κ : A => referenceUV_hasUniquePlacementLabels κ) :=
      Classical.decPred _
    let read := (monomialBasis d).coord u
    let D := fun (κ : A) (x : ∀ i, X i) =>
      read (gaussianCovarianceJointCumulant C (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    read (gaussianCovarianceJointCumulant C (fun i => ∑ l,
      (∫ᵛ x, basis.coord l (B i x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis l)) =
    ∑ κ : A, if hκ : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hκ
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
          ((τ.withDensity (D κ) (ContinuousLinearMap.mul ℝ ℂ)).map
            (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t))]
      else 0
    else 0 := by
  classical
  intro C E P X μ Q F B ψ g τ A read D
  have (i : Fin b) : IsFiniteMeasure (μ i).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ i) (β i) M k n (j i)
  have hF (i : Fin b) : Measurable (F i) :=
    Finset.measurable_prod _ fun a _ => (hφ _).comp (measurable_pi_apply (.inr a : Fin (f' i) ⊕ Fin (q' i)))
  have hbF (i : Fin b) (x : X i) : ‖F i x‖ ≤ 1 := by
    rw [show F i x = ∏ a : Fin (q' i), φ (t.symm ⟨i,a⟩) (x (.inr a)) from rfl, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => bφ _ _
  have hB (i : Fin b) (l : J) : (μ i).Integrable (fun x => basis.coord l (B i x)) := by
    simpa only [B, map_smul] using
      referenceUV_torusSubstitutedWord_integrable L hL M k n v hv (χ i) (β i) (j i) P
        basis (F i) (hF i) (hbF i) l
  have hψ (a) : Measurable (ψ a) := by
    have hc : Continuous (referenceDensityTorusRawFourierPhase L (p a).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    by_cases ha : (α a).2
    · simpa only [ψ, ite_eq_left ha, Function.comp_def] using
        (Complex.continuous_exp.comp hc).measurable
    · simpa only [ψ, ite_eq_right ha, Function.comp_def] using (Complex.continuous_exp.comp
        (hc.comp (continuous_neg : Continuous (fun y : ℝ × ℝ => -y)))).measurable
  have hbψ (a y) : ‖ψ a y‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  let V (i : Fin b) (x : X i) (l : Fin (f' i)) (a : Fin u.card) : ℂ :=
    if α a = β i l then ψ a (x (.inl l)) else 0
  have hP (i : Fin b) (x : X i) (l : Fin (f' i)) : P (Q i x l) = ∑ a, V i x l a • E a := by
    rw [show P (Q i x l) = referenceUV_fourierTestMap L hL M α p E
        (referenceUV_positionFieldVector L hL M (β i l).1 (β i l).2 (x (.inl l))) from rfl,
      referenceUV_fourierTestMap_positionFieldVector]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : α a = β i l
    · simp only [V, ψ, ← ha, ite_true]
    · simp only [V, ite_eq_right ha, Prod.mk.eta]
  let wt (κ : A) (i : Fin b) (x : X i) := F i x * ∏ l, (κ i l).elim 1 (V i x l)
  have hwt (κ : A) (i : Fin b) : Measurable (wt κ i) := by
    apply (hF i).mul
    apply Finset.measurable_prod
    intro l _
    cases hk : κ i l with
    | none => simpa only [hk, Option.elim_none] using measurable_const
    | some a =>
      by_cases ha : α a = β i l
      · simpa only [V, hk, Option.elim_some, ite_eq_left ha, Function.comp_def] using
          (hψ a).comp (measurable_pi_apply (.inl l : Fin (f' i) ⊕ Fin (q' i)))
      · simpa only [V, hk, Option.elim_some, ite_eq_right ha] using measurable_const
  have hbwt (κ : A) (i : Fin b) (x : X i) : ‖wt κ i x‖ ≤ 1 := by
    simp only [wt, norm_mul, norm_prod]
    apply mul_le_one₀ (hbF i x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro l _
    cases hk : κ i l with
    | none => simp [hk]
    | some a =>
      by_cases ha : α a = β i l <;> simp [V, hk, ha, hbψ]
  have hI (κ : A) := referenceUV_torusShellPlacement_integrable L hL M h k n v hv
    r' q' f' χ β j κ E basis read (wt κ) (hwt κ) (hbwt κ)
  have hB' (i : Fin b) (l : J) :
      (μ i).Integrable (fun x => basis.coord l (F i x • ExteriorAlgebra.ιMulti ℂ (f' i)
        (fun a => (Q i x a, ∑ l, V i x a l • E l)))) := by
    simp_rw [← hP]
    exact hB i l
  have H := referenceUV_shellCumulant_of_blockPairings_eq_placementSum μ C read basis
    f' Q E V F hB' (fun κ => (hI κ).1)
  simp_rw [← hP] at H
  refine H.trans ?_
  have huniq := referenceUV_shellPlacementSum_eq_sum_uniqueLabels μ C u basis
    f' Q V F (fun κ => (hI κ).1)
  refine huniq.trans ?_
  refine Eq.trans ?_ (Finset.sum_subset
    (Finset.filter_subset (fun κ : A => referenceUV_hasUniquePlacementLabels κ) Finset.univ) ?_)
  · refine Finset.sum_congr ?_ fun κ hκ => ?_
    · ext κ
      simp only [Finset.mem_filter, referenceUV_hasUniquePlacementLabels]
    · have hk : referenceUV_hasUniquePlacementLabels κ := (Finset.mem_filter.mp hκ).2
      simp only [dif_pos hk]
      exact referenceUV_shellPlacement_pair_retained_of_integrable μ C u basis Q κ hk t α β
        ψ φ hψ hφ hbψ bφ (hI κ).1 (hI κ).2
  · intro κ hU hNot
    have hk : ¬ referenceUV_hasUniquePlacementLabels κ := fun h =>
      hNot (Finset.mem_filter.mpr ⟨hU, h⟩)
    rw [dif_neg hk]

end TiltedIsing.Impl.RG

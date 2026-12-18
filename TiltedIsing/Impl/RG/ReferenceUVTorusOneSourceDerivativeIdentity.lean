-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceDerivativePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # The restored one-source quadratic trace–product identity -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The actual one-source quadratic coupling derivative is the sum of the
opposite-source trace and the exterior-projected product. Fourier
uniqueness is applied to the same lifted measures at every probe. -/
theorem referenceUV_torusRestoredOneSource_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (b : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    let χ : Fin 3 → Bool := fun i => Fin.addCases b (fun i : Fin 2 => decide (i = 0)) i
    (↑(r+1) : ℂ) • referenceUV_torusRestoredCoefficient (r := r+1) L hL v b α M h n j =
      referenceUV_restoredLabeledSourceTrace L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n (referenceUV_keepSourcePair j)) +
      (2 : ℂ) • (referenceUV_torusRestoredSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
        r L hL M h n v b α j +
        referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
          r L hL M h n v b α j) := by
  classical
  intro χ
  let c : ℂ := ↑(r+1)
  let W (K : ℕ) (β : Fin 2 → Bool × Bool) :=
    referenceUV_torusRestoredCoefficient (r := r+1) L hL v b β K h n j
  let U (K : ℕ) (β : Fin 2 → Bool × Bool) :=
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ β K h n (referenceUV_keepSourcePair j)
  let τ (K : ℕ) (β : Fin 2 → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U K β)
  let P₀ (K : ℕ) (β : Fin 2 → Bool × Bool) :=
    referenceUV_torusRestoredSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL K h n v b β j
  let P₁ (K : ℕ) (β : Fin 2 → Bool × Bool) :=
    referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL K h n v b β j
  let π (K : ℕ) (β : Fin 2 → Bool × Bool) := P₀ K β + P₁ K β
  let a₂ : ℂ := 2
  have hW K β : IsFiniteMeasure (W K β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv b β K h n j
  have hU K β : IsFiniteMeasure (U K β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ β K h n _
  have ht K β := by
    have := hU K β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U K β)
      (referenceUV_torusRestoredCoefficient_ae_central (r := r) L hL v χ β K h n _)
  have hP₀ K β := referenceUV_torusRestoredSourceSplitProduct_finite_central
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL K h n v hv b β j
  have hP₁ K β := referenceUV_torusRestoredSourceSplitProduct_finite_central
    (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL K h n v hv b β j
  have hπ (K : ℕ) (β : Fin 2 → Bool × Bool) :
      IsFiniteMeasure (π K β).variation ∧ ∀ᵐ x ∂(π K β).variation, ∀ i,
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    have := (hP₀ K β).1
    have := (hP₁ K β).1
    exact ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_add_le,
      ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(hP₀ K β).2, (hP₁ K β).2⟩)⟩
  have htperm K β (p : Equiv.Perm (Fin 2)) :
      (τ K β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 1))) =
        (p.sign : ℂ) • τ K (β ∘ p) := by
    have := hU K β
    have := hU K (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U K β) (U K (β ∘ p)) p
      (referenceUV_torusRestoredCoefficient_map_fermionPerm L hL K h n v hv χ β _ p)
  have hπperm K β (p : Equiv.Perm (Fin 2)) :
      (π K β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 1))) = (p.sign : ℂ) • π K (β ∘ p) :=
    by
      unfold π P₀ P₁
      rw [VectorMeasure.map_add, referenceUV_torusRestoredSourceSplitProduct_map_fermionPerm,
        referenceUV_torusRestoredSourceSplitProduct_map_fermionPerm, smul_add]
  have : IsFiniteMeasure (W M α).variation := hW M α
  have : IsFiniteMeasure (c • W M α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ M α).variation := (ht M α).1
  have : IsFiniteMeasure (π M α).variation := (hπ M α).1
  have : IsFiniteMeasure (a₂ • π M α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ M α + a₂ • π M α).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hc : ∀ᵐ x ∂(c • W M α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (referenceUV_torusRestoredCoefficient_ae_central (r := r+1)
      L hL v b α M h n j) _
  have ha : ∀ᵐ x ∂(τ M α + a₂ • π M α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i :=
    ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(ht M α).2, by
      rw [VectorMeasure.variation_smul]
      exact Measure.ae_smul_measure (hπ M α).2 _⟩)
  change c • W M α = τ M α + a₂ • π M α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL M α hc ha
  intro K hMK p k
  have hK : h + (n : ℤ) ≤ K := hM.trans (by exact_mod_cast hMK)
  have hw : W M α = W K α :=
    referenceUV_torusRestoredCoefficient_eq_of_ambient L hL v b α M K h n hM hK j
  have ht' : τ M α = τ K α := congrArg (referenceUV_restoredLabeledSourceTrace L v)
    (referenceUV_torusRestoredCoefficient_eq_of_ambient L hL v χ α M K h n hM hK _)
  have hp' : π M α = π K α := by
    unfold π P₀ P₁
    rw [referenceUV_torusRestoredSourceSplitProduct_eq_of_ambient r L hL M K h n hM hK,
      referenceUV_torusRestoredSourceSplitProduct_eq_of_ambient r L hL M K h n hM hK]
  let φ := fun i : Fin 1 => referenceUV_sourceFourierTest L (k i)
  have hφ (i : Fin 1) : Continuous (φ i) := referenceUV_sourceFourierTest_continuous L _
  have hb (i : Fin 1) (y : ℝ × ℝ) : ‖φ i y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let G (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W M α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ M α + a₂ • π M α]
  rw [hw, ht', hp']
  let u : Finset (Fin (2*1)) := Finset.univ
  have hu : u.card = 2 := by simp [u]
  let e := fun i => (Pi.basisFun ℂ (Fin (2*1))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL K α p e
  let T := fun (β : Fin 2 → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)) φ
  have hbare := referenceUV_torusRestoredOneSource_couplingDerivative_pair r L hL K h n hK v hv hev b φ hφ hb P j
  have h1 := referenceUV_torusRestoredCoefficient_pair_fourier (r := r+1)
    L hL K h n v hv b φ (fun i => (hφ i).measurable) hb u j α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u (τ K) (fun β => (ht K β).1) (htperm K) α p
  have h3 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u (π K) (fun β => (hπ K β).1) (hπperm K) α p
  let B := ContinuousLinearMap.mul ℝ ℂ
  have htest (β : Fin 2 → Bool × Bool) : Measurable (T β) ∧ ∃ C : ℝ, ∀ x, ‖T β x‖ ≤ C := by
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)
    have hQ (a : Bool × Bool) : Continuous (Q a) :=
      P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL K a.1 a.2)
    have hQB (a : Bool × Bool) : ∃ C : ℝ, ∀ x, ‖Q a x‖ ≤ C := by
      obtain ⟨C, hC⟩ := referenceUV_positionFieldVector_norm_le L hL K a.1 a.2
      let Pc := P.toContinuousLinearMap
      exact ⟨‖Pc‖*C, fun x => (Pc.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg Pc))⟩
    exact referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ (fun i => (hφ i).measurable) hb
  have hsplit (β : Fin 2 → Bool × Bool) :
      (∫ᵛ x, T β x ∂[B; π K β]) =
      (∫ᵛ x, T β x ∂[B; P₀ K β]) + (∫ᵛ x, T β x ∂[B; P₁ K β]) := by
    have := (hP₀ K β).1
    have := (hP₁ K β).1
    obtain ⟨hm, C, hC⟩ := htest β
    exact VectorMeasure.integral_add_vectorMeasure
      (Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
      (Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have H : c * (∑ β, ∫ᵛ x, T β x ∂[B; W K β]) =
      (∑ β, ∫ᵛ x, T β x ∂[B; τ K β]) + a₂ * (∑ β, ∫ᵛ x, T β x ∂[B; π K β]) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact hbare
  let a : ℂ := ↑u.card.factorial
  change (∑ β, ∫ᵛ x, T β x ∂[B; W K β]) = a * ∫ᵛ x, G x ∂[B; W K α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[B; τ K β]) = a * ∫ᵛ x, G x ∂[B; τ K α] at h2
  change (∑ β, ∫ᵛ x, T β x ∂[B; π K β]) = a * ∫ᵛ x, G x ∂[B; π K α] at h3
  rw [h1, h2, h3, mul_left_comm c, mul_left_comm a₂, ← mul_add] at H
  have hfac : a ≠ 0 := by
    change (u.card.factorial : ℂ) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero u.card
  have H' := mul_left_cancel₀ hfac H
  have hG : Measurable G := by
    unfold G
    apply Measurable.mul (Finset.measurable_prod _ fun i _ => (hφ i).measurable.comp (measurable_pi_apply _))
    apply Finset.measurable_prod
    intro i _
    have hf : Continuous (referenceDensityTorusRawFourierPhase L (p i).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    split_ifs
    · exact Complex.continuous_exp.measurable.comp (hf.measurable.comp (measurable_pi_apply _))
    · exact Complex.continuous_exp.measurable.comp (hf.measurable.comp (measurable_pi_apply _).neg)
  have hbound (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) : ‖G x‖ ≤ 1 := by
    unfold G
    simp [norm_prod, φ, referenceUV_sourceFourierTest_norm, Complex.norm_exp, referenceDensityTorusRawFourierPhase,
      Complex.mul_re]
  have hIG (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] : μ.Integrable G :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  have : IsFiniteMeasure (τ K α).variation := (ht K α).1
  have : IsFiniteMeasure (π K α).variation := (hπ K α).1
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  have : IsFiniteMeasure (a₂ • π K α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have h₂real : a₂ = ((2 : ℝ) : ℂ) := by norm_num [a₂]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal,
    VectorMeasure.integral_add_vectorMeasure (hIG _) (hIG _), h₂real,
    referenceUV_pair_real_smul_vectorMeasure, ← h₂real]
  exact H'

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDerivativePairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Restored signed coupling identities with surviving sources -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual one-source quadratic coupling derivative is the sum of the
opposite-source trace and the exterior-projected product. Fourier
uniqueness is applied to the same lifted measures at every probe. -/
theorem nativeUVC3TopFullOneSource_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (b : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    let χ : Fin 3 → Bool := fun i => Fin.addCases b (fun i : Fin 2 => decide (i = 0)) i
    (↑(r+1) : ℂ) • nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b α j =
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)) +
      (2 : ℂ) • (nativeUVC3TopFullSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
        r L hL top h M v b α j +
        nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
          r L hL top h M v b α j) := by
  classical
  intro χ
  let c : ℂ := ↑(r+1)
  let W (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b β j
  let U (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j)
  let τ (β : Fin 2 → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U β)
  let P₀ (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopFullSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL top h M v b β j
  let P₁ (β : Fin 2 → Bool × Bool) :=
    nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL top h M v b β j
  let π (β : Fin 2 → Bool × Bool) := P₀ β + P₁ β
  let a₂ : ℂ := 2
  have hW β : IsFiniteMeasure (W β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M b β j
  have hU β : IsFiniteMeasure (U β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ β _
  have ht β := by
    have := hU β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U β)
      (nativeUVC3TopFullCoefficient_ae_central (r := r) L hL v hv χ β top h M _)
  have hP₀ β := nativeUVC3TopFullSourceSplitProduct_finite_central
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL top h M v hv b β j
  have hP₁ β := nativeUVC3TopFullSourceSplitProduct_finite_central
    (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL top h M v hv b β j
  have hπ (β : Fin 2 → Bool × Bool) :
      IsFiniteMeasure (π β).variation ∧ ∀ᵐ x ∂(π β).variation, ∀ i,
        referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    have := (hP₀ β).1
    have := (hP₁ β).1
    exact ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_add_le,
      ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(hP₀ β).2, (hP₁ β).2⟩)⟩
  have htperm β (p : Equiv.Perm (Fin 2)) :
      (τ β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 1))) =
        (p.sign : ℂ) • τ (β ∘ p) := by
    have := hU β
    have := hU (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U β) (U (β ∘ p)) p
      (topFullCoefficient_map_fermionPerm L hL v top h M χ β _ p)
  have hπperm β (p : Equiv.Perm (Fin 2)) :
      (π β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 1))) = (p.sign : ℂ) • π (β ∘ p) :=
    by
      unfold π P₀ P₁
      rw [VectorMeasure.map_add, nativeUVC3TopFullSourceSplitProduct_map_fermionPerm,
        nativeUVC3TopFullSourceSplitProduct_map_fermionPerm, smul_add]
  have : IsFiniteMeasure (W α).variation := hW α
  have : IsFiniteMeasure (c • W α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have : IsFiniteMeasure (a₂ • π α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ α + a₂ • π α).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hc : ∀ᵐ x ∂(c • W α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (nativeUVC3TopFullCoefficient_ae_central (r := r+1)
      L hL v hv b α top h M j) _
  have ha : ∀ᵐ x ∂(τ α + a₂ • π α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i :=
    ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(ht α).2, by
      rw [VectorMeasure.variation_smul]
      exact Measure.ae_smul_measure (hπ α).2 _⟩)
  change c • W α = τ α + a₂ • π α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α hc ha
  intro K hMK p k
  let φ := fun i : Fin 1 => referenceUV_sourceFourierTest L (k i)
  have hφ (i : Fin 1) : Continuous (φ i) := referenceUV_sourceFourierTest_continuous L _
  have hb (i : Fin 1) (y : ℝ × ℝ) : ‖φ i y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let G (x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ α + a₂ • π α]
  let u : Finset (Fin (2*1)) := Finset.univ
  have hu : u.card = 2 := by simp [u]
  let e := fun i => (Pi.basisFun ℂ (Fin (2*1))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL K α p e
  let T := fun (β : Fin 2 → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)) φ
  have hbare := nativeUVC3TopFullOneSource_couplingDerivative_pair r L hL top h M K hh hMK v hv hev b φ hφ hb P j
  have h1 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u W hW
    (fun β σ => topFullCoefficient_map_fermionPerm L hL v top h M b β j σ) α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u τ (fun β => (ht β).1) htperm α p
  have h3 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u π (fun β => (hπ β).1) hπperm α p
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
      (∫ᵛ x, T β x ∂[B; π β]) =
      (∫ᵛ x, T β x ∂[B; P₀ β]) + (∫ᵛ x, T β x ∂[B; P₁ β]) := by
    have := (hP₀ β).1
    have := (hP₁ β).1
    obtain ⟨hm, C, hC⟩ := htest β
    exact VectorMeasure.integral_add_vectorMeasure
      (Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
      (Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC))
  have H : c * (∑ β, ∫ᵛ x, T β x ∂[B; W β]) =
      (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) + a₂ * (∑ β, ∫ᵛ x, T β x ∂[B; π β]) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
    exact hbare
  let a : ℂ := ↑u.card.factorial
  change (∑ β, ∫ᵛ x, T β x ∂[B; W β]) = a * ∫ᵛ x, G x ∂[B; W α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) = a * ∫ᵛ x, G x ∂[B; τ α] at h2
  change (∑ β, ∫ᵛ x, T β x ∂[B; π β]) = a * ∫ᵛ x, G x ∂[B; π α] at h3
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
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  have : IsFiniteMeasure (a₂ • π α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have h₂real : a₂ = ((2 : ℝ) : ℂ) := by norm_num [a₂]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal,
    VectorMeasure.integral_add_vectorMeasure (hIG _) (hIG _), h₂real,
    referenceUV_pair_real_smul_vectorMeasure, ← h₂real]
  exact H'

/-- The actual two-source scalar coupling derivative is the sum of the
opposite-source trace and the exterior-projected product. Fourier
uniqueness is applied to the same lifted measures at every probe. -/
theorem nativeUVC3TopFullTwoSource_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (b : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let χ : Fin 4 → Bool := fun i => Fin.addCases b (fun i : Fin 2 => decide (i = 0)) i
    (↑(r+1) : ℂ) • nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b α j =
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)) +
      (4 : ℂ) • nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
        r L hL top h M v b α j := by
  classical
  intro χ
  let c : ℂ := ↑(r+1)
  let W (β : Fin 0 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b β j
  let U (β : Fin 0 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j)
  let τ (β : Fin 0 → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U β)
  let π (β : Fin 0 → Bool × Bool) :=
    nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL top h M v b β j
  let a₄ : ℂ := 4
  have hW β : IsFiniteMeasure (W β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M b β j
  have hU β : IsFiniteMeasure (U β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ β _
  have ht β := by
    have := hU β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U β)
      (nativeUVC3TopFullCoefficient_ae_central (r := r) L hL v hv χ β top h M _)
  have hπ β := nativeUVC3TopFullSourceSplitProduct_finite_central
    (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL top h M v hv b β j
  have htperm β (p : Equiv.Perm (Fin 0)) :
      (τ β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 2))) =
        (p.sign : ℂ) • τ (β ∘ p) := by
    have := hU β
    have := hU (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U β) (U (β ∘ p)) p
      (topFullCoefficient_map_fermionPerm L hL v top h M χ β _ p)
  have hπperm β (p : Equiv.Perm (Fin 0)) :
      (π β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 2))) = (p.sign : ℂ) • π (β ∘ p) :=
    nativeUVC3TopFullSourceSplitProduct_map_fermionPerm
      (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL top h M v b β j p
  have : IsFiniteMeasure (W α).variation := hW α
  have : IsFiniteMeasure (c • W α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have : IsFiniteMeasure (a₄ • π α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ α + a₄ • π α).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hc : ∀ᵐ x ∂(c • W α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (nativeUVC3TopFullCoefficient_ae_central (r := r+1)
      L hL v hv b α top h M j) _
  have ha : ∀ᵐ x ∂(τ α + a₄ • π α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i :=
    ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(ht α).2, by
      rw [VectorMeasure.variation_smul]
      exact Measure.ae_smul_measure (hπ α).2 _⟩)
  change c • W α = τ α + a₄ • π α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α hc ha
  intro K hMK p k
  let φ := fun i : Fin 2 => referenceUV_sourceFourierTest L (k i)
  have hφ (i : Fin 2) : Continuous (φ i) := referenceUV_sourceFourierTest_continuous L _
  have hb (i : Fin 2) (y : ℝ × ℝ) : ‖φ i y‖ ≤ 1 := (referenceUV_sourceFourierTest_norm L _ y).le
  let G (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ α + a₄ • π α]
  let u : Finset (Fin (2*0)) := ∅
  have hu : u.card = 0 := by simp [u]
  let e := fun i => (Pi.basisFun ℂ (Fin (2*0))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL K α p e
  let T := fun (β : Fin 0 → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)) φ
  have hbare := nativeUVC3TopFullTwoSource_couplingDerivative_pair r L hL top h M K hh hMK v hv hev b φ hφ hb P j
  have h1 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u W hW
    (fun β σ => topFullCoefficient_map_fermionPerm L hL v top h M b β j σ) α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u τ (fun β => (ht β).1) htperm α p
  have h3 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => (hφ i).measurable) hb u π (fun β => (hπ β).1) hπperm α p
  let B := ContinuousLinearMap.mul ℝ ℂ
  have H : c * (∑ β, ∫ᵛ x, T β x ∂[B; W β]) =
      (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) + a₄ * (∑ β, ∫ᵛ x, T β x ∂[B; π β]) :=
    hbare
  let a : ℂ := ↑u.card.factorial
  change (∑ β, ∫ᵛ x, T β x ∂[B; W β]) = a * ∫ᵛ x, G x ∂[B; W α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) = a * ∫ᵛ x, G x ∂[B; τ α] at h2
  change (∑ β, ∫ᵛ x, T β x ∂[B; π β]) = a * ∫ᵛ x, G x ∂[B; π α] at h3
  rw [h1, h2, h3, mul_left_comm c, mul_left_comm a₄, ← mul_add] at H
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
  have hbound (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ‖G x‖ ≤ 1 := by
    unfold G
    simp [norm_prod, φ, referenceUV_sourceFourierTest_norm, Complex.norm_exp, referenceDensityTorusRawFourierPhase,
      Complex.mul_re]
  have hIG (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] : μ.Integrable G :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  have : IsFiniteMeasure (a₄ • π α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have h₄real : a₄ = ((4 : ℝ) : ℂ) := by norm_num [a₄]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal,
    VectorMeasure.integral_add_vectorMeasure (hIG _) (hIG _), h₄real,
    referenceUV_pair_real_smul_vectorMeasure, ← h₄real]
  exact H'

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuadraticTracePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import Mathlib.Tactic

/-! # The quadratic trace identity on the chart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The source-free quadratic derivative and the opposite-source
trace are equal as restored measures. All Fourier tests use the
same measure, by ambient carrier independence. -/
theorem referenceUV_torusRestoredQuadratic_couplingDerivative
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin u.card ⊕ Fin 0) (α : Fin u.card → Bool × Bool) :
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) • referenceUV_torusRestoredCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j =
    referenceUV_restoredLabeledSourceTrace L v
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n (referenceUV_keepSourcePair j)) := by
  classical
  intro χ
  let b : Fin 0 → Bool := Fin.elim0
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let c : ℂ := ↑(r+1)
  let W (K : ℕ) (β : Fin u.card → Bool × Bool) :=
    referenceUV_torusRestoredCoefficient (r := r+1) L hL v b β K h n j
  let U (K : ℕ) (β : Fin u.card → Bool × Bool) :=
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ β K h n (referenceUV_keepSourcePair j)
  let τ (K : ℕ) (β : Fin u.card → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U K β)
  have hW K β : IsFiniteMeasure (W K β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv b β K h n j
  have hU K β : IsFiniteMeasure (U K β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ β K h n _
  have ht K β := by
    have := hU K β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U K β)
      (referenceUV_torusRestoredCoefficient_ae_central (r := r) L hL v χ β K h n _)
  have hperm K β (p : Equiv.Perm (Fin u.card)) :
      (τ K β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 0))) =
        (p.sign : ℂ) • τ K (β ∘ p) := by
    have := hU K β
    have := hU K (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U K β) (U K (β ∘ p)) p
      (referenceUV_torusRestoredCoefficient_map_fermionPerm L hL K h n v hv χ β _ p)
  have : IsFiniteMeasure (W M α).variation := hW M α
  have : IsFiniteMeasure (c • W M α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ M α).variation := (ht M α).1
  have hc : ∀ᵐ x ∂(c • W M α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (referenceUV_torusRestoredCoefficient_ae_central (r := r+1)
      L hL v b α M h n j) _
  change c • W M α = τ M α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL M α hc (ht M α).2
  intro K hMK p k
  have hK : h + (n : ℤ) ≤ K := hM.trans (by exact_mod_cast hMK)
  have hw : W M α = W K α :=
    referenceUV_torusRestoredCoefficient_eq_of_ambient L hL v b α M K h n hM hK j
  have ht' : τ M α = τ K α := congrArg (referenceUV_restoredLabeledSourceTrace L v)
    (referenceUV_torusRestoredCoefficient_eq_of_ambient L hL v χ α M K h n hM hK _)
  let G (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W M α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ M α]
  rw [hw, ht']
  let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL K α p e
  have hbare := referenceUV_torusRestoredQuadratic_couplingDerivative_pair r L hL K h n hK v hv hev P u hu j
  have h1 := referenceUV_torusRestoredCoefficient_pair_fourier (r := r+1)
    L hL K h n v hv b φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u (τ K) (fun β => (ht K β).1) (hperm K) α p
  let T := fun (β : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)) φ
  change c * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; W K β]) =
    ∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; τ K β] at hbare
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; W K β]) =
    (u.card.factorial : ℂ) * ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; W K α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; τ K β]) =
    (u.card.factorial : ℂ) * ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ K α] at h2
  rw [h1, h2, mul_left_comm c] at hbare
  have hfac : (u.card.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hpair := mul_left_cancel₀ hfac hbare
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal]
  exact hpair

/-- At each bare-coupling order the derivative of the actual pinned
quadratic coefficient is the centered opposite-source trace. -/
theorem referenceUV_torusQuadratic_couplingDerivative
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin u.card ⊕ Fin 0) (α : Fin u.card → Bool × Bool) :
    (↑(r+1) : ℂ) • referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j =
      referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h n j := by
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => Fin.addCases (motive := fun _ => Bool)
    χ₀ (fun j : Fin 2 => decide (j = 0)) i
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ α M h n (referenceUV_keepSourcePair j)
  let B := referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ₀ α M h n j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ α M h n _
  have hr := referenceUV_torusRestoredQuadratic_couplingDerivative r L hL M h n hM v hv hev u hu j α
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W at hr
  have he := congrArg wrap hr
  have ht := referenceUV_torusCoefficientTrace_eq_pinnedRestoredTrace
    (r := r) L hL v hv χ₀ α M h n j j
  have hcount : (Finset.univ.filter fun i : Fin 2 => χ i = true).card = 1 := by decide
  change referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h n j =
    ((L : ℂ)^2)⁻¹ • wrap (referenceUV_torusSourcePairTrace L v χ₀ j
      (((2 : ℕ).choose (Finset.univ.filter fun i : Fin 2 => χ i = true).card : ℂ) • W)) at ht
  rw [hcount] at ht
  norm_num at ht
  have hp := referenceUV_restoredLabeledSourceTrace_pinned_zeroSource L v hv j W
  change wrap (referenceUV_restoredLabeledSourceTrace L v W) =
    wrap (referenceUV_torusSourcePairTrace L v χ₀ j ((2 : ℂ) • W)) at hp
  change referenceUV_wrappedCoefficientReanchor L j ((↑(r+1) : ℂ) • B) = _ at he
  rw [referenceUV_wrappedCoefficientReanchor_smul, hp] at he
  have hb : wrap B = (L : ℂ)^2 • referenceUV_torusCoefficient (r := r+1) L hL v χ₀ α M h n j :=
    referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv χ₀ α M h n j j
  have hne : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  rw [ht, ← he, hb, smul_comm (↑(r+1) : ℂ), ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hne, one_smul]

end TiltedIsing.Impl.RG

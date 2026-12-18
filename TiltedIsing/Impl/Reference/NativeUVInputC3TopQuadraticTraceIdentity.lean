-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTracePairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusShellIdentity

/-! # Equality of the signed quadratic coupling and source traces -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At each coupling order the opposite-source trace equals the
derivative of the restored quadratic measure of the transported band.
The probe carrier may grow while both measures remain fixed. -/
theorem nativeUVC3TopFullQuadratic_couplingDerivative
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (u : Finset (Fin (2*d))) (hu : u.card = 2)
    (j : Fin u.card ⊕ Fin 0) (α : Fin u.card → Bool × Bool) :
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) •
        nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) α j =
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)) := by
  classical
  intro χ
  let b : Fin 0 → Bool := Fin.elim0
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let c : ℂ := ↑(r+1)
  let W (β : Fin u.card → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b β j
  let U (β : Fin u.card → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j)
  let τ (β : Fin u.card → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U β)
  have hW β : IsFiniteMeasure (W β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M b β j
  have hU β : IsFiniteMeasure (U β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ β (referenceUV_keepSourcePair j)
  have ht β := by
    have := hU β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U β)
      (nativeUVC3TopFullCoefficient_ae_central (r := r) L hL v hv χ β top h M _)
  have hperm β (p : Equiv.Perm (Fin u.card)) :
      (τ β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 0))) =
        (p.sign : ℂ) • τ (β ∘ p) := by
    have := hU β
    have := hU (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U β) (U (β ∘ p)) p
      (topFullCoefficient_map_fermionPerm L hL v top h M χ β _ p)
  have : IsFiniteMeasure (W α).variation := hW α
  have : IsFiniteMeasure (c • W α).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have hc : ∀ᵐ x ∂(c • W α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (nativeUVC3TopFullCoefficient_ae_central (r := r+1)
      L hL v hv b α top h M j) _
  change c • W α = τ α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α hc (ht α).2
  intro ambient hambient p k
  let G (x : (Fin u.card ⊕ Fin 0) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ α]
  let e := fun i => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL ambient α p e
  have hbare := nativeUVC3TopFullQuadratic_couplingDerivative_pair_on
    r L hL top h M ambient hh hambient v hv hev P u hu j
  have h1 := referenceUV_alternatingFamily_pair_fourier L hL ambient φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u W hW
    (fun β σ => topFullCoefficient_map_fermionPerm L hL v top h M b β j σ) α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL ambient φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u τ (fun β => (ht β).1) hperm α p
  let T := fun (β : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)) φ
  change c * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) =
    ∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; τ β] at hbare
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) =
    (u.card.factorial : ℂ) * ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; W α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ; τ β]) =
    (u.card.factorial : ℂ) * ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ α] at h2
  rw [h1, h2, mul_left_comm c] at hbare
  have hfac : (u.card.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hpair := mul_left_cancel₀ hfac hbare
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal]
  exact hpair

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTrace
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Pairing the transported quadratic coupling derivative -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem partialTopZeroSourceDerivative_readout_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ) (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let V := referenceDensityTorusInteraction L hL ambient 1 (referenceUV_potentialFourier L v)
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) β j]) =
      (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) := by
  classical
  intro Q T C V
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let κ : Fin 0 → Bool := Fin.elim0
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htests (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  letI labelsNonempty : Nonempty (Fin ((r+1)+0)) := ⟨⟨0,by omega⟩⟩
  have h1 := nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on (r := r+1)
    L hL top h M ambient hh hambient v hv κ φ (fun i => Fin.elim0 i) u j P
    (fun β => (htests β).1) (fun β => (htests β).2)
  let X (i : Fin ((r+1)+0)) := ∫ x, referenceUV_bareSpatialVertex L hL ambient v κ φ i x
    ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites (r+1) 0 i => m)
  have hX (i : Fin ((r+1)+0)) : X i = V := by
    obtain ⟨k,rfl⟩ := (finSumFinEquiv (m := r+1) (n := 0)).surjective i
    cases k with
    | inl k => exact referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev κ φ k
    | inr k => exact Fin.elim0 k
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
    nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M κ β j]) =
      (((r+1).factorial : ℂ)*((0).factorial : ℂ))⁻¹ *
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
          (fun i => referenceUV_externalSubstitution P (X i))) at h1
  simp_rw [hX] at h1
  rw [h1, ← mul_assoc]
  congr 1
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ, Nat.cast_mul]
  have h₀ : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r+1 ≠ 0 by omega)
  have h₁ : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [h₀,h₁]

private theorem partialTopZeroSourceTrace_readout_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin 2) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let V := referenceDensityTorusInteraction L hL ambient 1 (referenceUV_potentialFourier L v)
    let S := ReferenceUVSquareTorus L
    let ρ := referenceUV_densityOnTorus L hL ambient
    let A := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)]) =
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (ρ false z.2))
          (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
            (referenceUV_externalSubstitution P (ρ true z.1))
            (fun _ : Fin r => referenceUV_externalSubstitution P V)))) := by
  classical
  intro Q T χ C V S D A
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let κ : Fin 0 → Bool := Fin.elim0
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  have h2 := nativeUVC3TopRestoredLabeledSourceTrace_pair_on (r := r) L hL top h M ambient hh hambient
    v hv hev κ φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u j P
  let mark (i : Fin 2) : Fin (r+2) := (finSumFinEquiv (m := r) (n := 2)) (.inr (Fin.natAdd 0 i))
  let φ₀ : Fin (0+2) → ℝ × ℝ → ℂ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => 1)
  let W (i : Fin (r+2)) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ φ₀ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r 2 i => m))
  let Z (z : S × S) := Function.update (Function.update W (mark 0)
    (referenceUV_externalSubstitution P (D true z.1))) (mark 1)
    (referenceUV_externalSubstitution P (D false z.2))
  change (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_restoredLabeledSourceTrace L v
      (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β j)]) =
    ((r.factorial : ℂ)*((0).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (∫ z : S × S, v (z.1-z.2) • gaussianCovarianceJointCumulant C (Z z)) at h2
  have hp : mark 0 = Fin.castSucc (Fin.last r) := by apply Fin.ext; rfl
  have hm : mark 1 = Fin.last (r+1) := by apply Fin.ext; rfl
  have hZ (z : S × S) :
      Z z = fun i => referenceUV_externalSubstitution P
        (Fin.lastCases (D false z.2) (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i) := by
    funext i
    unfold Z
    rw [hp, hm]
    refine Fin.lastCases (motive := fun i =>
      Function.update (Function.update W (Fin.castSucc (Fin.last r))
        (referenceUV_externalSubstitution P (D true z.1))) (Fin.last (r+1))
        (referenceUV_externalSubstitution P (D false z.2)) i =
        referenceUV_externalSubstitution P (Fin.lastCases (D false z.2)
          (Fin.lastCases (D true z.1) (fun _ : Fin r => V)) i)) ?_ ?_ i
    · simp only [Function.update_self, Fin.lastCases_last]
    · intro i
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)), Fin.lastCases_castSucc]
      refine Fin.lastCases (motive := fun i =>
        Function.update W (Fin.castSucc (Fin.last r)) (referenceUV_externalSubstitution P (D true z.1))
          (Fin.castSucc i) =
        referenceUV_externalSubstitution P (Fin.lastCases (D true z.1) (fun _ : Fin r => V) i)) ?_ ?_ i
      · simp only [Function.update_self, Fin.lastCases_last]
      · intro k
        have hne : Fin.castSucc (Fin.castSucc k) ≠ Fin.castSucc (Fin.last r) :=
          fun h => (Fin.ne_of_lt (Fin.castSucc_lt_last k)) (Fin.castSucc_injective _ h)
        rw [Function.update_of_ne hne, Fin.lastCases_castSucc]
        change W ((finSumFinEquiv (m := r) (n := 2)) (.inl k)) =
          referenceUV_externalSubstitution P V
        unfold W
        rw [referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ φ₀ k]
  have hArg (z : S × S) :
      Z z = Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
        (referenceUV_externalSubstitution P (D false z.2))
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d)
          (referenceUV_externalSubstitution P (D true z.1))
          (fun _ : Fin r => referenceUV_externalSubstitution P V)) := by
    rw [hZ z, externalSubstitution_finLastCases, externalSubstitution_finLastCases]
  simp only [hArg, Nat.factorial_zero, Nat.cast_one, mul_one] at h2
  exact h2

/-- The actual restored quadratic coefficient, tested on arbitrary
exterior probes, has coupling derivative given by its opposite-source
trace. The derivative cancels the additional coupling factorial
(the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopFullQuadratic_couplingDerivative_pair_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ) (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) β j]) =
    ∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j))] := by
  intro Q T χ
  have h₀ := partialTopZeroSourceDerivative_readout_on r L hL top h M ambient hh hambient v hv hev P u j
  have h₁ := partialTopZeroSourceTrace_readout_on r L hL top h M ambient hh hambient v hv hev P u (referenceUV_keepSourcePair j)
  have h₂ := nativeUVC3TopQuadraticCumulant_eq_markedTrace_on r L hL top h M ambient hh hambient v hv hev P u hu
  dsimp only at h₀ h₁ h₂
  rw [h₀, h₁, h₂]

/-- Specialization of `nativeUVC3TopFullQuadratic_couplingDerivative_pair_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullQuadratic_couplingDerivative_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let T := fun β => referenceUV_exteriorCoefficientTest u β Q (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) β j]) =
    ∑ β, ∫ᵛ x, T β x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j))] :=
  nativeUVC3TopFullQuadratic_couplingDerivative_pair_on
    r L hL top h M (M+1) hh le_rfl v hv hev P u hu j

end TiltedIsing.Impl.Reference

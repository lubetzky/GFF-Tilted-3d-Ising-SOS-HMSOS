-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceTraceProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTraceReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Spatial readout with arbitrary unmarked source tests -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The restored coupling derivative reads the coefficient with one
additional bare coupling label. Both surviving factorials are exact. -/
theorem referenceUV_torusRestored_couplingDerivative_readout
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ β M h n j]) =
    ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) => referenceUV_externalSubstitution P
        (referenceUV_torusIntegratedBareWord L hL M v χ φ i))) := by
  classical
  intro Q C
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htest (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
  haveI : Nonempty (Fin ((r+1)+q)) := ⟨⟨0, by omega⟩⟩
  have H := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant
    (r := r+1) L hL M h n v hv χ φ hφ u j P (fun β => (htest β).1) (fun β => (htest β).2)
  dsimp only at H
  simp_rw [referenceUV_bareSpatialVertex_integral_eq_integratedBareWord L hL M v hv hev χ φ
    (fun i => (hφ i).measurable)] at H
  rw [H, ← mul_assoc]
  congr 1
  simp only [Nat.factorial_succ, Nat.cast_mul]
  have h₀ : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r+1 ≠ 0 by omega)
  have h₁ : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h₂ : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  field_simp [h₀,h₁,h₂]

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the actual labeled trace equals the two-marked
cumulant integrated against the interaction potential. -/
theorem referenceUV_torusRestoredLabeledSourceTrace_readout
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoredLabeledSourceTrace L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n (referenceUV_keepSourcePair j))]) =
    ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L, v (z.1-z.2) •
        referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z) := by
  classical
  intro Q χ'
  have H := referenceUV_torusRestoredLabeledSourceTrace_pair (r := r) L hL M h n v hv hev χ φ hφ hb
    u (referenceUV_keepSourcePair j) P
  let T := ReferenceUVSquareTorus L
  let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let ρ := referenceUV_densityOnTorus L hL M
  let φ' : Fin (q+2) → ℝ × ℝ → ℂ := fun i => Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => 1) i
  let W (i : Fin (r+(q+2))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))))
  let a (i : Fin 2) := (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
  let Z (z : T × T) := Function.update (Function.update W (a 0)
    (referenceUV_externalSubstitution P (ρ true z.1))) (a 1)
    (referenceUV_externalSubstitution P (ρ false z.2))
  change _ = ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
    (∫ z : T × T, v (z.1-z.2) • gaussianCovarianceJointCumulant C (Z z)) at H
  have hZ (z : T × T) : gaussianCovarianceJointCumulant C (Z z) =
      referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z := by
    unfold referenceUV_torusTwoMarkedCumulant
    dsimp only
    apply congrArg (gaussianCovarianceJointCumulant C)
    let D₁ := referenceUV_externalSubstitution P (ρ true z.1)
    let D₂ := referenceUV_externalSubstitution P (ρ false z.2)
    let X (i : Fin (r+q)) := referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M v χ φ i)
    have ha₁ : a 0 = Fin.castSucc (Fin.last (r+q)) := by apply Fin.ext; rfl
    have ha₂ : a 1 = Fin.last ((r+q)+1) := by apply Fin.ext; rfl
    change Function.update (Function.update W (a 0) D₁) (a 1) D₂ =
      Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₂
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₁ X)
    rw [ha₁, ha₂]
    funext i
    refine Fin.lastCases (n := (r+q)+1) (motive := fun i =>
      Function.update (Function.update W (Fin.castSucc (Fin.last (r+q))) D₁)
        (Fin.last ((r+q)+1)) D₂ i = Fin.lastCases D₂ (Fin.lastCases D₁ X) i) ?_ ?_ i
    · simp only [Function.update_self, Fin.lastCases_last]
    · intro i
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)), Fin.lastCases_castSucc]
      refine Fin.lastCases (n := r+q) (motive := fun i =>
        Function.update W (Fin.castSucc (Fin.last (r+q))) D₁ (Fin.castSucc i) = Fin.lastCases D₁ X i) ?_ ?_ i
      · simp only [Function.update_self, Fin.lastCases_last]
      · intro k
        have hne : Fin.castSucc (Fin.castSucc k) ≠ Fin.castSucc (Fin.last (r+q)) :=
          fun e => (Fin.ne_of_lt (Fin.castSucc_lt_last k)) (Fin.castSucc_injective _ e)
        rw [Function.update_of_ne hne, Fin.lastCases_castSucc]
        have hφ' (i : Fin (q+2)) : Measurable (φ' i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ' i)) ?_ ?_ i
          · intro j; simpa [φ'] using (hφ j).measurable
          · intro j; simp [φ']
        obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective k
        unfold X referenceUV_torusIntegratedBareWord
        simp only [Equiv.symm_apply_apply]
        rcases u with u | u
        · simp only [Sum.elim_inl]
          change W ((finSumFinEquiv (m := r) (n := q+2)) (.inl u)) = _
          unfold W
          rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ' u]
        · simp only [Sum.elim_inr]
          change W ((finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.castAdd 2 u))) = _
          unfold W
          rw [referenceUV_bareSpatialVertex_integral_source L hL M v χ' φ' hφ']
          simp only [χ', φ', Fin.addCases_left]
  simp_rw [hZ] at H
  exact H

end TiltedIsing.Impl.RG

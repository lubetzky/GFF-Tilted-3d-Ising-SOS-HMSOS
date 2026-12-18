-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherAnnularAnalytic
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherTaylor
public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
import Mathlib.Tactic

/-! # Taylor coefficients of the actual higher-source carrier moments -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann
open scoped BigOperators Polynomial

namespace TiltedIsing.Impl.RG

private theorem higherInsertion_coeff
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (A : Finset (Fin m)) (n : ℕ) :
    let d := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
      (referenceLatticeCarrierFullKernelDet_ne_zero D)
    let Y (i : Fin m) : Algebra.even d :=
      ⟨referenceLatticeCarrierSourceInsertion D (J i),
        (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩
    let V := referenceLatticeInteractionEven D v
    (n.factorial : ℂ) • (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D J A)).coeff n =
      E (((∏ i ∈ A, Y i) * V ^ n : Algebra.even d) : Algebra d) := by
  intro d E Y V
  rw [referenceLatticeCarrierInsertionPolynomial_coeff, smul_eq_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)]
  have h := congrArg (fun x : Algebra.even d => E (x : Algebra d))
    (mul_comm (V ^ n) (∏ i ∈ A, Y i))
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow] at h
  exact h

/-- The polarized finite-carrier coefficient equals the coupling
coefficient of the formal logarithm through the total source and
interaction order. All moments are the actual finite Grassmann moments. -/
theorem referenceLatticeCarrierPolarizedCoefficient_eq_higherTaylor
    (D : ReferenceLatticeCarrierDatum) (v : (ℤ × ℤ) → ℂ)
    {m : ℕ} (J : Fin m → ReferenceDensityTorusSource) (r : ℕ) :
    let W (A : Finset (Fin m)) :=
      (referenceLatticeCarrierInsertionPolynomial D v
        (referenceLatticeCarrierHigherSourceProduct D J A) : ℂ⟦X⟧)
    referenceLatticeCarrierPolarizedCoefficient D v J r =
      coeff r
        ((referenceUV_finiteLog (m + r) (firstSourceExternalMomentPolynomial W - 1)).coeff
          (firstSourceLabelDegree (Finset.univ : Finset (Fin m)))) := by
  intro W
  let E := gaussianExpectationLinearMap (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let Y (i : Fin m) : Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
    ⟨referenceLatticeCarrierSourceInsertion D (J i),
      (referenceLatticeCarrierSourceInsertion_even_zeroScalar D (J i)).1⟩
  let V := referenceLatticeInteractionEven D v
  have hW (A : Finset (Fin m)) (n : ℕ) :
      (n.factorial : ℂ) • coeff n (W A) =
        E (((∏ i ∈ A, Y i) * V ^ n : Algebra.even _) : Algebra _) := by
    simpa only [W, Polynomial.coeff_coe] using higherInsertion_coeff D v J A n
  have hW0 : constantCoeff (W ∅) = 1 := by
    have h := hW ∅ 0
    simpa only [Nat.factorial_zero, Nat.cast_one, one_smul, Finset.prod_empty, pow_zero,
      mul_one, Subalgebra.coe_one, coeff_zero_eq_constantCoeff_apply, E,
      gaussianExpectationLinearMap_apply, gaussianExpectation_one] using h
  let X : Fin m ⊕ₗ Fin r → Algebra.even _ := Sum.elim Y (fun _ => V)
  have hX : (Sum.elim (fun i => referenceLatticeCarrierSourceInsertion D (J i))
      (fun _ : Fin r => referenceLatticeCarrierInteraction D 1 v) : Fin m ⊕ₗ Fin r → _) =
      fun i => (X i : Algebra _) := by
    funext i
    change Fin m ⊕ Fin r at i
    cases i <;> rfl
  have hS (T : Finset (Fin m ⊕ₗ Fin r)) :
      E ((T.sort (· ≤ ·)).map (fun i => (X i : Algebra _))).prod =
        (T.toRight.card.factorial : ℂ) • coeff T.toRight.card (W T.toLeft) := by
    rw [sortedProduct_even, hW]
    congr 2
    let T' : Finset (Fin m ⊕ Fin r) := T
    change (∏ i ∈ T', Sum.elim Y (fun _ => V) i) =
      (∏ i ∈ T'.toLeft, Y i) * V ^ T'.toRight.card
    calc
      _ = ∏ i ∈ T'.toLeft.disjSum T'.toRight, Sum.elim Y (fun _ => V) i := by
        rw [Finset.toLeft_disjSum_toRight]
      _ = _ := by rw [Finset.prod_disjSum]; simp
  unfold referenceLatticeCarrierPolarizedCoefficient
  dsimp only
  rw [hX]
  change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun T : Finset (Fin m ⊕ₗ Fin r) => E ((T.sort (· ≤ ·)).map
      (fun i => (X i : Algebra _))).prod)).coeff _ = _
  simp_rw [hS]
  change (r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
    (fun T : Finset (Fin m ⊕ Fin r) => (T.toRight.card.factorial : ℂ) •
      coeff T.toRight.card (W T.toLeft))).coeff
    (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ Fin r))) = _
  rw [referenceLatticeHigherMoment_log_coeff W hW0]
  simp only [Fintype.card_sum, Fintype.card_fin, smul_eq_mul, referenceUV_finiteLog]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) : (r.factorial : ℂ) ≠ 0)]

end TiltedIsing.Impl.RG

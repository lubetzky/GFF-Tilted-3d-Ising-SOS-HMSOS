-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionHigherPrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNeumannChains
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! # Compensator orders in the signed residual cofactors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- For each corrected residual entry, take the indicated power of the
signed compensator insertion between the original cutoff-zero covariance
and the two site lifts. Order zero is the bare cutoff-zero contraction. -/
@[expose] noncomputable def physicalT3LiftedCorrectionOrder {q m : ℕ}
    (C J : Matrix (Fin m) (Fin m) ℂ) (B W : Matrix (Fin q) (Fin m) ℂ) (k : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  B * C * (-(J.transpose * C)) ^ k * W.transpose

/-- In each corrected row, keep its partner slot. The signed fast
cofactor is constant in the compensator tag and retains the signs of all
extending fast matchings. -/
theorem physicalT3_residualPolyDet_correctionRows_eq_cofactorSum
    {q : ℕ} (F : Matrix (Fin q) (Fin q) ℂ)
    (D : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (S : Finset (Fin q)) :
    (Matrix.of (S.piecewise D (Polynomial.C.mapMatrix F))).det =
      ∑ partner : S → Fin q, (∏ i : S, D i (partner i)) *
        Polynomial.C (physicalT3CorrectionRowsCofactor F S partner) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def,
    ← Int.cast_smul_eq_zsmul (Polynomial ℂ), smul_eq_mul]
  change (∑ σ : Equiv.Perm (Fin q), (σ.sign : Polynomial ℂ) *
    ∏ i, S.piecewise D (Polynomial.C.mapMatrix F) i (σ i)) = _
  simp only [physicalT3CorrectionRowsCofactor, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  let f : S → Fin q := fun i => σ i
  have hsplit : (∏ i, S.piecewise D (Polynomial.C.mapMatrix F) i (σ i)) =
      (∏ i : S, D i (f i)) * ∏ i ∈ Sᶜ, Polynomial.C (F i (σ i)) := by
    rw [← Finset.prod_mul_prod_compl S (fun i => S.piecewise D (Polynomial.C.mapMatrix F) i (σ i))]
    congr 1
    · rw [← Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => D i (σ i))]
      exact Finset.prod_congr rfl fun i hi => by simp [Finset.piecewise, hi]
    · exact Finset.prod_congr rfl fun i hi => by
        simp [Finset.piecewise, Finset.mem_compl.mp hi]
  rw [hsplit, Finset.sum_eq_single f]
  · simp only [f, ite_true, map_mul, map_intCast, map_prod]
    ring
  · intro p _ hp
    rw [ite_eq_right (Ne.symm hp), map_zero, mul_zero]
  · simp

/-- With any number of residual rows, the coefficient of the determinant
jet is the signed joint cofactor sum over corrected masks, white partners
and compensator orders. The entries can already contain the original
forest interpolation factors. The empty mask is included once. -/
theorem physicalT3_residualPolyDet_coeff_eq_correctionOrders
    {q : ℕ} (F : Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (L : Fin (n+1) → Matrix (Fin q) (Fin q) ℂ) :
    let D := Matrix.of fun i j => ∑ k : Fin (n+1), Polynomial.monomial k.val (L k i j)
    ((Polynomial.C.mapMatrix F + D).det).coeff n =
      ∑ S : Finset (Fin q), ∑ partner : S → Fin q, ∑ order : S → Fin (n+1),
        if (∑ i : S, (order i).val) = n then
          (∏ i : S, L (order i) i (partner i)) * physicalT3CorrectionRowsCofactor F S partner
        else 0 := by
  intro D
  have hmask : (D + Polynomial.C.mapMatrix F).det =
      ∑ S : Finset (Fin q), (Matrix.of (S.piecewise D (Polynomial.C.mapMatrix F))).det :=
    Matrix.detRowAlternating.map_add_univ D (Polynomial.C.mapMatrix F)
  rw [add_comm, hmask]
  simp_rw [physicalT3_residualPolyDet_correctionRows_eq_cofactorSum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun partner _ => ?_
  have hProd : (∏ i : S, D i (partner i)) =
      ∑ order : S → Fin (n+1), ∏ i : S, Polynomial.monomial (order i).val (L (order i) i (partner i)) := by
    simpa only [D, Matrix.of_apply] using
      (Fintype.prod_sum (fun (i : S) (k : Fin (n+1)) =>
        Polynomial.monomial k.val (L k i (partner i))))
  rw [hProd, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro order _
  have hMono : (∏ i : S, Polynomial.monomial (order i).val (L (order i) i (partner i))) =
      Polynomial.monomial (∑ i : S, (order i).val) (∏ i : S, L (order i) i (partner i)) := by
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Finset.prod_mul_distrib,
      ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hMono, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial,
    add_zero, Polynomial.coeff_monomial]

end TiltedIsing.Impl.RG.Packet3


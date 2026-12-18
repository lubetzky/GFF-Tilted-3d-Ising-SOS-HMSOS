-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernel
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.Tactic

/-! # Evaluation of an ordered kernel on an exterior word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

private def legEval (n : ℕ) {k : ℕ} (w : Fin k → Leg) :
    Gen (pairCount n) →ₗ[ℂ] (Fin k → ℂ) where
  toFun u j := u (fieldIndex (reduceSite n (w j).1) (w j).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def kernelDeterminant (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (d : ℕ) : Gen (pairCount n) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  if h : d = k then h.symm ▸
    ((Matrix.detRowAlternating : (Fin k → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ).compLinearMap (legEval n w))
  else 0

private noncomputable def unphasedCoordinate (n : ℕ) {k : ℕ} (w : Fin k → Leg) :
    Alg (pairCount n) →ₗ[ℂ] ℂ :=
  (TwoBlock.basis (pairCount n)).constr ℂ fun S =>
    if hS : S.card = k then (orderingMatrix n w S hS).det else 0

private theorem unphasedCoordinate_eq (n : ℕ) {k : ℕ} (w : Fin k → Leg) :
    unphasedCoordinate n w = ExteriorAlgebra.liftAlternating (kernelDeterminant n w) := by
  apply (TwoBlock.basis (pairCount n)).ext
  intro S
  rw [unphasedCoordinate, Module.Basis.constr_basis]
  by_cases hS : S.card = k
  · rw [dite_eq_left hS]
    rw [TwoBlock.basis, ExteriorAlgebra.basis_apply_ofCard _ hS,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    simp only [kernelDeterminant, dite_eq_left rfl, AlternatingMap.compLinearMap_apply]
    rw [show (orderingMatrix n w S hS).det = (orderingMatrix n w S hS).transpose.det
      from (Matrix.det_transpose _).symm]
    congr 1
    ext i j
    simp [legEval, orderingMatrix, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Pi.basisFun_apply, Pi.single_apply]
  · rw [dite_eq_right hS]
    rw [TwoBlock.basis, ExteriorAlgebra.basis_apply_ofCard _ rfl,
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    simp [kernelDeterminant, hS]

/-- Evaluation against one signed external generator, keeping its lattice lift. -/
@[expose] noncomputable def liftedLegEval (n : ℕ) (a : Leg) (u : Gen (pairCount n)) : ℂ :=
  seamSign n a.1 * u (fieldIndex (reduceSite n a.1) a.2)

/-- The ordered kernel with the Fermi characters restored and the seam signs retained. -/
noncomputable def liftedKernel (n : ℕ) {k : ℕ} (w : Fin k → Leg) :
    Alg (pairCount n) →ₗ[ℂ] ℂ :=
  ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1) • unphasedCoordinate n w

theorem liftedKernel_ιMulti_same (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (u : Fin k → Gen (pairCount n)) :
    liftedKernel n w (ExteriorAlgebra.ιMulti ℂ k u) =
      (k.factorial : ℂ)⁻¹ * (Matrix.of fun i j => liftedLegEval n (w j) (u i)).det := by
  rw [liftedKernel, unphasedCoordinate_eq, LinearMap.smul_apply, smul_eq_mul,
    ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [kernelDeterminant, dite_eq_left rfl, AlternatingMap.compLinearMap_apply]
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
    u i (fieldIndex (reduceSite n (w j).1) (w j).2)
  change ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1) * A.det = _
  rw [show (Matrix.of fun i j => liftedLegEval n (w j) (u i)) =
      Matrix.of (fun i j => seamSign n (w j).1 * A i j) from rfl,
    Matrix.det_mul_row]
  ring

theorem liftedKernel_ιMulti_ne (n : ℕ) {k d : ℕ} (w : Fin k → Leg)
    (u : Fin d → Gen (pairCount n)) (h : d ≠ k) :
    liftedKernel n w (ExteriorAlgebra.ιMulti ℂ d u) = 0 := by
  rw [liftedKernel, unphasedCoordinate_eq, LinearMap.smul_apply,
    ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [kernelDeterminant, h]

theorem phaseStrippedKernel_eq_liftedKernel_div (n : ℕ) (V : Alg (pairCount n)) {k : ℕ}
    (w : Fin k → Leg) :
    phaseStrippedKernel n V w = liftedKernel n w V / ∏ i, fermiPhase (w i).2 (w i).1 := by
  unfold phaseStrippedKernel liftedKernel unphasedCoordinate
  rw [LinearMap.smul_apply, smul_eq_mul, Module.Basis.constr_apply_fintype, Finset.prod_div_distrib]
  have h (S : Finset (Fin (4 * pairCount n))) :
      (TwoBlock.basis (pairCount n)).equivFun V S •
        (if hS : S.card = k then (orderingMatrix n w S hS).det else 0) =
      (if hS : S.card = k then (TwoBlock.basis (pairCount n)).coord S V *
        (orderingMatrix n w S hS).det else 0) := by
    split_ifs <;> simp [Module.Basis.coord_apply, Module.Basis.equivFun_apply, smul_eq_mul]
  simp only [h, div_eq_mul_inv]
  ring

/-- The signed ordered kernel (6.5) of a homogeneous decomposable word
is one determinant, with the factorial and phase conventions of (6.6). -/
theorem phaseStrippedKernel_ιMulti (n : ℕ) {k : ℕ} (w : Fin k → Leg)
    (u : Fin k → Gen (pairCount n)) :
    phaseStrippedKernel n (ExteriorAlgebra.ιMulti ℂ k u) w =
      ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1 / fermiPhase (w i).2 (w i).1) *
        (Matrix.of fun i j => u i (fieldIndex (reduceSite n (w j).1) (w j).2)).det := by
  have h (V : Alg (pairCount n)) : phaseStrippedKernel n V w =
      ((k.factorial : ℂ)⁻¹ * ∏ i, seamSign n (w i).1 / fermiPhase (w i).2 (w i).1) *
        unphasedCoordinate n w V := by
    unfold phaseStrippedKernel unphasedCoordinate
    rw [Module.Basis.constr_apply_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro S _
    split_ifs <;> simp [Module.Basis.coord_apply, smul_eq_mul]
  rw [h, unphasedCoordinate_eq, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [kernelDeterminant]
  rfl

end TiltedIsing.Impl.Reference.GMT17Native

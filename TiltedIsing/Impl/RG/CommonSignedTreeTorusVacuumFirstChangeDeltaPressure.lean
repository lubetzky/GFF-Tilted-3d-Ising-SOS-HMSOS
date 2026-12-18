-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeDeltaForest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeMinorPerturbation
import Mathlib.Tactic

/-! # The pressure cost of perturbing a mixed stencil determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

/-- The hard mixture of the two delta kernels can sit under a forest
and be perturbed by Gram entries. Only the perturbation's Gram
norms enter the resulting product. Unit site phases preserve the
budget, and zero site factors permit boundary or border slots. -/
theorem vacuumFirstChange_forestDeltaAdd_det_le
    {V X Y : Type*} [DecidableEq X] [DecidableEq Y] {n : ℕ}
    (g : SimpleGraph V) (h : Sym2 V → ℝ)
    (b w : Fin n → V) (x z : Fin n → X) (π : X → Y) (keep : Fin n → Bool)
    (a c : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U W : Fin n → H) :
    let same (i j : Fin n) := if keep j then decide (x i = z j) else decide (π (x i) = π (z j))
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      a i * (if same i j then (forestInterpolation g h (b i) (w j) : ℂ) else 0) * c j
    let E : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟪U i,W j⟫_ℂ
    ‖(B + E).det‖ ≤ (∏ i, (1 + ‖U i‖)) * ∏ j, (1 + ‖W j‖) := by
  intro same B E
  apply vacuumFirstChange_det_add_le_of_unitMinors B E _ U W (fun _ _ => rfl)
  intro m r s
  let F : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    if same (r i) (s j) then (forestInterpolation g h (b (r i)) (w (s j)) : ℂ) else 0
  have he : B.submatrix r s =
      Matrix.diagonal (a ∘ r) * F * Matrix.diagonal (c ∘ s) := by
    ext i j
    simp [B,F,mul_diagonal]
  have hF : ‖F.det‖ ≤ 1 :=
    vacuumFirstChange_forestDeltaMix_det_le g h (b ∘ r) (w ∘ s) (x ∘ r) (z ∘ s) π (keep ∘ s)
  rw [he, det_mul, det_mul, det_diagonal, det_diagonal, norm_mul, norm_mul, norm_prod, norm_prod]
  exact (mul_le_mul
    (mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha (r i)))
      hF (norm_nonneg _) zero_le_one)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc (s j))) (by positivity)
    (by positivity)).trans_eq (by norm_num)

end TiltedIsing.Impl.RG.Packet3


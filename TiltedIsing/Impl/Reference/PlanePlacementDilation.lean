-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
import all TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Dilation of the signed plane history placement -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

/-- Multiplying the root position, tree displacements and occurrence offsets by the
same real scalar multiplies all reconstructed vertex positions by that scalar. -/
theorem continuumTreeTranslation_smul {n : ℕ} (root : Fin (n + 1))
    (rank : Fin (n + 1) → ℕ)
    (p : {i : Fin (n + 1) // i ≠ root} → Fin (n + 1))
    (hp : ∀ i, rank (p i) < rank i.val)
    (fwd : {i : Fin (n + 1) // i ≠ root} → Bool)
    (a : ℝ × ℝ) (y d : {i : Fin (n + 1) // i ≠ root} → ℝ × ℝ)
    (c : ℝ) (i : Fin (n + 1)) :
    continuumTreeTranslation root rank p hp fwd (c • a)
        (fun k => c • y k) (fun k => c • d k) i =
      c • continuumTreeTranslation root rank p hp fwd a y d i := by
  induction i using (measure rank).wf.induction with
  | h i ih =>
    conv_lhs => rw [continuumTreeTranslation]
    conv_rhs => arg 2; rw [continuumTreeTranslation]
    by_cases hi : i = root
    · simp only [dite_eq_left hi]
    · simp only [dite_eq_right hi]
      rw [ih (p ⟨i, hi⟩) (hp ⟨i, hi⟩)]
      split_ifs <;> simp only [smul_add, smul_sub]

/-- The signed plane history uses the same dilated positions on all field
and source occurrences, with no change of their labels. -/
theorem nativePositionHistoryPlacement_smul
    {r q t : ℕ} {f src : Fin (r + 1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r + 1)) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ)
    (x : Fin H.1.val.toList.length → ℝ × ℝ) (c : ℝ) :
    nativePositionHistoryPlacement A pick H root (fun i l => c • y i l) (fun k => c • x k) =
      fun i l => c • nativePositionHistoryPlacement A pick H root y x i l := by
  funext i l
  unfold nativePositionHistoryPlacement
  dsimp only
  rw [smul_add]
  congr 1
  simp only [← smul_sub, ← smul_neg]
  conv_lhs => arg 6; rw [← smul_zero c]
  exact continuumTreeTranslation_smul root _ _ _ _ 0 _ _ c i

/-- Each selected line displacement has two real coordinates. Halving all
displacements in a plane integral gives a factor of four for each line. -/
theorem integral_planeHistory_half_displacements {n : ℕ} (F : (Fin n → ℝ × ℝ) → ℂ) :
    (∫ x : Fin n → ℝ × ℝ, F ((1 / 2 : ℝ) • x)) =
      (4 : ℝ) ^ n • ∫ x : Fin n → ℝ × ℝ, F x := by
  rw [Measure.integral_comp_smul_of_nonneg volume F (1 / 2 : ℝ) (hR := by norm_num)]
  congr 1
  simp only [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((1 / 2 : ℝ) ^ (n * 2))⁻¹ = (4 : ℝ) ^ n
  rw [Nat.mul_comm n 2, pow_mul, ← inv_pow]
  norm_num

end TiltedIsing.Impl.Reference.Packet7R1

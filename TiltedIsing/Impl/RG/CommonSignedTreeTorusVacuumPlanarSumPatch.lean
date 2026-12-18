-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationBlackForms
import TiltedIsing.Impl.RG.SelectedPatchGram
import Mathlib.Tactic

/-! # Squared row and column mass of the planar honeycomb patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Lozenge

/-- Selected patch rows have absolute mass at most three, including the
identity case on the complement. -/
theorem vacuumPlanar_selectedPatch_row_norm_sum_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) :
    ∑ j, ‖selectedPatchMatrix S w i j‖ ≤ 3 := by
  by_cases hi : S.patch i = none
  · simp [selectedPatchMatrix, hi, apply_ite]
  let a := planeEdgeWeight w (S.black i)
  have ha (j : Fin n) : 0 ≤ a (S.white j) := by
    unfold a planeEdgeWeight
    split_ifs <;> first | exact w.a_pos.le | exact w.b_pos.le | exact w.c_pos.le | exact le_rfl
  have hr := congrArg Complex.re (firstIntegrationPatch_row_action S w i (fun _ => 1) hi)
  simp only [mul_one, Complex.re_sum] at hr
  have hl (j : Fin n) : ‖selectedPatchMatrix S w i j‖ = (selectedPatchMatrix S w i j).re := by
    simp only [selectedPatchMatrix, hi, ite_false]
    change ‖(if S.patch j = S.patch i then (a (S.white j) : ℂ) else 0)‖ = _
    split_ifs <;> simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha j)] <;> rfl
  simp_rw [hl]
  rw [hr]
  calc
    _ ≤ ∑ _r : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs
      · simpa only [Complex.ofReal_re] using (selectedPatch_edgeWeight_bounds w (S.black i) r).2
      · norm_num
    _ = 3 := by norm_num

/-- The black patch form has the same absolute coefficient bound. -/
theorem vacuumPlanar_selectedPatch_column_norm_sum_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) :
    ∑ j, ‖selectedPatchMatrix S w j i‖ ≤ 3 := by
  simpa only [selectedPatchMatrix_dual, Matrix.transpose_apply] using
    vacuumPlanar_selectedPatch_row_norm_sum_le S.dual w i

/-- Only the three honeycomb neighbours contribute to a patch row.
The identity rows on the complement have squared mass one. -/
theorem vacuumPlanar_selectedPatch_row_sq_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) :
    ∑ j, ‖selectedPatchMatrix S w i j‖ ^ 2 ≤ 3 := by
  by_cases hi : S.patch i = none
  · simp [selectedPatchMatrix, hi, apply_ite]
  let a := planeEdgeWeight w (S.black i)
  have h := firstIntegrationPatch_row_action S w i (fun x => (a x : ℂ)) hi
  have hl (j : Fin n) :
      selectedPatchMatrix S w i j * (a (S.white j) : ℂ) =
        (‖selectedPatchMatrix S w i j‖ ^ 2 : ℝ) := by
    simp only [selectedPatchMatrix, hi, ite_false]
    change (if S.patch j = S.patch i then (a (S.white j) : ℂ) else 0) * _ = _
    split_ifs <;> simp [pow_two, ← Complex.ofReal_mul] <;> rfl
  simp_rw [hl] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re] at hr
  rw [hr]
  calc
    _ ≤ ∑ _r : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs with hretained
      · change (((a (honeycombNeighborCoord (S.black i) r) : ℂ) *
          (a (honeycombNeighborCoord (S.black i) r) : ℂ))).re ≤ 1
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        obtain ⟨h₀, h₁⟩ := selectedPatch_edgeWeight_bounds w (S.black i) r
        exact (mul_le_of_le_one_left h₀ h₁).trans h₁
      · norm_num
    _ = 3 := by norm_num

/-- The same bound applies to a deleted row of the transposed patch,
used on the black side of the planar covariance. -/
theorem vacuumPlanar_selectedPatch_column_sq_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights) (i : Fin n) :
    ∑ j, ‖selectedPatchMatrix S w j i‖ ^ 2 ≤ 3 := by
  simpa only [selectedPatchMatrix_dual, Matrix.transpose_apply] using
    vacuumPlanar_selectedPatch_row_sq_le S.dual w i

end TiltedIsing.Impl.RG.Packet3


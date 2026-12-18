-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWProjectGrid

import TiltedIsing.Impl.Sector.FreeCentralSectorCenterTilt

/-! # Uniform period-matrix bounds for the KSW reference estimate -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open scoped Matrix

noncomputable section

private theorem volume_lower_of_shape (T : RGTorusShape) (H : ℝ) (hT : rgTorusShapeNorm T ≤ H) :
    (T.scale : ℝ) ^ 2 ≤ 2 * H ^ 2 * freeSectorVolume T := by
  let B := T.basis
  let A : Hessian := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  let C : Hessian := !![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)]
  let n := (T.scale : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hAC : A * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two, B,
        T.basis.right₁₁, T.basis.right₁₂, T.basis.right₂₁, T.basis.right₂₂]
  have hp : A.det * C.det = 1 := by rw [← Matrix.det_mul, hAC, Matrix.det_one]
  have hV : freeSectorVolume T = |C.det| := by
    rw [freeSectorVolume_eq_abs_det, show C.det = _ from Matrix.det_fin_two_of ..]
  have hp' : freeSectorVolume T * |A.det| = 1 := by
    rw [hV, mul_comm, ← abs_mul, hp, abs_one]
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hT
  have hHn : 0 ≤ H / n := (abs_nonneg _).trans h₁₁
  have hdet : |A.det| ≤ 2 * (H / n) ^ 2 := by
    rw [show A.det = _ from Matrix.det_fin_two_of ..]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, pow_two]
    exact add_le_add (mul_le_mul h₁₁ h₂₂ (abs_nonneg _) hHn)
      (mul_le_mul h₁₂ h₂₁ (abs_nonneg _) hHn)
  have h := mul_le_mul_of_nonneg_left hdet
    (show 0 ≤ freeSectorVolume T from Nat.cast_nonneg (Fintype.card (RGTorusBlackVertex T)))
  rw [hp'] at h
  have he : freeSectorVolume T * (2 * (H / n) ^ 2) = (2 * H ^ 2 * freeSectorVolume T) / n ^ 2 := by
    rw [div_pow]
    ring
  rw [he, le_div_iff₀ (sq_pos_of_pos hn), one_mul] at h
  exact h

private theorem rowSq_le_of_shape (T : RGTorusShape) (H : ℝ) (hT : rgTorusShapeNorm T ≤ H)
    (i : I2) : rowSq (referencePeriods T) i ≤ 2 * (H * (T.scale : ℝ)) ^ 2 := by
  let n := (T.scale : ℝ)
  let B := T.basis
  let F := rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n) ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hn : 0 < n := by dsimp [n]; positivity
  have hF : F ≤ H := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
    ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hentry (x : ℝ) (hx : |x / n| ≤ F) : x ^ 2 ≤ (H * n) ^ 2 := by
    rw [abs_div, abs_of_pos hn] at hx
    have hh := pow_le_pow_left₀ (abs_nonneg _) ((div_le_iff₀ hn).mp (hx.trans hF)) 2
    rwa [sq_abs] at hh
  have hs : (referencePeriodSign T : ℝ) ^ 2 = 1 := by unfold referencePeriodSign; split <;> norm_num
  fin_cases i
  · change (((referencePeriodSign T * B.a : ℤ) : ℝ)) ^ 2 +
      (((referencePeriodSign T * B.c : ℤ) : ℝ)) ^ 2 ≤ 2 * (H * n) ^ 2
    rw [Int.cast_mul, Int.cast_mul, mul_pow, mul_pow, hs, one_mul, one_mul]
    linarith only [hentry _ ha, hentry _ hc]
  · change (B.b : ℝ) ^ 2 + (B.d : ℝ) ^ 2 ≤ 2 * (H * n) ^ 2
    linarith only [hentry _ hb, hentry _ hd]

private theorem det_sq_le_rowSq (E : PeriodMatrix) :
    (E.det : ℝ) ^ 2 ≤ rowSq E 0 * rowSq E 1 := by
  rw [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, rowSq, rowSq]
  nlinarith only [sq_nonneg ((E 0 0 : ℝ) * (E 1 0 : ℝ) + (E 0 1 : ℝ) * (E 1 1 : ℝ))]

/-- The normalized project shape bound implies KSW (5) with a common
constant. The positive determinant grows quadratically in project scale. -/
theorem referencePeriods_wellShaped (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H →
      wellShaped C (referencePeriods T) ∧
      (T.scale : ℝ) ^ 2 ≤ (2 * max 1 H ^ 2) * ((referencePeriods T).det : ℝ) := by
  let A := max 1 H
  let C := 4 * A ^ 4
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, by dsimp [C]; positivity, fun T hT => ?_⟩
  let E := referencePeriods T
  let V := (E.det : ℝ)
  have hV : 0 < V := Int.cast_pos.mpr (referencePeriods_det_pos T)
  have hav := volume_lower_of_shape T A (hT.trans (le_max_right 1 H))
  rw [← referencePeriods_det T] at hav
  refine ⟨⟨referencePeriods_det_pos T, ?_⟩, hav⟩
  have hu (i : I2) : rowSq E i ≤ C * V := calc
    _ ≤ 2 * (A * (T.scale : ℝ)) ^ 2 :=
      rowSq_le_of_shape T A (hT.trans (le_max_right 1 H)) i
    _ = 2 * A ^ 2 * (T.scale : ℝ) ^ 2 := by ring
    _ ≤ 2 * A ^ 2 * ((2 * A ^ 2) * V) := mul_le_mul_of_nonneg_left hav (by positivity)
    _ = _ := by dsimp [C]; ring
  have hn (i : I2) : 0 ≤ rowSq E i := by unfold rowSq; positivity
  have hdet := det_sq_le_rowSq E
  intro i
  refine ⟨hu i, ?_⟩
  have he (r : ℝ) (hr : V ^ 2 ≤ r * (C * V)) : V ≤ C * r := by
    apply le_of_mul_le_mul_right _ hV
    calc
      _ = V ^ 2 := by ring
      _ ≤ r * (C * V) := hr
      _ = _ := by ring
  fin_cases i
  · exact he _ (hdet.trans (mul_le_mul_of_nonneg_left (hu 1) (hn 0)))
  · exact he _ ((by simpa only [mul_comm] using hdet : V ^ 2 ≤ rowSq E 1 * rowSq E 0).trans
      (mul_le_mul_of_nonneg_left (hu 0) (hn 1)))

end

end TiltedIsing.KSWDraft

end

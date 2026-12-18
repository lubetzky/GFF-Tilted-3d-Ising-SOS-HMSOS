-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.MarkedMixedPathReserve
import Mathlib.Tactic

/-! # Path propagation in the extended nonnegative mass of the signed rows -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The source and change path estimate applies directly to finite
extended nonnegative masses. Both rates are kept when transferring the
scalar recurrence to the plane coefficient mass. -/
theorem marked_mass_forced_recursion_le_of_sourcePath_and_changePath
    (t h j : ℕ) (hj : max t h ≤ j) (x : ℕ → ℝ≥0∞) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFin : ∀ k, max t h ≤ k → k ≤ j → x k < ⊤)
    (hInit : x (max t h) ≤ ENNReal.ofReal (B * decay (1/8)^(max t h-t) * decay (5/8)^(max t h-h)))
    (hStep : ∀ k, max t h ≤ k → k < j →
      x (k+1) ≤ ENNReal.ofReal (decay (7/8)) * x k +
        ENNReal.ofReal (C * decay (1/8)^(k-t) * decay (7/8)^(k-h))) :
    x j ≤ ENNReal.ofReal ((B + C / (decay (1/8)*decay (5/8)*(1-decay (1/8)))) *
      decay (1/8)^(j-t) * decay (5/8)^(j-h)) := by
  have hq : 0 < decay (1/8) := decay_pos _
  have hr : 0 < decay (7/8) := decay_pos _
  have hu : 0 < decay (5/8) := decay_pos _
  have hInit' : (x (max t h)).toReal ≤ B * decay (1/8)^(max t h-t) * decay (5/8)^(max t h-h) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hInit
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hStep' (k : ℕ) (hk : max t h ≤ k) (hk' : k < j) :
      (x (k+1)).toReal ≤ decay (7/8) * (x k).toReal + C * decay (1/8)^(k-t) * decay (7/8)^(k-h) := by
    have hProd : ENNReal.ofReal (decay (7/8)) * x k < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFin k hk hk'.le)
    have hSum := ENNReal.add_lt_top.mpr ⟨hProd, ENNReal.ofReal_lt_top
      (r := C * decay (1/8)^(k-t) * decay (7/8)^(k-h))⟩
    have h := ENNReal.toReal_mono hSum.ne (hStep k hk hk')
    rwa [ENNReal.toReal_add hProd.ne ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)] at h
  have h := marked_forced_recursion_le_of_sourcePath_and_changePath t h j hj
    (fun k => (x k).toReal) hB hC hInit' hStep'
  have hf := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_toReal (hFin j hj le_rfl).ne] at hf

end TiltedIsing.Impl.Reference.Packet7R1

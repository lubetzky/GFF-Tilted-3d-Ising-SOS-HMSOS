-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.ModeWeight
public import TiltedIsing.Frozen.V2.Defs.PinnedMode
public import TiltedIsing.Frozen.Defs.TestPairing

@[expose] public section

open MeasureTheory

namespace TiltedIsing.V2

theorem modeWeight_div_modeWeight (s r : ℝ) (m : ℤ × ℤ) :
    modeWeight s m / modeWeight r m = modeWeight (s - r) m := by
  simp only [modeWeight]
  have hb : 0 < 1 + (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 := by positivity
  rw [← Real.rpow_sub hb]
  congr 1
  ring

theorem pinnedMode_div_modeWeight (s r : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ) (i : (ℤ × ℤ) × Bool)
    (u : EuclideanSpace ℝ (Fin 2)) :
    pinnedMode s ψ χ j i u / modeWeight r i.1 = pinnedMode (s - r) ψ χ j i u := by
  unfold pinnedMode
  calc
    modeWeight s i.1 * (windowMode χ j i u - (∫ v, windowMode χ j i v) * ψ u) /
        modeWeight r i.1 =
        (modeWeight s i.1 / modeWeight r i.1) *
          (windowMode χ j i u - (∫ v, windowMode χ j i v) * ψ u) := by ring
    _ = modeWeight (s - r) i.1 *
        (windowMode χ j i u - (∫ v, windowMode χ j i v) * ψ u) := by
      rw [modeWeight_div_modeWeight]

theorem testPairing_const_mul (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ) :
    TiltedIsing.testPairing μ k (fun u ↦ c * f u) h = c * TiltedIsing.testPairing μ k f h := by
  simp only [TiltedIsing.testPairing, integral_const_mul]
  rw [← tsum_mul_left]
  congr 1
  funext x
  ring

end TiltedIsing.V2

end

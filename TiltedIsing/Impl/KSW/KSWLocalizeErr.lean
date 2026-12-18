-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeCellMean
public import TiltedIsing.Impl.KSW.KSWLocalizeBulk

/-! # KSW Lemma 6.3: the cell error as a function on the chart plane

`kswErr P E n x` is `Simpson − mean` of `(r,s) ↦ log P(chart(x + F(r,s)))` at the origin with spacing
`h = 1/n`.  It is `ℤ²`-periodic in `x`, and the Simpson-minus-mean error at a point `w` of the
node-centred picture (`kswPskew`) is `kswErr` at `x_j + F w`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open MeasureTheory
open scoped Classical

noncomputable section

theorem ksw_simp2_shift (g : ℝ → ℝ → ℝ) (x y h : ℝ) :
    kswSimp2 g x y h = kswSimp2 (fun r s => g (x + r) (y + s)) 0 0 h := by
  rw [ksw_simp2_expand, ksw_simp2_expand]
  simp only [zero_add, add_zero, zero_sub, ← sub_eq_add_neg]

theorem ksw_cellAvg2_shift (g : ℝ → ℝ → ℝ) (x y h : ℝ) :
    kswCellAvg2 g x y h = kswCellAvg2 (fun r s => g (x + r) (y + s)) 0 0 h := by
  unfold kswCellAvg2 kswCellAvg1
  have inner : ∀ x', ∫ s in (0 - h)..(0 + h), g (x + x') (y + s) =
      ∫ s in (y - h)..(y + h), g (x + x') s := by
    intro x'
    rw [intervalIntegral.integral_comp_add_left (fun s => g (x + x') s) y]
    simp only [zero_sub, zero_add]
    congr 1
  simp only [inner]
  rw [intervalIntegral.integral_comp_add_left
    (fun x'' => (1 / (2 * h)) * ∫ s in (y - h)..(y + h), g x'' s) x]
  simp only [zero_sub, zero_add, ← sub_eq_add_neg]

/-- Cell error of `log P ∘ chart` at the chart point `x`, spacing `1/n`. -/
def kswErr (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ) : ℝ :=
  kswSimp2 (fun r s => Real.log (P (torusChart (x + kswF E n (r, s))))) 0 0 (1 / (n : ℝ)) -
    kswCellAvg2 (fun r s => Real.log (P (torusChart (x + kswF E n (r, s))))) 0 0 (1 / (n : ℝ))

theorem kswErr_periodic (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (x : I2 → ℝ)
    (k : I2 → ℤ) : kswErr P E n (x + kswLat k) = kswErr P E n x := by
  unfold kswErr
  have : (fun r s => Real.log (P (torusChart (x + kswLat k + kswF E n (r, s))))) =
      fun r s => Real.log (P (torusChart (x + kswF E n (r, s)))) := by
    funext r s
    rw [add_right_comm]
    exact congrArg Real.log (ksw_chart_periodic P _ k)
  rw [this]

theorem kswF_add (E : PeriodMatrix) (n : ℕ) (v w : ℝ × ℝ) :
    kswF E n (v.1 + w.1, v.2 + w.2) = kswF E n v + kswF E n w := by
  rw [kswF_eq, kswF_eq, kswF_eq, ← Matrix.mulVec_add]
  congr 1
  ext i; fin_cases i <;> simp

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- The node-centred cell error is the chart-plane cell error at `x_j + F w`. -/
theorem ksw_pskew_err (hS : KSWHyp P zeros H) (j : Fin (m + 1)) (E : PeriodMatrix) (n : ℕ)
    (w : ℝ × ℝ) :
    kswSimp2 (fun r s => kswPskew P E n (zeros j) (r, s)) w.1 w.2 (1 / (n : ℝ)) -
        kswCellAvg2 (fun r s => kswPskew P E n (zeros j) (r, s)) w.1 w.2 (1 / (n : ℝ)) =
      kswErr P E n (kswNodes zeros j + kswF E n w) := by
  unfold kswErr
  have e : (fun r s => kswPskew P E n (zeros j) (w.1 + r, w.2 + s)) =
      fun r s => Real.log (P (torusChart (kswNodes zeros j + kswF E n w + kswF E n (r, s)))) := by
    funext r s
    rw [hS.pskew_eq, add_assoc, ← kswF_add]
    rfl
  rw [ksw_simp2_shift, ksw_cellAvg2_shift, e]

end

end TiltedIsing.KSWDraft


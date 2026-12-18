-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeIntegrability
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Slow tests commute with normally convergent bare shell symbols -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open MeasureTheory
open scoped BigOperators

/-- For an absolutely bounded series of continuous symbols, the
periodic conserving test of (6.17), p. 49, commutes with the sum.
Only the complete signed symbol is used for each series term. -/
theorem torusPairing_hasSum_of_norm_bound {ι : Type*} [Countable ι] {j n : ℕ}
    (q : Probe j (n + 1)) (F : ι → (Fin (n + 1) → Momentum) → ℂ)
    (hF : ∀ i, Continuous (F i)) {b : ι → ℝ} (hb : Summable b)
    (hbound : ∀ i k, ‖F i k‖ ≤ b i) :
    HasSum (fun i => torusPairing q (F i)) (torusPairing q (fun k => ∑' i, F i k)) := by
  let W (p : FreeMomenta n) :=
    ∏ i, (q.packet i).density (torusConservingMomenta q.color p i)
  let H (i : ι) (p : FreeMomenta n) := F i (torusConservingMomenta q.color p) * W p
  have hW : Integrable W := by
    simpa only [one_mul] using integrable_torusTest_of_continuous q
      (continuous_const : Continuous (fun _ : Fin (n + 1) → Momentum => (1 : ℂ)))
  have hH (i : ι) : Integrable (H i) := integrable_torusTest_of_continuous q (hF i)
  have hm (i : ι) : (∫ p, ‖H i p‖) ≤ b i * (∫ p, ‖W p‖) := by
    rw [← integral_const_mul]
    exact integral_mono (hH i).norm (hW.norm.const_mul _) fun p => by
      change ‖F i (torusConservingMomenta q.color p) * W p‖ ≤ b i * ‖W p‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound i _) (norm_nonneg _)
  have hnorm : Summable (fun i => ∫ p, ‖H i p‖) :=
    (hb.mul_right _).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hm
  have hsum := hasSum_integral_of_summable_integral_norm hH hnorm
  have he (p : FreeMomenta n) :
      (∑' i, H i p) = (∑' i, F i (torusConservingMomenta q.color p)) * W p := by
    exact tsum_mul_right
  simp only [he] at hsum
  exact hsum.mul_left _

/-- A normally convergent first-shell symbol sum gives the conserving
germ extracted from slow probes before taking the jets of (6.17)
and (6.33), pp. 49 and 51. -/
theorem hasConservingGerm_of_torusPairing_hasSum {ι : Type*} [Countable ι] {j n : ℕ}
    {color : Fin (n + 1) → Fin 4} {m : ℤ × ℤ}
    (hc : ∑ i, GMT17Native.fermiPoint (color i) = GMT17Native.momentumShift m)
    (F : ι → (Fin (n + 1) → Momentum) → ℂ) (hF : ∀ i, Continuous (F i))
    {b : ι → ℝ} (hb : Summable b) (hbound : ∀ i k, ‖F i k‖ ≤ b i)
    {V : Probe j (n + 1) → ℂ}
    (hV : ∀ q, q.color = color → HasSum (fun i => torusPairing q (F i)) (V q)) :
    HasConservingGerm V color (fun p => ∑' i, F i (conservingMomenta p)) := by
  apply hasConservingGerm_torusPairing_of_color hc (continuous_tsum hF hb hbound)
  intro q hq
  exact (hV q hq).unique (torusPairing_hasSum_of_norm_bound q F hF hb hbound)

end TiltedIsing.Impl.Reference.GMT17Printed

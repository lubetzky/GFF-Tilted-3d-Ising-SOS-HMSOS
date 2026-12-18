-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TiltedIsing.Impl.RG.Elementary
import Mathlib.Tactic

/-! # Propagating a winding insertion through dyadic scales

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A missing Taylor gain can amplify a step by a
fixed power of two. The earlier finite-size reserve absorbs that cost.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A norm recursion with amplification (2^b) and a finite-size
insertion at each shell retains a root-scale finite-size factor. The
constant is uniform over all stopping points with `N sⱼ ≥ a`. -/
theorem finiteVolumeWinding_history_le_of_step
    (a b c c' : ℝ) (ha : 0 < a) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, ∀ (x e : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ j, x (j + 1) * Real.exp (Real.log 2) = x j) →
      e 0 ≤ B * Real.exp (-c * Real.sqrt (x 0)) →
      (∀ j, e (j + 1) ≤ Real.exp (b * Real.log 2) * e j +
        B * Real.exp (-c * Real.sqrt (x (j + 1)))) →
      ∀ j, a ≤ x j → e j ≤ B * C * Real.exp (-c' * Real.sqrt (x j)) := by
  obtain ⟨C, hC⟩ := eq_winding_pays_relevance a b c c' ha hc' hcc'
  refine ⟨C, ?_⟩
  intro x e B hB hx hzero hstep j hj
  let w := fun (y : ℝ) (l : ℕ) =>
    Real.exp (b * (l : ℝ) * Real.log 2) *
      Real.exp (-c * Real.sqrt (y * Real.exp ((l : ℝ) * Real.log 2)))
  have hterm (k l : ℕ) :
      w (x (k + 1)) (l + 1) = Real.exp (b * Real.log 2) * w (x k) l := by
    have hpow : x (k + 1) * Real.exp (((l + 1 : ℕ) : ℝ) * Real.log 2) =
        x k * Real.exp ((l : ℝ) * Real.log 2) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm
        (Real.exp ((l : ℝ) * Real.log 2)), ← mul_assoc, hx k]
    have hexp : b * ((l + 1 : ℕ) : ℝ) * Real.log 2 =
        b * Real.log 2 + b * (l : ℝ) * Real.log 2 := by push_cast; ring
    simp only [w, hpow, hexp, Real.exp_add]
    ring
  have hsum (k : ℕ) : e k ≤ B * ∑ l ∈ Finset.range (k + 1), w (x k) l := by
    induction k with
    | zero => simpa [w] using hzero
    | succ k ih =>
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun l _ => hterm k l),
        ← Finset.mul_sum]
      calc
        _ ≤ Real.exp (b * Real.log 2) * e k +
            B * Real.exp (-c * Real.sqrt (x (k + 1))) := hstep k
        _ ≤ Real.exp (b * Real.log 2) * (B * ∑ l ∈ Finset.range (k + 1), w (x k) l) +
            B * Real.exp (-c * Real.sqrt (x (k + 1))) :=
          add_le_add_left (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le) _
        _ = _ := by
          have hw : w (x (k + 1)) 0 = Real.exp (-c * Real.sqrt (x (k + 1))) := by simp [w]
          rw [hw]
          ring
  exact (hsum j).trans
    ((mul_le_mul_of_nonneg_left (hC (x j) hj j) hB).trans_eq (by ring))

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDegreeReserve
import Mathlib.Tactic

/-! # One summation for the short and long lifted contributions

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. On short lifts the marked line and cofactor counts
spend a degree reserve. On long lifts the weighted tree length pays
for both signed contributions. The estimates below take the same
majorant for the two parts before summing the field degrees.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Sum a single envelope for the short- and long-lift parts of a
signed defect. The index may include all arities, field degrees,
and relative positions. The short estimate is stated before the
mark count is absorbed, and the long estimate before its spatial
reserve is extracted. -/
theorem finiteVolumeBBF_defect_tsum_le_of_liftEnvelope
    {E I : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (short : I → Prop) (torus bulk : I → E)
    (degree lines residual : I → ℕ) (length envelope : I → ℝ)
    (K c N s B : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hdegree : ∀ i, lines i + residual i ≤ degree i)
    (hsum : Summable envelope) (henv : ∀ i, 0 ≤ envelope i)
    (hB : (∑' i, envelope i) ≤ B)
    (ht : Summable torus) (hp : Summable bulk)
    (hshort : ∀ i, short i →
      ‖torus i - bulk i‖ ≤ (K * Real.exp (-c * Real.sqrt (N * s))) *
        (((lines i : ℝ) + (residual i : ℝ) ^ 2) * (4 / 5 : ℝ) ^ degree i) * envelope i)
    (hlength : ∀ i, ¬ short i → Real.sqrt (N * s) ≤ length i)
    (hlong : ∀ i, ¬ short i →
      Real.exp (c * length i) * (‖torus i‖ + ‖bulk i‖) ≤ envelope i) :
    let C := max (250 * K) 1 * Real.exp (-c * Real.sqrt (N * s))
    Summable (fun i => ‖torus i - bulk i‖) ∧
      (∑' i, ‖torus i - bulk i‖) ≤ C * B ∧
      ‖(∑' i, torus i) - (∑' i, bulk i)‖ ≤ C * B := by
  classical
  intro C
  let w := Real.exp (-c * Real.sqrt (N * s))
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hterm (i : I) : ‖torus i - bulk i‖ ≤ C * envelope i := by
    by_cases hi : short i
    · refine (hshort i hi).trans (mul_le_mul_of_nonneg_right ?_ (henv i))
      calc
        _ ≤ (K * w) * 250 :=
          mul_le_mul_of_nonneg_left (jetPropagatorMark_degreeReserve _ _ _ (hdegree i))
            (mul_nonneg hK (Real.exp_pos _).le)
        _ = 250 * K * w := by ring
        _ ≤ C := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have hw : 1 ≤ w * Real.exp (c * length i) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left (hlength i hi) hc]
      calc
        ‖torus i - bulk i‖ ≤ ‖torus i‖ + ‖bulk i‖ := norm_sub_le _ _
        _ ≤ (w * Real.exp (c * length i)) * (‖torus i‖ + ‖bulk i‖) :=
          le_mul_of_one_le_left (by positivity) hw
        _ ≤ w * envelope i := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hlong i hi) (Real.exp_pos _).le
        _ ≤ C * envelope i := mul_le_mul_of_nonneg_right
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_right (250 * K) 1) (Real.exp_pos _).le)
          (henv i)
  have hmajor := hsum.mul_left C
  have habs := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have hbound : (∑' i, ‖torus i - bulk i‖) ≤ C * B := by
    calc
      _ ≤ ∑' i, C * envelope i := habs.tsum_le_tsum hterm hmajor
      _ = C * ∑' i, envelope i := tsum_mul_left
      _ ≤ C * B := mul_le_mul_of_nonneg_left hB hC
  refine ⟨habs, hbound, ?_⟩
  rw [← ht.tsum_sub hp]
  exact (norm_tsum_le_tsum_norm habs).trans hbound

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedWindingBudget
import TiltedIsing.Impl.RG.ReferencePlanarStoppingMemory

/-! # Cumulative defects forced by winding through the joint stop -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- With the stretched-exponential seed and shell winding prices,
the cumulative defect is linear in the coupling through the joint stop.
The one-step amplification may be any fixed finite nonnegative number.
Each transition used by the sum ends inside the stopped prefix. -/
theorem finiteWindow_sum_defect_le_of_windingRecurrence
    (q c : ℝ) (hq : 0 ≤ q) (hc : 0 < c) :
    ∃ C > 0, ∀ (w : Window) (H : ℕ) (hH : H ≤ jointStop w)
      (A : ℝ) (hA : 0 ≤ A) (g : ℝ) (u : ℕ → ℝ≥0∞),
      let T := packet7InitialRadius w.D/2*w.L
      let x (j : ℕ) := ((2 : ℝ)^j)⁻¹*T
      u 0 ≤ ENNReal.ofReal (A * |g| * Real.exp (-c * Real.sqrt T)) →
      (∀ j, j+1 < H → u (j+1) ≤ ENNReal.ofReal q*u j +
        ENNReal.ofReal (A * |g| * Real.exp (-c * Real.sqrt (x j)))) →
      (∑ j ∈ Finset.range H, u j) ≤ ENNReal.ofReal (C*A * |g|) := by
  obtain ⟨B,hB,hMemory⟩ := referencePlanar_p115_stoppingMemory_of_recurrence q c 16
    hq hc (by norm_num)
  let K := 2*B/(4*(c/2)^2)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro w H hH A hA g u T x hSeed hStep
  let F := A * |g|
  have hF : 0 ≤ F := mul_nonneg hA (abs_nonneg g)
  have hScale (j k : ℕ) (hk : k ≤ j) : x (j-k) = 2^k*x j := by
    have hp : (2 : ℝ)^j = 2^(j-k)*2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    dsimp only [x]
    rw [hp]
    field_simp
  have hxStep (j : ℕ) : x (j+1) ≤ x j := by
    suffices hs : x j = 2*x (j+1) by
      rw [hs]
      exact le_mul_of_one_le_left (by dsimp [x,T]; positivity [w.pos,packet7InitialRadius_half_pos w.D])
        (by norm_num)
    simpa only [Nat.add_sub_cancel, pow_one] using hScale (j+1) 1 (by omega)
  have hu (j : ℕ) (hj : j < H) :
      u j ≤ ENNReal.ofReal ((F+F)*B*Real.exp (-(c/2)*Real.sqrt (x j))) := by
    have hSide : 16 ≤ x j := finiteWindow_preStop_scaledSide_ge w (hj.trans_le hH)
    let D (k : ℕ) := u (j-k)
    have hFirst : D j ≤ ENNReal.ofReal (F*Real.exp (-c*Real.sqrt (2^j*x j))) := by
      rw [← hScale j j le_rfl]
      simpa only [D, Nat.sub_self, x, pow_zero, inv_one, one_mul, F] using hSeed
    have hNext (k : ℕ) (hk : k < j) :
        D k ≤ ENNReal.ofReal q*D (k+1) +
          ENNReal.ofReal (F*Real.exp (-c*Real.sqrt (2^k*x j))) := by
      have he : j-(k+1)+1 = j-k := by omega
      have h := hStep (j-(k+1)) (by omega)
      rw [he] at h
      refine h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      apply mul_le_mul_of_nonneg_left _ hF
      apply Real.exp_le_exp.mpr
      rw [← hScale j k hk.le, ← he]
      exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (hxStep _)) (neg_nonpos.mpr hc.le)
    simpa only [D,Nat.sub_zero] using hMemory (x j) F F hSide hF hF j D hFirst hNext
  refine (Finset.sum_le_sum fun j hj => hu j (Finset.mem_range.mp hj)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hW : (∑ j ∈ Finset.range H, Real.exp (-(c/2)*Real.sqrt (x j))) ≤
      1/(4*(c/2)^2) := finiteWindow_sum_windingFactor_le w H hH (half_pos hc) le_rfl
  calc
    _ = ((F+F)*B)*(∑ j ∈ Finset.range H, Real.exp (-(c/2)*Real.sqrt (x j))) :=
      (Finset.mul_sum ..).symm
    _ ≤ ((F+F)*B)*(1/(4*(c/2)^2)) := mul_le_mul_of_nonneg_left hW (by positivity)
    _ = _ := by dsimp only [F,K]; ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

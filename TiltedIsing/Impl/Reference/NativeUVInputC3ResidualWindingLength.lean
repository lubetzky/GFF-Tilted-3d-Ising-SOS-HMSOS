-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3SingleShellResidualWinding
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights

/-! # Charging native residual winding to planar block and line lengths -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The native residual replacement gains a stretched exponential in
the side, with a reserve proportional to the square roots of the
incoming block diameters and selected line lengths. -/
theorem nativeUVC3SingleShellResidualIntegral_sub_plane_le_length
    (cmax : ℝ) (hcmax : 0 < cmax) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ c ≤ cmax ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (h M : ℕ), h+1 ≤ M →
      ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
        (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (z : Fin (q+q+n) → ℝ × ℝ) (χ ψ : Fin q → Bool),
      let S := H.1.val
      let m := q-S.toList.length
      let x (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
      let y (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
      let T := nativeUVC3OccurrenceCovarianceOn L hL h ((h+1 : ℕ) : ℤ) M χ ψ x y
      let P := referenceUV_bandOccurrenceCovariance (fun ω u =>
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((h+1 : ℕ) : ℤ) ω) (-u)) χ ψ x y
      let J (D : Matrix (Fin q) (Fin q) ℂ) := ∫ t in
        Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S a.blackVertex a.whiteVertex D t H.2.val).det
      let len := (∑ v, √(Metric.diam (Set.range (fun i => z ((a.words v).get i))))) +
        ∑ k : Fin S.toList.length, √(dist
          (x (jetKernelOneStepHistoryBlackEmbedding H.2.val k))
          (y (jetKernelOneStepHistoryWhiteEmbedding H.2.val k)))
      ‖J P - J T‖ ≤ (10800 * (2 : ℝ)^(h+1))^m *
        (B * Real.exp (-c * √(L/4)) * Real.exp (c * len)) := by
  obtain ⟨C, c₀, hC, hc₀, HR⟩ := nativeUVC3SingleShellResidualIntegral_sub_plane_le
  let c := min c₀ cmax
  have hc : 0 < c := lt_min hc₀ hcmax
  let B : ℝ := max 2 C
  refine ⟨B, c, zero_lt_two.trans_le (le_max_left _ _), hc, min_le_right _ _, ?_⟩
  intro L hL hside h M hM r q n a H z χ ψ S m x y T P J len
  obtain ⟨ht, hp, hclose⟩ := HR L hL hside h M hM
    S a.blackVertex a.whiteVertex H.1.property H.2.val χ ψ x y
  let Γ : ℝ := 2700 * (2 : ℝ)^(h+1)
  have hΓ : 1 ≤ Γ := by
    have hg : 1 ≤ (2 : ℝ)^(h+1) := one_le_pow₀ (by norm_num)
    unfold Γ
    linarith
  have hm : (m : ℝ)^2 ≤ (4 : ℝ)^m := by
    have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul m
    have h' : m^2 ≤ 2^(2*m) := by omega
    have h'' : (m : ℝ)^2 ≤ (2 : ℝ)^(2*m) := by exact_mod_cast h'
    simpa only [pow_mul, show (2 : ℝ)^2 = 4 by norm_num] using h''
  have hgrow : Γ^m * (4 : ℝ)^m = (10800 * (2 : ℝ)^(h+1))^m := by
    rw [← mul_pow]
    congr 1
    unfold Γ
    ring
  have hlen : 0 ≤ len := by unfold len; positivity
  have h_exp : Real.exp (-c₀ * √L) ≤ Real.exp (-c * √(L/4)) := by
    apply Real.exp_le_exp.mpr
    have hSQ : √(L/4) ≤ √L := Real.sqrt_le_sqrt (by linarith)
    have hh := mul_le_mul (min_le_left c₀ cmax) hSQ (Real.sqrt_nonneg _) hc₀.le
    linarith
  by_cases hs : len < √(L/4)
  · have hd (i k : Fin m) :
        ‖x (contractionResidualBlack H.2.val i) - y (contractionResidualWhite H.2.val k)‖ ≤ L/4 := by
      by_contra! hfar
      have hh := jetBBF_metric_winding_charge a H 0 z 1 (L/4) (by norm_num)
        (Fin.castAdd n (Fin.castAdd q (contractionResidualBlack H.2.val i)))
        (Fin.castAdd n (Fin.natAdd q (contractionResidualWhite H.2.val k)))
        (by rw [dist_eq_norm]; exact hfar.le)
      exact (not_le_of_gt hs) (by simpa only [one_mul, len, x, y, S] using hh)
    have hCΓ : C * Real.exp (-c₀ * √L) / Γ ≤ B * Real.exp (-c * √(L/4)) :=
      (div_le_self (by positivity) hΓ).trans
        (mul_le_mul (le_max_right _ _) h_exp (Real.exp_nonneg _) (hC.le.trans (le_max_right _ _)))
    calc
      _ ≤ Γ^m * ((m : ℝ)^2 * (C * Real.exp (-c₀ * √L) / Γ)) := hclose hd
      _ ≤ Γ^m * ((4 : ℝ)^m * (B * Real.exp (-c * √(L/4)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hm hCΓ (by positivity) (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, hgrow]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hc.le hlen))) (by positivity)
  · have hdef : ‖J P - J T‖ ≤ Γ^m * 2 := by
      calc
        _ ≤ ‖J P‖ + ‖J T‖ := norm_sub_le _ _
        _ ≤ Γ^m + Γ^m := add_le_add hp ht
        _ = _ := by ring
    have hb : 2 ≤ B * Real.exp (-c * √(L/4)) * Real.exp (c * len) := by
      rw [mul_assoc, ← Real.exp_add]
      refine (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) ?_)
      apply Real.one_le_exp
      have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hs) hc.le
      linarith
    calc
      _ ≤ Γ^m * 2 := hdef
      _ ≤ (Γ^m * (4 : ℝ)^m) * (B * Real.exp (-c * √(L/4)) * Real.exp (c * len)) :=
        mul_le_mul (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) hb
          (by norm_num) (by positivity)
      _ = _ := by rw [hgrow]

end TiltedIsing.Impl.Reference

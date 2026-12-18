-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSelectedPlane
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The central band difference has a finite-size gain with explicit
spatial decay, uniformly in the upper cutoff and transported dilation. -/
theorem nativeUVC3TopSpatialBand_sub_plane_le :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧
    ∀ (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h M : ℕ)
      (ω : Bool) (x : ℝ × ℝ),
      1 ≤ L → h ≤ M → ‖x‖ ≤ L/4 →
      ‖nativeUVC3TopSpatialBand L hL t h M ω x - nativeUVC3TopPlaneBand t h M ω x‖ ≤
        B * Real.exp (-d * √L) * Real.exp (-d * √‖x‖) := by
  obtain ⟨A₀, a₀, hA₀, ha₀, H₀⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  obtain ⟨A₁, a₁, hA₁, ha₁, H₁⟩ := nativeUVC3TopShellPropagator_inverse_fourier_decay false
  obtain ⟨A₂, a₂, hA₂, ha₂, H₂⟩ := nativeUVC3TopShellPropagator_inverse_fourier_decay true
  let A := max A₀ (max A₁ A₂)
  let a := min a₀ (min a₁ a₂)
  have hA : 0 < A := hA₀.trans_le (le_max_left ..)
  have ha : 0 < a := lt_min ha₀ (lt_min ha₁ ha₂)
  obtain ⟨C, d, hC, hd, htail⟩ := referenceTorus_image_tail_bound
    (E := ℝ × ℝ) a (1/2) 1 ha (by norm_num) (by norm_num)
  let B := C*A*(24/(d/2)^4)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2*B, d/4, by positivity, by positivity, ?_⟩
  intro L hL t h M ω x hL₁ hh hx
  let e := Real.exp (-(d/4) * √L) * Real.exp (-(d/4) * √‖x‖)
  let v (z : ℤ × ℤ) : ℝ × ℝ := (L*(z.1 : ℝ), L*(z.2 : ℝ))
  have hsign (z : ℤ × ℤ) : ‖referenceDensityTorusImageSign z‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  have hcompare {A' a' : ℝ} (hA' : 0 ≤ A') (hAA : A' ≤ A) (haa : a ≤ a')
      (k : ℕ) (f : (ℝ × ℝ) → ℂ)
      (H : ∀ y, ‖f y‖ ≤ A' * (2 : ℝ)^k *
        Real.exp (-a' * √((2 : ℝ)^k * momentumNorm y))) :
      ‖(∑' z, referenceDensityTorusImageSign z * f (-(x+v z))) - f (-x)‖ ≤
        (1/2 : ℝ)^k * (B*e) := by
    let s := (2 : ℝ)^k
    have hs : 0 < s := by dsimp [s]; positivity
    have hs₁ : 1 ≤ s := one_le_pow₀ (by norm_num)
    have hstop : 1 ≤ L*s := by nlinarith only [hL₁, hs₁, mul_nonneg (sub_nonneg.mpr hL₁) (sub_nonneg.mpr hs₁)]
    have hlocal : ‖x‖ ≤ (1/2 : ℝ)*L/2 := by linarith only [hx]
    have hf (y : ℝ × ℝ) : ‖f (-y)‖ ≤ A*s*Real.exp (-a*√(s*‖y‖)) := by
      refine (H (-y)).trans ?_
      have hy : ‖y‖ ≤ momentumNorm (-y) := by simpa only [norm_neg] using momentumProductNorm_le (-y)
      have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy hs.le)
      have hexp : Real.exp (-a' * √(s*momentumNorm (-y))) ≤ Real.exp (-a*√(s*‖y‖)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_left hroot (ha.le.trans haa),
          mul_le_mul_of_nonneg_right haa (Real.sqrt_nonneg (s*‖y‖))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hAA hs.le) hexp (by positivity) (by positivity)
    obtain ⟨hsum, hbd⟩ := htail v L s (A*s) hL hs (by positivity) hstop
      (squarePeriod_spacing L hL.le) x hlocal referenceDensityTorusImageSign (fun y => f (-y)) hsign hf
    let F (z : ℤ × ℤ) := referenceDensityTorusImageSign z * f (-(x+v z))
    have hz : F 0 = f (-x) := by
      simp [F, v, referenceDensityTorusImageSign, show ((0,0) : ℝ × ℝ) = 0 by rfl]
    change ‖(∑' z, F z) - f (-x)‖ ≤ _
    rw [← hz, imageSeries_sub_zero_eq F hsum]
    refine hbd.trans ?_
    let y := (d/2)*√s
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hsroot : √s ≤ √(s*L) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hs.le hL₁)
    have hLroot : √L ≤ √(s*L) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hL.le hs₁)
    have hxroot : √‖x‖ ≤ √(s*L) :=
      (Real.sqrt_le_sqrt (by linarith only [hx, hL.le])).trans hLroot
    have hexp : Real.exp (-d * √(s*L)) ≤ Real.exp (-y)*e := by
      dsimp only [e, y]
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hsroot hd.le,
          mul_le_mul_of_nonneg_left hLroot hd.le, mul_le_mul_of_nonneg_left hxroot hd.le])
    have hy4 : (d/2)^4 * s^2 = y^4 := by
      dsimp only [y]
      rw [mul_pow, show (√s)^4 = s^2 by
        rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hs.le]]
    have hpoly : s^2 * Real.exp (-y) ≤ 24/(d/2)^4 := by
      have h := Real.pow_div_factorial_le_exp y hy 4
      norm_num at h
      have he' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-y))
      rw [mul_comm (Real.exp y), ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← hy4] at he'
      apply (le_div_iff₀ (by positivity : 0 < (d/2)^4)).mpr
      nlinarith only [he']
    have hgeom : (1/2 : ℝ)^k = s⁻¹ := by
      dsimp only [s]
      rw [one_div, inv_pow]
    rw [hgeom]
    calc
      _ ≤ C*(A*s)*(Real.exp (-y)*e) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = s⁻¹ * (C*A*(s^2*Real.exp (-y))*e) := by field_simp
      _ ≤ s⁻¹*(B*e) := by
        dsimp only [B]
        gcongr
  have hInterior (n : ℕ) :
      ‖nativeUVC3FiniteShellKernel L hL M ((M-n : ℕ) : ℤ) ω x -
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((M-n : ℕ) : ℤ) ω) (-x)‖ ≤
        (1/2 : ℝ)^(M-n) * (B*e) := by
    rw [nativeUVC3FiniteShell_eq_reflected_image _ _ _ _ (by exact_mod_cast Nat.sub_le M n)]
    exact hcompare hA₀.le (le_max_left ..) (min_le_left ..) (M-n) _
      (fun y => by simpa only [zpow_natCast] using H₀ ((M-n : ℕ) : ℤ) ω y)
  have hTop :
      ‖nativeUVC3TopShellKernel L hL t M ω x -
        shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M ω) (-x)‖ ≤
        (1/2 : ℝ)^M * (B*e) := by
    rw [nativeUVC3TopShell_eq_reflected_image]
    cases ω
    · exact hcompare hA₁.le ((le_max_left ..).trans (le_max_right ..))
        ((min_le_right ..).trans (min_le_left ..)) M _ (H₁ t M)
    · exact hcompare hA₂.le ((le_max_right ..).trans (le_max_right ..))
        ((min_le_right ..).trans (min_le_right ..)) M _ (H₂ t M)
  have hBand (n : ℕ) (hn : n ≤ M-h) :
      nativeUVC3SpatialBand L hL ((M-n : ℕ) : ℤ) M ω x =
        ∑ j ∈ Finset.range n, nativeUVC3FiniteShellKernel L hL M ((M-j : ℕ) : ℤ) ω x := by
    induction n with
    | zero => simp [nativeUVC3SpatialBand, nativeUVC3BandMultiplier]
    | succ n ih =>
        have he : ((M-(n+1) : ℕ) : ℤ) = ((M-n : ℕ) : ℤ)-1 := by omega
        rw [he, nativeUVC3SpatialBand_step, ih (by omega), Finset.sum_range_succ]
  unfold nativeUVC3TopPlaneBand
  rw [nativeUVC3TopSpatialBand_eq_add _ _ t h M (by exact_mod_cast hh),
    ← show M-(M-h) = h from Nat.sub_sub_self hh, hBand (M-h) le_rfl]
  simp only [Nat.sub_sub_self hh]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hcoeff : (∑ n ∈ Finset.range (M-h), (1/2 : ℝ)^(M-n)) + (1/2 : ℝ)^M ≤ 2 := by
    have hm : M-h ≤ M := Nat.sub_le _ _
    have hsum : (∑ n ∈ Finset.range (M-h), (1/2 : ℝ)^(M-n)) ≤
        ∑ n ∈ Finset.range M, (1/2 : ℝ)^(M-n) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (fun _ _ _ => by positivity)
    have htop : (1/2 : ℝ)^M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (add_le_add hsum htop).trans ?_
    calc
      _ = ∑ n ∈ Finset.range (M+1), (1/2 : ℝ)^(M-n) := by
        rw [Finset.sum_range_succ]
        simp
      _ = ∑ n ∈ Finset.range (M+1), (1/2 : ℝ)^n := by
        rw [← Finset.sum_range_reflect (fun n => (1/2 : ℝ)^n) (M+1)]
        simp only [Nat.add_sub_cancel]
      _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]
        norm_num
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (M+1)]
  calc
    _ ≤ (∑ n ∈ Finset.range (M-h), (1/2 : ℝ)^(M-n) * (B*e)) + (1/2 : ℝ)^M * (B*e) :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hInterior n)) hTop)
    _ ≤ 2*(B*e) := by
      rw [← Finset.sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right hcoeff (by dsimp only [e]; positivity)
    _ = _ := by dsimp only [e]; ring

end TiltedIsing.Impl.Reference

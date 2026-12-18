-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem reflectedShell_close (a : ℝ) (ha : 0 < a) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ (L s A : ℝ), 0 < L → 0 < s → 1 ≤ L*s → 0 ≤ A →
    ∀ (x : ℝ × ℝ), ‖x‖ ≤ L/4 →
    ∀ (f : (ℝ × ℝ) → ℂ),
      (∀ u, ‖f u‖ ≤ A*Real.exp (-a*√(s*momentumNorm u))) →
      ‖(∑' z : ℤ × ℤ, referenceDensityTorusImageSign z *
          f (-(x+(L*(z.1 : ℝ), L*(z.2 : ℝ))))) - f (-x)‖ ≤
        C*A*Real.exp (-d*√(s*L))*Real.exp (-(a/2)*√(s*‖x‖)) := by
  obtain ⟨C,d,hC,hd,H⟩ := referenceTorus_image_tail_bound (E := ℝ × ℝ)
    (a/2) (1/2) 1 (by positivity) (by norm_num) (by norm_num)
  refine ⟨C,d,hC,hd,?_⟩
  intro L s A hL hs hside hA x hx f hf
  let v (z : ℤ × ℤ) := (L*(z.1 : ℝ), L*(z.2 : ℝ))
  let e := Real.exp (-(a/2)*√(s*‖x‖))
  let g (u : ℝ × ℝ) := if ‖x‖ ≤ ‖u‖ then f (-u) else 0
  have hsign (z : ℤ × ℤ) : ‖referenceDensityTorusImageSign z‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  have hg (u : ℝ × ℝ) : ‖g u‖ ≤ (A*e)*Real.exp (-(a/2)*√(s*‖u‖)) := by
    dsimp only [g]
    split_ifs with hu
    · refine (hf (-u)).trans ?_
      have hnorm : ‖u‖ ≤ momentumNorm (-u) := by
        simpa only [norm_neg] using momentumProductNorm_le (-u)
      have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hu.trans hnorm) hs.le)
      have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm hs.le)
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left h₁ ha.le,
          mul_le_mul_of_nonneg_left h₂ ha.le])) hA
    · simp only [norm_zero]
      exact mul_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (Real.exp_nonneg _)
  obtain ⟨hsum,hbound⟩ := H v L s (A*e) hL hs (mul_nonneg hA (Real.exp_nonneg _)) hside
    (squarePeriod_spacing L hL.le) x (by linarith only [hx]) referenceDensityTorusImageSign g hsign hg
  let F (z : ℤ × ℤ) := referenceDensityTorusImageSign z * f (-(x+v z))
  have heq (z : {z : ℤ × ℤ // z ≠ 0}) :
      referenceDensityTorusImageSign z * g (x+v z) = F z := by
    have hnorm : 1 ≤ momentumNorm ((z.val.1 : ℝ), (z.val.2 : ℝ)) := by
      have hc : z.val.1 ≠ 0 ∨ z.val.2 ≠ 0 := by
        by_contra! hz
        exact z.property (Prod.ext hz.1 hz.2)
      apply Real.le_sqrt_of_sq_le
      rcases hc with hz | hz
      · have h : (1 : ℝ) ≤ |(z.val.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith [sq_abs (z.val.1 : ℝ)]
      · have h : (1 : ℝ) ≤ |(z.val.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hz
        nlinarith [sq_abs (z.val.2 : ℝ)]
    have hlower : L/2 ≤ ‖v z‖ := by
      calc
        _ = (1/2 : ℝ)*L*1 := by ring
        _ ≤ (1/2 : ℝ)*L*momentumNorm (z.val.1, z.val.2) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ ≤ _ := squarePeriod_spacing L hL.le z
    have htri : ‖v z‖ ≤ ‖x+v z‖+‖x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (x+v z) x
    have hgood : ‖x‖ ≤ ‖x+v z‖ := by linarith only [htri, hlower, hx]
    simp only [g, ite_eq_left hgood, F]
  simp_rw [heq] at hsum hbound
  have hz : F 0 = f (-x) := by
    simp [F, v, referenceDensityTorusImageSign,
      show ((0,0) : ℝ × ℝ) = 0 by rfl]
  change ‖(∑' z, F z)-f (-x)‖ ≤ _
  rw [← hz, imageSeries_sub_zero_eq F hsum]
  exact hbound.trans_eq (by dsimp only [e]; ring)

/-- The native interior and transported partial top shell differences
retain their own dyadic scale in both spatial gains. -/
theorem nativeUVC3Shell_sub_plane_scaled_le :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (t : NativeUVC3TopDilation) (M k : ℕ), k ≤ M →
      ∀ (ω : Bool) (x : ℝ × ℝ), ‖x‖ ≤ L/4 →
      let mass (j : ℕ) := C*(2 : ℝ)^j*Real.exp (-d*√((2 : ℝ)^j*L)) *
        Real.exp (-d*√((2 : ℝ)^j*‖x‖))
      ‖nativeUVC3FiniteShellKernel L hL M (k : ℤ) ω x -
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator (k : ℤ) ω) (-x)‖ ≤ mass k ∧
      ‖nativeUVC3TopShellKernel L hL t M ω x -
        shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M ω) (-x)‖ ≤ mass M := by
  obtain ⟨A₀,a₀,hA₀,ha₀,H₀⟩ := nativeUVC3ShellPropagator_inverse_fourier_decay
  obtain ⟨A₁,a₁,hA₁,ha₁,H₁⟩ := nativeUVC3TopShellPropagator_inverse_fourier_decay false
  obtain ⟨A₂,a₂,hA₂,ha₂,H₂⟩ := nativeUVC3TopShellPropagator_inverse_fourier_decay true
  let A := A₀+A₁+A₂
  let a := min a₀ (min a₁ a₂)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := lt_min ha₀ (lt_min ha₁ ha₂)
  obtain ⟨C,d,hC,hd,H⟩ := reflectedShell_close a ha
  let δ := min d (a/2)
  refine ⟨C*A,δ,by positivity,lt_min hd (by positivity),?_⟩
  intro L hL hL₁ t M k hk ω x hx mass
  have hcmp (n : ℕ) (A' a' : ℝ) (hA' : 0 ≤ A') (hAA : A' ≤ A) (haa : a ≤ a')
      (f : (ℝ × ℝ) → ℂ) (hf : ∀ u, ‖f u‖ ≤ A'*(2 : ℝ)^n *
        Real.exp (-a'*√((2 : ℝ)^n*momentumNorm u))) :
      ‖(∑' z : ℤ × ℤ, referenceDensityTorusImageSign z *
        f (-(x+(L*(z.1 : ℝ), L*(z.2 : ℝ))))) - f (-x)‖ ≤ mass n := by
    have hpow : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hf' (u : ℝ × ℝ) : ‖f u‖ ≤ A*(2 : ℝ)^n*Real.exp (-a*√((2 : ℝ)^n*momentumNorm u)) := by
      refine (hf u).trans ?_
      gcongr
    refine (H L ((2 : ℝ)^n) (A*(2 : ℝ)^n) hL (by positivity)
      (one_le_mul_of_one_le_of_one_le hL₁ hpow) (by positivity) x hx f hf').trans ?_
    dsimp only [mass]
    rw [← mul_assoc C A ((2 : ℝ)^n)]
    gcongr <;> first | exact min_le_left .. | exact min_le_right ..
  constructor
  · rw [nativeUVC3FiniteShell_eq_reflected_image _ _ _ _ (by exact_mod_cast hk)]
    exact hcmp k A₀ a₀ hA₀.le (by dsimp [A]; linarith) (min_le_left ..) _
      (fun u => by simpa only [zpow_natCast] using H₀ (k : ℤ) ω u)
  · rw [nativeUVC3TopShell_eq_reflected_image]
    cases ω
    · exact hcmp M A₁ a₁ hA₁.le (by dsimp [A]; linarith)
        ((min_le_right ..).trans (min_le_left ..)) _ (H₁ t M)
    · exact hcmp M A₂ a₂ hA₂.le (by dsimp [A]; linarith)
        ((min_le_right ..).trans (min_le_right ..)) _ (H₂ t M)

end TiltedIsing.Impl.Reference

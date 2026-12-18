-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import Mathlib.Tactic

/-! # Pointwise UV shell decay on the entire central cell -/

public section
namespace TiltedIsing.Impl.RG

/-- For a central displacement each image is at least as far from zero
as the central displacement, and at least half the length of its period.
This permits separate reserves for spatial decay and image summation. -/
private theorem referenceUV_central_image_distances (L : ℝ) (hL : 0 < L)
    (x : ℝ × ℝ) (hx : ‖x‖ ≤ L / 2) (k : ℤ × ℤ) :
    ‖x‖ ≤ ‖x + (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ ∧
    (L / 4) * momentumNorm (k.1, k.2) ≤ ‖x + (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ := by
  let y : ℝ × ℝ := (k.1, k.2)
  let v : ℝ × ℝ := (L * (k.1 : ℝ), L * (k.2 : ℝ))
  have hv : v = L • y := rfl
  have hnormV : ‖v‖ = L * ‖y‖ := by rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  have hdim : momentumNorm y ≤ 2 * ‖y‖ := by
    have hs : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact (momentumNorm_le_sqrt_two_mul_productNorm y).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg y))
  have htriangle : ‖v‖ ≤ ‖x + v‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + v) x
  by_cases hk : k = 0
  · subst k
    simp [momentumNorm, show ((0, 0) : ℝ × ℝ) = 0 by rfl]
  have hy : 1 ≤ ‖y‖ := by
    have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra! h
      exact hk (Prod.ext h.1 h.2)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases hne with h | h
    · apply le_max_of_le_left
      change (1 : ℝ) ≤ |(k.1 : ℝ)|
      exact_mod_cast Int.one_le_abs h
    · apply le_max_of_le_right
      change (1 : ℝ) ≤ |(k.2 : ℝ)|
      exact_mod_cast Int.one_le_abs h
  have hL' : L ≤ ‖v‖ := by rw [hnormV]; exact le_mul_of_one_le_right hL.le hy
  have hd : L * momentumNorm y ≤ 2 * ‖v‖ := by
    rw [hnormV]
    nlinarith [mul_le_mul_of_nonneg_left hdim hL.le]
  change ‖x‖ ≤ ‖x + v‖ ∧ L / 4 * momentumNorm y ≤ ‖x + v‖
  constructor <;> linarith

/-- The first, pointwise clause (P) for the physical finite
Fourier shell, including central displacements out to (L/2). -/
theorem referenceUV_finiteShell_decay (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ),
        h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → ‖x‖ ≤ L / 2 →
        ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-a * Real.sqrt ((2 : ℝ) ^ h * ‖x‖)) := by
  obtain ⟨C, a, hC, ha, hplanar⟩ := referenceDensityShellProfilePropagator_inverse_fourier_decay
  let σ : ℝ := cstar / 4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum (a / 2) σ (by positivity) hσ
  obtain ⟨hg, hmass⟩ := hsum σ hσ le_rfl
  refine ⟨C * (K / σ ^ 2), a / 2, by positivity, by positivity, ?_⟩
  intro L hL N h chirality x hh hstop hx
  rw [referenceTorus_finiteShell_eq_reflected_image L hL N h hh chirality]
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 0 < s := by dsimp [s]; positivity
  let e := Real.exp (-(a / 2) * Real.sqrt (s * ‖x‖))
  let g := fun z : ℤ × ℤ =>
    Real.exp (-(a / 2) * Real.sqrt (σ * momentumNorm (z.1, z.2)))
  let F := fun z : ℤ × ℤ => referenceDensityTorusImageSign z *
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
      (-(x + (L * (z.1 : ℝ), L * (z.2 : ℝ))))
  have hdom (z : ℤ × ℤ) : ‖F z‖ ≤ (C * s * e) * g z := by
    let u := x + (L * (z.1 : ℝ), L * (z.2 : ℝ))
    obtain ⟨hmin, himage⟩ := referenceUV_central_image_distances L hL x hx z
    have hnorm : ‖u‖ ≤ momentumNorm (-u) := by simpa using momentumProductNorm_le (-u)
    have hα : Real.sqrt (s * ‖x‖) ≤ Real.sqrt (s * momentumNorm (-u)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hmin.trans hnorm) hs.le)
    have hβ : Real.sqrt (σ * momentumNorm (z.1, z.2)) ≤ Real.sqrt (s * momentumNorm (-u)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ((L * s) / 4) * momentumNorm (z.1, z.2) :=
          mul_le_mul_of_nonneg_right (by dsimp [σ, s]; linarith) (momentumNorm_nonneg _)
        _ = s * (L / 4 * momentumNorm (z.1, z.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (himage.trans hnorm) hs.le
    have hsign : ‖referenceDensityTorusImageSign z‖ = 1 := by
      unfold referenceDensityTorusImageSign
      split_ifs <;> simp
    change ‖referenceDensityTorusImageSign z *
      shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality) (-u)‖ ≤ _
    rw [norm_mul, hsign, one_mul, mul_assoc]
    refine (hplanar h chirality (-u)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [e, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hα' := mul_le_mul_of_nonneg_left hα ha.le
    have hβ' := mul_le_mul_of_nonneg_left hβ ha.le
    linarith only [hα', hβ']
  have hmajor := hg.mul_left (C * s * e)
  have habs : Summable (fun z => ‖F z‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  change ‖∑' z, F z‖ ≤ (C * (K / σ ^ 2)) * s * e
  calc
    _ ≤ ∑' z, ‖F z‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' z, (C * s * e) * g z := habs.tsum_le_tsum hdom hmajor
    _ = (C * s * e) * ∑' z, g z := tsum_mul_left
    _ ≤ (C * s * e) * (K / σ ^ 2) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG

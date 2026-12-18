/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the file LICENSE of the source repository.
Authors: The Tau Ceti contributors
Ported from https://github.com/TauCetiProject/TauCeti @ b31dc62b,
TauCeti/Analysis/Distribution/SchwartzSpace/Cutoff.lean (Apache-2.0);
adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public section

noncomputable section

open Filter Metric Set Topology
open scoped ContDiff SchwartzMap

namespace TiltedIsing.V2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- TauCeti's `SchwartzMap.pow_mul_norm_iteratedFDeriv_le_div`: outside a ball, use one more
power of decay. -/
private theorem pow_mul_norm_iteratedFDeriv_le_div (f : 𝓢(E, F)) (k j : ℕ)
    {R : ℝ} (hR : 0 < R) {x : E} (hx : R ≤ ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ ≤ SchwartzMap.seminorm ℝ (k + 1) j f / R := by
  rw [le_div_iff₀ hR]
  calc
    _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ j f x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ j f x‖ := by ring
    _ ≤ _ := SchwartzMap.le_seminorm ℝ (k + 1) j f x

/-- TauCeti's `SchwartzMap.seminorm_le_of_eq_smul_of_eq_zero`: bound the seminorms of a
product by the next decay weight when the multiplier vanishes inside a ball. -/
private theorem seminorm_le_of_eq_smul_of_eq_zero {h : E → ℝ} (hh : ContDiff ℝ ∞ h)
    {B : ℕ → ℝ} (hB : ∀ i x, ‖iteratedFDeriv ℝ i h x‖ ≤ B i) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ x, ‖x‖ < R → h x = 0) {f g : 𝓢(E, F)} (hg : ∀ x, g x = h x • f x)
    (k j : ℕ) :
    SchwartzMap.seminorm ℝ k j g ≤
      (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f) / R := by
  have hB0 (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  have hK : 0 ≤ (∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * B i * SchwartzMap.seminorm ℝ (k + 1) (j - i) f) :=
    Finset.sum_nonneg fun i _ ↦ by have := hB0 i; positivity
  refine SchwartzMap.seminorm_le_bound ℝ k j g (div_nonneg hK hR.le) fun x ↦ ?_
  rw [show (g : E → F) = fun x ↦ h x • f x from funext hg]
  rcases lt_or_ge ‖x‖ R with hx | hx
  · have hb : x ∈ ball (0 : E) R := by simpa [mem_ball, dist_zero_right] using hx
    have hz : (fun y ↦ h y • f y) =ᶠ[𝓝 x] (0 : E → F) := by
      filter_upwards [isOpen_ball.mem_nhds hb] with y hy
      simp only [h0 y (by simpa [mem_ball, dist_zero_right] using hy), zero_smul, Pi.zero_apply]
    rw [(hz.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero]
    exact div_nonneg hK hR.le
  · refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_smul_le hh (f.smooth ⊤) x
      (by exact_mod_cast le_top)) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      _ = ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖) *
          (‖x‖ ^ k * ‖iteratedFDeriv ℝ (j - i) f x‖) := by ring
      _ ≤ ((j.choose i : ℝ) * B i) * (SchwartzMap.seminorm ℝ (k + 1) (j - i) f / R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hB i x) (Nat.cast_nonneg _))
          (pow_mul_norm_iteratedFDeriv_le_div f k (j - i) hR hx) (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (hB0 i))
      _ = _ := by ring

/-- The derivative bound of TauCeti's `norm_iteratedFDeriv_one_sub_comp_inv_smul_le`
with bounds from the Schwartz seminorms of the fixed cutoff. -/
private theorem norm_iteratedFDeriv_dilated_sub_one_le (χ : 𝓢(E, ℝ)) {R : ℝ} (hR : 1 ≤ R)
    (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun y ↦ χ (R⁻¹ • y) - 1) x‖ ≤
      SchwartzMap.seminorm ℝ 0 i χ + 1 := by
  have hχ : ContDiff ℝ i (fun y ↦ χ (R⁻¹ • y)) :=
    (χ.smooth i).comp (contDiff_const_smul _)
  change ‖iteratedFDeriv ℝ i ((fun y ↦ χ (R⁻¹ • y)) - (fun _ ↦ (1 : ℝ))) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hχ.contDiffAt contDiff_const.contDiffAt,
    iteratedFDeriv_comp_const_smul _ (χ.smooth i)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_pow, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))).trans
        (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ i _)
  · rcases eq_or_ne i 0 with rfl | hi
    · simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne hi]

/-- TauCeti's `SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop`, for a fixed Schwartz cutoff
equal to one in the open unit ball. -/
private theorem tendsto_dilatedCutoff (χ : 𝓢(E, ℝ)) (hχ : ∀ x, ‖x‖ < 1 → χ x = 1)
    (f : 𝓢(E, F)) :
    Tendsto (fun R : ℝ ↦ SchwartzMap.smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f) atTop (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, j⟩ ε hε
  set C : ℝ := ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * (SchwartzMap.seminorm ℝ 0 i χ + 1) *
      SchwartzMap.seminorm ℝ (k + 1) (j - i) f
  have hlim : Tendsto (fun R : ℝ ↦ C / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds hε)] with R hR hsmall
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hχR : ContDiff ℝ ∞ (fun y ↦ χ (R⁻¹ • y)) :=
    (χ.smooth ⊤).comp (contDiff_const_smul _)
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine (seminorm_le_of_eq_smul_of_eq_zero (hχR.sub contDiff_const)
    (norm_iteratedFDeriv_dilated_sub_one_le χ hR) hR0 (fun x hx ↦ ?_) (fun x ↦ ?_) k j).trans_lt
      hsmall
  · have hx' : ‖R⁻¹ • x‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_lt_iff₀ hR0, mul_one]
      exact hx
    rw [hχ _ hx', sub_self]
  · have ht : (fun y ↦ χ (R⁻¹ • y)).HasTemperateGrowth :=
      χ.hasTemperateGrowth.comp (R⁻¹ • ContinuousLinearMap.id ℝ E).hasTemperateGrowth
    simp [SchwartzMap.smulLeftCLM_apply_apply ht, sub_smul]

/-- Compactly supported Schwartz functions are dense, by the dilated cutoffs of TauCeti's
`SchwartzMap.tendsto_smulLeftCLM_comp_inv_smul_atTop`. -/
theorem dense_compactSupportSchwartz [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  let b : ContDiffBump (0 : E) := ⟨2, 3, by norm_num, by norm_num⟩
  let χ : 𝓢(E, ℝ) := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hχ (x : E) (hx : ‖x‖ < 1) : χ x = 1 :=
    b.one_of_mem_closedBall (by
      have hx₂ : ‖x‖ ≤ 2 := hx.le.trans (by norm_num)
      simpa [b, mem_closedBall, dist_zero_right] using hx₂)
  refine mem_closure_of_tendsto (tendsto_dilatedCutoff χ hχ f) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hc : HasCompactSupport (fun y ↦ χ (R⁻¹ • y)) :=
    b.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')
  have ht := hc.hasTemperateGrowth ((χ.smooth ⊤).comp (contDiff_const_smul _))
  change HasCompactSupport (SchwartzMap.smulLeftCLM F (fun y ↦ χ (R⁻¹ • y)) f : E → F)
  rw [SchwartzMap.smulLeftCLM_apply ht]
  exact hc.smul_right (f' := f)

end TiltedIsing.V2

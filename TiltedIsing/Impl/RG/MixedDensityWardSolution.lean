-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MixedDensityWardCandidate
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenCycle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-! # Internal solution and Schwartz extension of the density Ward system -/

public section

open Filter Set
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- Eliminate the equal-chirality coefficient in (5.11). -/
theorem referenceMixedDensity_multiplier_of_wardSystem
    {D S mixed : Bool → ReferenceDensityGreenPlane → ℂ}
    {a : ReferenceDensityGreenPlane → ℂ} {c : ℂ}
    (hWard : ReferenceDensityWardSystem D S mixed a c)
    (chirality : Bool) (p : ReferenceDensityGreenPlane) (hp : p ≠ 0)
    (hD : D (!chirality) p ≠ 0) (ha : 1 - a p ^ 2 ≠ 0) :
    mixed chirality p = -(c * a p) / (1 - a p ^ 2) := by
  obtain ⟨hSame, hMixed⟩ := hWard chirality p hp
  apply (eq_div_iff ha).2
  apply mul_left_cancel₀ hD
  linear_combination a p * hSame + hMixed

private theorem one_sub_sq_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ^ 2 ≠ 0 := by
  intro heq
  have h := congrArg norm (sub_eq_zero.mp heq)
  rw [norm_one, norm_pow] at h
  nlinarith [norm_nonneg z]

/-- The solution of the mixed Ward system extends across zero as a
Schwartz multiplier whenever the rescaled potential is Schwartz and
has supremum norm strictly below one. -/
theorem referenceMixedDensity_schwartz_of_wardSystem
    {D S mixed : Bool → ReferenceDensityGreenPlane → ℂ}
    (a : SchwartzMap ReferenceDensityGreenPlane ℂ) (c : ℂ)
    (hWard : ReferenceDensityWardSystem D S mixed a c)
    (hD : ∀ chirality p, p ≠ 0 → D chirality p ≠ 0)
    {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (ha : ∀ p, ‖a p‖ ≤ r) :
    ∃ A : SchwartzMap ReferenceDensityGreenPlane ℂ,
      (∀ p, A p = -(c * a p) / (1 - a p ^ 2)) ∧
      (∀ chirality p, p ≠ 0 → mixed chirality p = A p) := by
  let t : Set ℂ := Metric.closedBall 0 r
  let f : ℂ → ℂ := fun z => (1 - z ^ 2)⁻¹
  have ht : UniqueDiffOn ℝ t := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) r)
    exact ⟨0, by simpa [t, interior_closedBall _ hr₀.ne'] using hr₀⟩
  have hf : ContDiffOn ℝ ∞ f t := by
    have hpoly : ContDiff ℝ ∞ (fun z : ℂ => 1 - z ^ 2) := by fun_prop
    apply hpoly.contDiffOn.inv
    intro z hz
    exact one_sub_sq_ne_zero_of_norm_lt_one
      ((mem_closedBall_zero_iff.mp hz).trans_lt hr₁)
  have hg : Function.HasTemperateGrowth (f ∘ (a : ReferenceDensityGreenPlane → ℂ)) := by
    apply Function.HasTemperateGrowth.comp' (t := t) _ ht hf _ a.hasTemperateGrowth
    · rintro _ ⟨p, rfl⟩
      exact mem_closedBall_zero_iff.mpr (ha p)
    · intro N
      have hb (n : ℕ) : ∃ C : ℝ, ∀ z ∈ t, ‖iteratedFDerivWithin ℝ n f t z‖ ≤ C :=
        (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
          (hf.continuousOn_iteratedFDerivWithin (by simp) ht)
      choose B hB using hb
      let C := ∑ n ∈ Finset.range (N + 1), max 0 (B n)
      refine ⟨0, C, by positivity, fun n hn z hz => ?_⟩
      simp only [pow_zero, mul_one]
      exact (hB n z hz).trans <| (le_max_right _ _).trans <|
        Finset.single_le_sum (fun i _ => le_max_left 0 (B i))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  refine ⟨(-c) • SchwartzMap.smulLeftCLM ℂ (f ∘ (a : ReferenceDensityGreenPlane → ℂ)) a,
    ?_, ?_⟩
  · intro p
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
    simp only [Function.comp_apply, f, smul_eq_mul, div_eq_mul_inv]
    ring
  · intro chirality p hp
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
      referenceMixedDensity_multiplier_of_wardSystem hWard chirality p hp (hD (!chirality) p hp)
        (one_sub_sq_ne_zero_of_norm_lt_one ((ha p).trans_lt hr₁))]
    simp only [Function.comp_apply, f, smul_eq_mul, div_eq_mul_inv]
    ring

/-- In the paper's native coordinates, the two real components of
the chiral symbol are independent. -/
theorem gmth17DensityDispersion_ne_zero (chirality : Bool)
    (p : ReferenceDensityGreenPlane) (hp : p ≠ 0) :
    gmth17DensityDispersion chirality p ≠ 0 := by
  intro h
  have hRe := congrArg Complex.re h
  have hIm := congrArg Complex.im h
  apply hp
  have h₀ : p 0 = 0 := by
    cases chirality <;>
      simp [gmth17DensityDispersion, Complex.mul_re, Complex.mul_im] at hRe hIm <;>
      linarith
  have h₁ : p 1 = 0 := by
    cases chirality <;>
      simp [gmth17DensityDispersion, Complex.mul_re, Complex.mul_im] at hRe hIm <;>
      linarith
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

/-- Apply the literal Ward-system candidate to a Schwartz potential
whose Fourier values have norm at most one. This includes the
normalized Gaussian choice in §5.7.2 [`sec:height-covariance`]. -/
theorem referenceMixedDensity_schwartz_of_GMTH17
    (coupling Z Z₁ : ℝ) (vHat : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (S mixed : Bool → ReferenceDensityGreenPlane → ℂ)
    (hWard : ReferenceDensityWardSystem gmth17DensityDispersion S mixed
      (fun p => ((-coupling / (8 * Real.pi) : ℝ) : ℂ) * vHat p)
      ((Z₁ ^ 2 / (8 * Real.pi * Z ^ 2) : ℝ) : ℂ))
    (hτ : |(-coupling / (8 * Real.pi) : ℝ)| < 1) (hv : ∀ p, ‖vHat p‖ ≤ 1) :
    let τ : ℂ := ((-coupling / (8 * Real.pi) : ℝ) : ℂ)
    let c : ℂ := ((Z₁ ^ 2 / (8 * Real.pi * Z ^ 2) : ℝ) : ℂ)
    ∃ A : SchwartzMap ReferenceDensityGreenPlane ℂ,
      (∀ p, A p = -(c * (τ * vHat p)) / (1 - (τ * vHat p) ^ 2)) ∧
      (∀ chirality p, p ≠ 0 → mixed chirality p = A p) := by
  intro τ c
  let a : SchwartzMap ReferenceDensityGreenPlane ℂ := τ • vHat
  let r : ℝ := (‖τ‖ + 1) / 2
  have hτ' : ‖τ‖ < 1 := by
    simpa only [τ, Complex.norm_real, Real.norm_eq_abs] using hτ
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have ha : ∀ p, ‖a p‖ ≤ r := by
    intro p
    change ‖τ * vHat p‖ ≤ r
    rw [norm_mul]
    calc
      _ ≤ ‖τ‖ * 1 := mul_le_mul_of_nonneg_left (hv p) (norm_nonneg _)
      _ ≤ _ := by dsimp [r]; linarith
  exact referenceMixedDensity_schwartz_of_wardSystem a c hWard
    gmth17DensityDispersion_ne_zero hr₀ hr₁ ha

/-- The inverse Fourier transform of the extended multiplier decays
faster than every inverse power in the normalized Fourier coordinates. -/
theorem referenceMixedDensity_inverseFourier_rapidDecay
    (A : SchwartzMap ReferenceDensityGreenPlane ℂ) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ x : ReferenceDensityGreenPlane,
      ‖x‖ ^ N * ‖(𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) x‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := (𝓕⁻ A).decay N 0
  refine ⟨C, hC, fun x => ?_⟩
  have hx := h x
  rw [norm_iteratedFDeriv_zero] at hx
  exact hx

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Curvature-quotient derivatives away from a simple zero -/

public section

namespace TiltedIsing.Impl.Transfer

/-- Directional bounds for `R/(Z L)` used in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
Here `f` is the curvature remainder divided by `Z`, `d` is the
distance to the zero, and `w` is the length of the direction. The
linear denominator is affine along the line and has modulus at
least `m*d` at the evaluation point. -/
theorem witnessLastMode_curvatureQuotient_jets_of_affine
    (f : ℝ → ℂ) (x : ℝ) (l₀ l₁ f₂ : ℂ) {m d w A B : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hw : 0 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ᶠ t in nhds x, DifferentiableAt ℝ f t)
    (hf₂ : HasDerivAt (deriv f) f₂ x)
    (h0 : ‖f x‖ ≤ A * d^2) (h1 : ‖deriv f x‖ ≤ A * d * w) (h2 : ‖f₂‖ ≤ A * w^2)
    (hl₀ : m * d ≤ ‖l₀‖) (hl₁ : ‖l₁‖ ≤ B * w) :
    let q := fun t : ℝ => f t / (l₀ + (t - x) • l₁)
    ‖q x‖ ≤ (A / m) * d ∧
      ‖deriv q x‖ ≤ (A / m + A * B / m^2) * w ∧
      ∃ v, HasDerivAt (deriv q) v x ∧
        ‖v‖ ≤ (A / m + 2 * A * B / m^2 + 2 * A * B^2 / m^3) * w^2 / d := by
  intro q
  let l : ℝ → ℂ := fun t => l₀ + (t - x) • l₁
  have hl (t : ℝ) : HasDerivAt l l₁ t := by
    simpa [l] using (((hasDerivAt_id' t).sub_const x).smul_const l₁).const_add l₀
  have hlx : l x = l₀ := by simp [l]
  have hne : l₀ ≠ 0 := norm_pos_iff.mp ((mul_pos hm hd).trans_le hl₀)
  have hinv : ‖l₀⁻¹‖ ≤ (m*d)⁻¹ := by rw [norm_inv]; exact inv_anti₀ (mul_pos hm hd) hl₀
  have qeq : q = f * l⁻¹ := by funext t; exact div_eq_mul_inv _ _
  have qderiv (t : ℝ) (ht : DifferentiableAt ℝ f t) (ht' : l t ≠ 0) :
      deriv q t = deriv f t * (l t)⁻¹ - f t * l₁ * (l t)⁻¹ ^ 2 := by
    rw [qeq, (ht.hasDerivAt.mul ((hl t).inv ht')).deriv]
    simp only [Pi.inv_apply, div_eq_mul_inv, inv_pow, neg_mul]
    ring
  have hqn : deriv q =ᶠ[nhds x] fun t =>
      deriv f t * (l t)⁻¹ - f t * l₁ * (l t)⁻¹ ^ 2 := by
    have hn : ∀ᶠ t in nhds x, l t ≠ 0 := by
      have hh : l x ≠ (0 : ℂ) := by rwa [hlx]
      exact (hl x).continuousAt.eventually_ne hh
    filter_upwards [hf, hn] with t ht ht'
    exact qderiv t ht ht'
  let v := f₂ * l₀⁻¹ - 2 * deriv f x * l₁ * l₀⁻¹ ^ 2 +
    2 * f x * l₁^2 * l₀⁻¹ ^ 3
  have hInv := (hl x).inv (show l x ≠ 0 by rwa [hlx])
  have hv : HasDerivAt (deriv q) v x := by
    apply HasDerivAt.congr_of_eventuallyEq _ hqn
    have hf' := hf.self_of_nhds.hasDerivAt
    have hh := (hf₂.mul hInv).sub ((hf'.mul (hasDerivAt_const x l₁)).mul (hInv.pow 2))
    convert hh using 1
    simp only [v, Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, hlx, div_eq_mul_inv, inv_pow]
    ring
  have hq₀ : ‖f x * l₀⁻¹‖ ≤ A * d^2 * (m*d)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul h0 hinv (norm_nonneg _) (by positivity)
  have hq₁ : ‖deriv f x * l₀⁻¹‖ ≤ A * d * w * (m*d)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul h1 hinv (norm_nonneg _) (by positivity)
  have hq₂ : ‖f x * l₁ * l₀⁻¹ ^ 2‖ ≤ A * d^2 * (B*w) * ((m*d)⁻¹)^2 := by
    simp only [norm_mul, norm_pow]
    gcongr
  have hv₁ : ‖f₂ * l₀⁻¹‖ ≤ A * w^2 * (m*d)⁻¹ := by
    rw [norm_mul]
    exact mul_le_mul h2 hinv (norm_nonneg _) (by positivity)
  have hv₂ : ‖2 * deriv f x * l₁ * l₀⁻¹ ^ 2‖ ≤
      2 * (A*d*w) * (B*w) * ((m*d)⁻¹)^2 := by
    simp only [norm_mul, norm_pow, Complex.norm_two]
    gcongr
  have hv₃ : ‖2 * f x * l₁^2 * l₀⁻¹ ^ 3‖ ≤
      2 * (A*d^2) * (B*w)^2 * ((m*d)⁻¹)^3 := by
    simp only [norm_mul, norm_pow, Complex.norm_two]
    gcongr
  refine ⟨?_, ?_, v, hv, ?_⟩
  · rw [qeq]
    change ‖f x * (l x)⁻¹‖ ≤ _
    rw [hlx]
    refine hq₀.trans_eq ?_
    field_simp
  · rw [qderiv x hf.self_of_nhds (by rwa [hlx]), hlx]
    refine (norm_sub_le _ _).trans ((add_le_add hq₁ hq₂).trans_eq ?_)
    field_simp
  · dsimp only [v]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add hv₁ hv₂)) hv₃ |>.trans_eq ?_)
    field_simp

end TiltedIsing.Impl.Transfer

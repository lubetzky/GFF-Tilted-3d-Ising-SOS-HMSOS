-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureSymbol
public import TiltedIsing.Impl.RG.InfraredCovarianceMomentumPowers
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import Mathlib.Tactic

/-! # Fourier transfer of the running curvature gain

The analytic transfer in the proof of Lemma 5.20 [`lem:running-curvature`] is uniform over the cutoff,
denominators and relative curvature satisfying fixed rescaled bounds.
-/

public section
open MeasureTheory Filter
open scoped ContDiff Topology FourierTransform
namespace TiltedIsing.Impl.RG

/-- Rescaled factors in the source reciprocal subtraction. These are
functions, not replacement derivative or Fourier kernels. -/
structure RunningCurvatureShell where
  cut : ℝ × ℝ → ℂ
  linear : ℝ × ℝ → ℂ
  quadratic : ℝ × ℝ → ℂ
  ratio : ℝ

/-- Quantitative rescaled hypotheses used by the Fourier-transfer helper.
The source's unrescaled hypotheses must establish these before using it.
-/
structure RunningCurvatureShellBounds (δ A B K R : ℝ) (S : RunningCurvatureShell) : Prop where
  cut_smooth : ContDiff ℝ ∞ S.cut
  linear_smooth : ContDiff ℝ ∞ S.linear
  quadratic_smooth : ContDiff ℝ ∞ S.quadratic
  cut_support : Function.support S.cut ⊆ runningCurvatureAnnulus
  cut_jets : ∀ q a b, ‖shellMultiPartial S.cut (a, b) q‖ ≤
    K * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2
  denominator : ∀ q ∈ runningCurvatureAnnulus, δ ≤ ‖S.linear q‖ ∧
    (∀ a b, ‖shellMultiPartial S.linear (a, b) q‖ ≤
      A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
    (∀ a b, ‖shellMultiPartial S.quadratic (a, b) q‖ ≤
      B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
  ratio_nonneg : 0 ≤ S.ratio
  ratio_le_one : S.ratio ≤ 1
  ratio_small : S.ratio * B ≤ δ / 2

/-- The normalized error for these source factors. -/
@[expose] noncomputable def RunningCurvatureShell.error (S : RunningCurvatureShell) :=
  runningCurvatureErrorSymbol S.cut S.linear S.quadratic S.ratio

/-- The actual normalized full-minus-reference multiplier, before
rescaling the Fourier measure (Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def RunningCurvatureShell.difference
    (S : RunningCurvatureShell) (s : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((s : ℂ)⁻¹) *
    (S.cut (s⁻¹ • q) / (S.linear (s⁻¹ • q) + (S.ratio : ℂ) * S.quadratic (s⁻¹ • q)) -
      S.cut (s⁻¹ • q) / S.linear (s⁻¹ • q))

theorem RunningCurvatureShellBounds.nonzero {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) (q : ℝ × ℝ) (hq : q ∈ runningCurvatureAnnulus) :
    S.linear q ≠ 0 ∧ S.linear q + (S.ratio : ℂ) * S.quadratic q ≠ 0 := by
  obtain ⟨hlo, _, hje⟩ := h.denominator q hq
  have hlp := hδ.trans_le hlo
  have he₀ := hje 0 0
  simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
    Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he₀
  have hpert : ‖(S.ratio : ℂ) * S.quadratic q‖ ≤ ‖S.linear q‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.ratio_nonneg]
    exact (mul_le_mul_of_nonneg_left he₀ h.ratio_nonneg).trans (h.ratio_small.trans (by linarith))
  have hh := runningCurvature_denominator_lower (A := S.linear q)
    (E := (S.ratio : ℂ) * S.quadratic q) (t := 1) (by norm_num) (by norm_num) hpert
  simp only [Complex.ofReal_one, one_mul] at hh
  exact ⟨norm_pos_iff.mp hlp, norm_pos_iff.mp ((half_pos hlp).trans_le hh)⟩

theorem RunningCurvatureShellBounds.error_smooth {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) : ContDiff ℝ ∞ S.error :=
  runningCurvatureErrorSymbol_contDiff h.cut_smooth h.linear_smooth h.quadratic_smooth S.ratio
    h.cut_support (h.nonzero hδ)

theorem RunningCurvatureShell.error_support (S : RunningCurvatureShell)
    (hs : Function.support S.cut ⊆ runningCurvatureAnnulus) :
    Function.support S.error ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 := by
  intro q hq
  have hc : S.cut q ≠ 0 := by
    intro hz
    exact hq (by simp [RunningCurvatureShell.error, runningCurvatureErrorSymbol, hz])
  exact Metric.mem_closedBall.mpr (by
    simpa only [dist_zero_right] using (momentumProductNorm_le q).trans (hs hc).2)

theorem RunningCurvatureShellBounds.difference_eq_error {δ A B K R : ℝ}
    {S : RunningCurvatureShell} (h : RunningCurvatureShellBounds δ A B K R S)
    (hδ : 0 < δ) (s : ℝ) :
    S.difference s = fun q => -((S.ratio / s : ℝ) : ℂ) * S.error (s⁻¹ • q) := by
  funext q
  rw [RunningCurvatureShell.difference,
    runningCurvatureErrorSymbol_identity _ _ _ _ h.cut_support (h.nonzero hδ)]
  simp only [RunningCurvatureShell.error, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

/-- All momentum monomials times the normalized curvature symbol have
uniform Fourier decay. This supplies every spatial derivative order.
-/
theorem runningCurvatureError_uniform_fourier_decay
    (δ A B K R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hR : 0 < R) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ S : RunningCurvatureShell, RunningCurvatureShellBounds δ A B K R S →
    ∀ w, ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂
      (fun q => infraredMomentumPower a b q * S.error q) w‖ ≤
      C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨C, T, hC, hT, hj⟩ := runningCurvatureErrorSymbol_uniform_jets δ A B K R hδ hA hB hK hR
  let ι := {S : RunningCurvatureShell // RunningCurvatureShellBounds δ A B K R S}
  have hj' (S : ι) (q : ℝ × ℝ) (u v : ℕ) : ‖shellMultiPartial S.val.error (u, v) q‖ ≤
      C * T ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
    hj S.val.cut S.val.linear S.val.quadratic S.property.cut_smooth
      S.property.linear_smooth S.property.quadratic_smooth S.property.cut_support
      S.property.cut_jets S.property.denominator S.val.ratio S.property.ratio_nonneg
      S.property.ratio_le_one S.property.ratio_small q u v
  obtain ⟨P, c, hP, hc, hf⟩ := infrared_momentumPower_uniform_fourier_decay
    (fun S : ι => S.val.error) (fun S => S.property.error_smooth hδ)
    (fun S => S.val.error_support S.property.cut_support) hC hT hj' a b
  exact ⟨P, c, hP, hc, fun S hS => hf ⟨S, hS⟩⟩

end TiltedIsing.Impl.RG

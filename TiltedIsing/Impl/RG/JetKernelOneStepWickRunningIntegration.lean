-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.RG.RunningCurvatureDenominator
import Mathlib.Tactic

/-! # Canonical class integration for the source adapted running quotients -/

public section
open Filter
open scoped ContDiff Topology ENNReal
namespace TiltedIsing.Impl.RG

/-- A smooth quotient with a compactly localized numerator only needs
its denominator to be nonzero on a closed set containing that support. -/
theorem jetWick_quotient_contDiff_of_closed_support
    {U : Set (ℝ × ℝ)} (hU : IsClosed U) {cut den : ℝ × ℝ → ℂ}
    (hcut : ContDiff ℝ ∞ cut) (hden : ContDiff ℝ ∞ den)
    (hsupp : Function.support cut ⊆ U) (hnz : ∀ q ∈ U, den q ≠ 0) :
    ContDiff ℝ ∞ (fun q => cut q / den q) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ U
  · have he : (fun q => cut q / den q) = cut * den⁻¹ := by
      funext q
      exact div_eq_mul_inv _ _
    rw [he]
    exact hcut.contDiffAt.mul (hden.contDiffAt.inv (hnz q hq))
  · have hz : (fun y => cut y / den y) =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
      filter_upwards [hU.isOpen_compl.mem_nhds hq] with y hy
      have hcy : cut y = 0 := by
        by_contra h
        exact hy (hsupp (Function.mem_support.mpr h))
      simp [hcy]
    exact contDiffAt_const.congr_of_eventuallyEq hz

/-- Select the full or reference quotient of Lemma 5.20 [`lem:running-curvature`] with the
adapted cutoff of §5.4.1 [`sec:infrared-scales`]. A scalar normalization is part of the
payload of the same Fourier multiplier. -/
@[expose] noncomputable def jetWickAdaptedRunningMultiplier
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (q : ℝ × ℝ) : ℂ :=
  c * ((adaptedInfraredShellCutoff D k q : ℂ) /
    (if reference then a q * linearDispersion D.shell w q
     else a q * linearDispersion D.shell w q +
      (localDispersion D.shell w q - linearDispersion D.shell w q) / Z))

/-- The right shell radius for the common physical lattice chart. -/
@[expose] noncomputable def jetWickAdaptedRadius (D : AdaptedInfraredCutoffData) (k : ℕ) : ℝ :=
  ‖jetAdaptedMomentumInverse D‖ * (2 * infraredScale D.shell k)

theorem jetWickAdaptedRunningMultiplier_support
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) :
    Function.support (jetWickAdaptedRunningMultiplier D k w a Z c reference) ⊆
      adaptedInfraredMomentumAnnulus D k := by
  intro q hq
  have hh := jetAdaptedRunningShell_G3 D k w a Z
  cases reference
  · exact hh.1 (by intro h; exact hq (by simp [jetWickAdaptedRunningMultiplier, h]))
  · exact hh.2 (by intro h; exact hq (by simp [jetWickAdaptedRunningMultiplier, h]))

/-- The actual adapted running quotients are smooth when the
normalized denominators are nonzero on the shell, including its faces. -/
theorem jetWickAdaptedRunningMultiplier_contDiff
    (D : AdaptedInfraredCutoffData) (k : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool)
    (ha : ContDiff ℝ ∞ a)
    (hnz : ∀ q ∈ adaptedInfraredMomentumAnnulus D k,
      a q * linearDispersion D.shell w q ≠ 0 ∧
        a q * linearDispersion D.shell w q +
          (localDispersion D.shell w q - linearDispersion D.shell w q) / Z ≠ 0) :
    ContDiff ℝ ∞ (jetWickAdaptedRunningMultiplier D k w a Z c reference) := by
  have hχ (j : ℕ) : ContDiff ℝ ∞ (adaptedInfraredCutoff D j) :=
    D.shell.chi_gevreyTwo.1.comp (D.A.toContinuousLinearMap.contDiff.comp (contDiff_id.const_smul _))
  have hcut : ContDiff ℝ ∞ (fun q => (adaptedInfraredShellCutoff D k q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((hχ k).sub (hχ (k + 1)))
  have ht : Continuous (fun q => momentumNorm (D.A q)) :=
    (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
  have hclosed : IsClosed (adaptedInfraredMomentumAnnulus D k) :=
    (isClosed_le continuous_const ht).inter (isClosed_le ht continuous_const)
  have hsupp : Function.support (fun q => (adaptedInfraredShellCutoff D k q : ℂ)) ⊆
      adaptedInfraredMomentumAnnulus D k := by
    simpa using jetAdaptedShell_quotient_G3 D k (fun _ => 1)
  have hL : ContDiff ℝ ∞ (linearDispersion D.shell w) := (D.shell.differential w).contDiff
  have hE : ContDiff ℝ ∞ (localDispersion D.shell w) := by
    change ContDiff ℝ ∞ (fun q => D.shell.D (D.shell.p w + q))
    exact D.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  have hlin := ha.mul hL
  have hfull := hlin.add ((hE.sub hL).div_const Z)
  unfold jetWickAdaptedRunningMultiplier
  apply contDiff_const.mul
  cases reference
  · exact jetWick_quotient_contDiff_of_closed_support hclosed hcut hfull hsupp
      (fun q hq => (hnz q hq).2)
  · exact jetWick_quotient_contDiff_of_closed_support hclosed hcut hlin hsupp
      (fun q hq => (hnz q hq).1)

/-- The closed-shell nonvanishing used for Wick slicing follows from
the running-curvature bounds with complex normalization ratios. The
modulus history obeys the same real ratio bound. -/
theorem jetWickRunning_denominators_ne_zero
    {ε s₀ c B : ℝ} (hε : ε ≤ 1 / 2) (hs₀ : 0 < s₀)
    (hc : 0 < c) (hB : 0 ≤ B) (hsmall : B * s₀ ≤ c / 2)
    (Z : ℕ → ℂ) (hZ₀ : Z 0 = 1)
    (hZ : ∀ k, ‖Z (k + 1) / Z k - 1‖ ≤ ε)
    (k : ℕ) (A E : ℂ)
    (hA : c * (s₀ / (2 : ℝ) ^ k) ≤ ‖A‖)
    (hE : ‖E‖ ≤ B * (s₀ / (2 : ℝ) ^ k) ^ 2) :
    A ≠ 0 ∧ A + E / Z k ≠ 0 := by
  have hmod (j : ℕ) : |‖Z (j + 1)‖ / ‖Z j‖ - 1| ≤ ε := by
    rw [← norm_div, ← norm_one (α := ℂ)]
    exact (abs_norm_sub_norm_le _ _).trans (hZ j)
  have hp : 0 < ‖A‖ := (mul_pos hc (div_pos hs₀ (by positivity))).trans_le hA
  refine ⟨norm_pos_iff.mp hp, ?_⟩
  have hb := (runningCurvature_shell_denominators_of_bounds hε hs₀ hc hB hsmall
    (Z := fun j => ‖Z j‖) (by simp [hZ₀]) hmod k A E hA hE).1
  have hE' : ‖E / Z k‖ ≤ ‖A‖ / 2 := by
    rw [norm_div]
    simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Z k))]
      using hb
  have hl := runningCurvature_denominator_lower (A := A) (E := E / Z k)
    (t := 1) (by norm_num) (by norm_num) hE'
  simp only [Complex.ofReal_one, one_mul] at hl
  exact norm_pos_iff.mp ((half_pos hp).trans_le hl)

/-- This is the normalized source pairing at the actual adapted shell.
No circularization of the propagator or change of its engineering scale
occurs. The outer ball is used only for testing the full low forms. -/
theorem jetWickAdaptedRunningIntegration_lowEquivalent
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (a : Fin 2 → ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool)
    (hm : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi)
    (ha : ∀ w, ContDiff ℝ ∞ (a w))
    (hnz : ∀ w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      a w q * linearDispersion D.shell w q ≠ 0 ∧
        a w q * linearDispersion D.shell w q +
          (localDispersion D.shell w q - linearDispersion D.shell w q) / Z ≠ 0)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (hg : g k = jetKernelOneStepShellPairingData D.shell.p
      (jetShellMultiplierJets (fun w => jetShellInverseDensity 1
        (jetWickAdaptedRunningMultiplier D k w (a w) Z c reference))))
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (g k) κ (infraredScale D.shell k) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K L : JetKernel D.shell.p) (hKL : K.LowEquivalent (jetWickAdaptedRadius D k) L)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x)
    (hL' : L.normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x) :
    ((jetKernelCanonicalIntegration g).integration k K).LowEquivalent (jetWickAdaptedRadius D (k + 1))
      ((jetKernelCanonicalIntegration g).integration k L) := by
  have hπ : jetWickAdaptedRadius D k < Real.pi := by
    have hc := (jetEnlargedSamplingRadius_chart D k hm).2
    have hr : jetWickAdaptedRadius D k ≤ jetEnlargedSamplingRadius D k := by
      have hp : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h0 := (jetEnlargedSamplingRadius_chart D k hm).1
    linarith
  have hr : jetWickAdaptedRadius D (k + 1) ≤ jetWickAdaptedRadius D k :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (jetKernelOneStep_scale_antitone D.shell (Nat.le_succ k)) (by norm_num)) (norm_nonneg _)
  refine jetWickCanonicalIntegration_lowEquivalent k g hπ hr
    (fun w => jetWickAdaptedRunningMultiplier D k w (a w) Z c reference)
    (fun w => jetWickAdaptedRunningMultiplier_contDiff D k w (a w) Z c reference
      (ha w) (hnz w)) ?_ hg hρ S hreserve K L hKL x hx hsmall hK hL'
  intro w q hq
  apply jetShell_adaptedAnnulus_le_lowRadius D le_rfl q
  exact jetWickAdaptedRunningMultiplier_support D k w (a w) Z c reference hq

end TiltedIsing.Impl.RG

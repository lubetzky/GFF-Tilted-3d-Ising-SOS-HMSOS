-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellGram
public import TiltedIsing.Impl.RG.ReferenceUVShellMass
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Planar shell estimates for the Appendix C.3 regulator -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The radial annular difference of cumulative C.3 multipliers. -/
noncomputable def nativeUVC3ProfileCutoff (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  GMT17Native.chartProfile ((2 : ℝ)^(-h) * momentumNorm q) -
    GMT17Native.chartProfile ((2 : ℝ)^(-(h-1)) * momentumNorm q)

/-- Separate the shell cutoff from its chiral denominator. -/
theorem nativeUVC3ShellPropagator_eq_quotient (h : ℤ) (chirality : Bool) (q : ℝ × ℝ) :
    nativeUVC3ShellPropagator h chirality q =
      (nativeUVC3ProfileCutoff h q : ℂ) / referenceDensityShellDispersion chirality q := rfl

private theorem nativeUVC3ProfileCutoff_zero_apply (q : ℝ × ℝ) :
    nativeUVC3ProfileCutoff 0 q =
      GMT17Native.chartProfile (momentumNorm q) -
        GMT17Native.chartProfile (2 * momentumNorm q) := by
  norm_num [nativeUVC3ProfileCutoff]

private theorem nativeUVC3ProfileCutoff_zero_below (q : ℝ × ℝ)
    (hq : momentumNorm q ≤ 1/2) : nativeUVC3ProfileCutoff 0 q = 0 := by
  rw [nativeUVC3ProfileCutoff_zero_apply,
    GMT17Native.chartProfile.eq_one _ (by linarith), GMT17Native.chartProfile.eq_one _ (by linarith),
    sub_self]

private theorem nativeUVC3ProfileCutoff_zero_above (q : ℝ × ℝ)
    (hq : 2 ≤ momentumNorm q) : nativeUVC3ProfileCutoff 0 q = 0 := by
  rw [nativeUVC3ProfileCutoff_zero_apply,
    GMT17Native.chartProfile.eq_zero _ hq, GMT17Native.chartProfile.eq_zero _ (by linarith),
    sub_self]

private theorem nativeUVC3ProfileCutoff_zero_gevreyTwo : IsGevreyTwo (nativeUVC3ProfileCutoff 0) := by
  have h := isGevreyTwo_sub GMT17Native.unitProfile_gevrey
    (isGevreyTwo_translate_scale _ GMT17Native.unitProfile_gevrey (0,0) 2 (by norm_num))
  convert h using 1
  funext q
  have hs : momentumNorm ((2 : ℝ) • q) = 2 * momentumNorm q :=
    momentumNorm_scale q _ (by norm_num)
  change nativeUVC3ProfileCutoff 0 q =
    GMT17NativeShell.unitProfile q - GMT17NativeShell.unitProfile
      ((0 : ℝ × ℝ) + (2 : ℝ) • q)
  rw [nativeUVC3ProfileCutoff_zero_apply, zero_add, GMT17Native.chartProfile_eq_theta
    (momentumNorm_nonneg q)]
  rw [← hs, GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg _)]
  rfl

/-- The unit shell propagator is smooth through the origin and outside the cutoff annulus. -/
theorem nativeUVC3ShellPropagator_zero_contDiff (chirality : Bool) :
    ContDiff ℝ ∞ (nativeUVC3ShellPropagator 0 chirality) := by
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | 0 < momentumNorm q}
  let V : Set (ℝ × ℝ) := {q | momentumNorm q < 1 / 2} ∪
    {q | 2 < momentumNorm q}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_Ioi.preimage hnorm
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (isOpen_Iio.preimage hnorm).union (isOpen_Ioi.preimage hnorm)
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hq : 0 < momentumNorm q
      · exact Or.inl hq
      · right
        left
        have hz : momentumNorm q = 0 := by
          exact le_antisymm (le_of_not_gt hq) (momentumNorm_nonneg q)
        change momentumNorm q < 1 / 2
        rw [hz]
        norm_num
  have hDne : ∀ q ∈ U, D q ≠ 0 := by
    intro q hq
    change D q ≠ 0
    have hDnorm : ‖D q‖ = momentumNorm q := by
      change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
      rw [← referenceDensityShellDispersion_eq_linearMap chirality]
      exact referenceDensityShellDispersion_norm chirality q
    apply norm_ne_zero_iff.mp
    rw [hDnorm]
    exact ne_of_gt hq
  have hcutR : ContDiff ℝ ∞ (nativeUVC3ProfileCutoff 0) :=
    nativeUVC3ProfileCutoff_zero_gevreyTwo.1
  have hcut : ContDiff ℝ ∞
      (fun q => (nativeUVC3ProfileCutoff 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcutR
  have hD : ContDiff ℝ ∞ D := D.contDiff
  let quotient : ℝ × ℝ → ℂ := fun q =>
    (nativeUVC3ProfileCutoff 0 q : ℂ) * (D q)⁻¹
  have hquotient : ContDiffOn ℝ ∞ quotient U := by
    have hcutU : ContDiffOn ℝ ∞
        (fun q => (nativeUVC3ProfileCutoff 0 q : ℂ)) U :=
      hcut.contDiffOn.mono (Set.subset_univ U)
    have hDU : ContDiffOn ℝ ∞ D U := hD.contDiffOn.mono (Set.subset_univ U)
    exact hcutU.mul (hDU.inv (fun q hq => hDne q hq))
  have hOnU : ContDiffOn ℝ ∞
      (nativeUVC3ShellPropagator 0 chirality) U := by
    apply hquotient.congr
    intro q hq
    rw [nativeUVC3ShellPropagator_eq_quotient,
      referenceDensityShellDispersion_eq_linearMap]
    exact div_eq_mul_inv _ _
  have hzeroOnV : ∀ q ∈ V,
      nativeUVC3ShellPropagator 0 chirality q = 0 := by
    intro q hq
    rcases hq with hlow | hhigh
    · have hcut0 := nativeUVC3ProfileCutoff_zero_below q hlow.le
      simp [nativeUVC3ShellPropagator_eq_quotient, hcut0]
    · have hcut0 := nativeUVC3ProfileCutoff_zero_above q hhigh.le
      simp [nativeUVC3ShellPropagator_eq_quotient, hcut0]
  have hOnV : ContDiffOn ℝ ∞
      (nativeUVC3ShellPropagator 0 chirality) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroOnV q hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

/-- The unit shell profile has uniform coordinate Gevrey-two jets, including the zero region
around the singular point of the Dirac denominator. -/
theorem nativeUVC3ShellPropagator_zero_coordinate_jets (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q a b,
      ‖shellMultiPartial (nativeUVC3ShellPropagator 0 chirality) (a, b) q‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hcutjet⟩ :=
    (isGevreyTwo_ofReal nativeUVC3ProfileCutoff_zero_gevreyTwo).2
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | D q ≠ 0}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U :=
    isOpen_ne_fun D.continuous continuous_const
  have hD : ContDiff ℝ ∞ D := D.contDiff
  have hcut : ContDiff ℝ ∞
      (fun q => (nativeUVC3ProfileCutoff 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      nativeUVC3ProfileCutoff_zero_gevreyTwo.1
  let A₁ : ℝ := 2 * ‖D‖ + 1
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  let R₁ : ℝ := 4 * (1 + 2 * A₁)
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  let S : ℝ := max B₀ R₁
  have hS : 0 < S := lt_of_lt_of_le hB₀ (le_max_left _ _)
  refine ⟨A₀ * 2, 2 * S, mul_pos hA₀ (by norm_num), mul_pos (by norm_num) hS, ?_⟩
  intro q a b
  by_cases hann : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2
  · have hqnorm : ‖q‖ ≤ 2 := (momentumProductNorm_le q).trans hann.2
    have hqU : q ∈ U := by
      change D q ≠ 0
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      apply norm_ne_zero_iff.mp
      rw [hDnorm]
      exact ne_of_gt (by linarith [hann.1])
    have hcutJet : ∀ i j,
        ‖shellMultiPartial (fun y =>
          (nativeUVC3ProfileCutoff 0 y : ℂ)) (i, j) q‖ ≤
          A₀ * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcut.contDiffOn q (Set.mem_univ q) i j).trans (hcutjet (i + j) q)
      exact h.trans (by gcongr; exact le_max_left B₀ R₁)
    have hDjet : ∀ i j,
        ‖shellMultiPartial D (i, j) q‖ ≤
          A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      simpa [A₁] using infrared_linear_coordinate_jets D q hqnorm i j
    have hDlower : (1 / 2 : ℝ) ≤ ‖D q‖ := by
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      rw [hDnorm]
      exact hann.1
    have hinv := shellMultiPartial_inverse_gevreyTwo hUopen D.contDiff.contDiffOn
      (fun x hx => hx) q hqU (1 / 2) A₁ 1 (by norm_num) hA₁ (by norm_num)
      hDlower hDjet
    have hinvJet : ∀ i j,
        ‖shellMultiPartial (fun y => (D y)⁻¹) (i, j) q‖ ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := hinv i j
      have hR : R₁ = 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) := by
        norm_num [R₁, A₁]
      have hscale : 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) ≤ S := by
        rw [← hR]
        exact le_max_right B₀ R₁
      have hscale' : (1 / 2 : ℝ)⁻¹ ≤ 2 := by norm_num
      have hpow : (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          S ^ (i + j) := pow_le_pow_left₀ (by positivity) hscale (i + j)
      have hinner : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          2 * S ^ (i + j) := by
        calc
          _ ≤ (1 / 2 : ℝ)⁻¹ * S ^ (i + j) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 2 * S ^ (i + j) :=
            mul_le_mul_of_nonneg_right hscale' (pow_nonneg hS.le _)
      have h' : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) *
          (Nat.factorial (i + j) : ℝ) ^ 2 ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hinner (by positivity)
      exact h.trans h'
    have hmul := shellMultiPartial_mul_gevreyTwo_bound hUopen
      (hcut.contDiffOn.mono (Set.subset_univ U))
      (D.contDiff.contDiffOn.inv (fun x hx => hx)) q hqU A₀ 2 S
      hA₀.le (by norm_num) hS.le hcutJet hinvJet a b
    have hEq : nativeUVC3ShellPropagator 0 chirality =
        (fun y => (nativeUVC3ProfileCutoff 0 y : ℂ) * (D y)⁻¹) := by
      funext y
      change (nativeUVC3ProfileCutoff 0 y : ℂ) /
        referenceDensityShellDispersion chirality y =
          (nativeUVC3ProfileCutoff 0 y : ℂ) * (D y)⁻¹
      rw [referenceDensityShellDispersion_eq_linearMap chirality]
      rfl
    rw [hEq]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  · have houtside : momentumNorm q < 1 / 2 ∨ 2 < momentumNorm q := by
      rcases not_and_or.mp hann with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hzero : nativeUVC3ShellPropagator 0 chirality =ᶠ[𝓝 q]
        fun _ => (0 : ℂ) := by
      rcases houtside with hlow | hhigh
      · have hevent : {y : ℝ × ℝ | momentumNorm y < 1 / 2} ∈ 𝓝 q :=
          (isOpen_Iio.preimage hnorm).mem_nhds hlow
        filter_upwards [hevent] with y hy
        simp [nativeUVC3ShellPropagator_eq_quotient,
          nativeUVC3ProfileCutoff_zero_below y hy.le]
      · have hevent : {y : ℝ × ℝ | 2 < momentumNorm y} ∈ 𝓝 q :=
          (isOpen_Ioi.preimage hnorm).mem_nhds hhigh
        filter_upwards [hevent] with y hy
        simp [nativeUVC3ShellPropagator_eq_quotient,
          nativeUVC3ProfileCutoff_zero_above y hy.le]
    have hzeroJet :
        shellMultiPartial (nativeUVC3ShellPropagator 0 chirality) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzeroJet, norm_zero]
    positivity

/-- Fourier decay for one chiral unit shell profile, obtained from the compact-support Gevrey-two
Fourier estimate in `InfraredCovarianceFourier.lean`. -/
theorem nativeUVC3ShellPropagator_zero_fourier_decay_chirality
    (chirality : Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (nativeUVC3ShellPropagator 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    nativeUVC3ShellPropagator_zero_coordinate_jets chirality
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro w
  apply hdec _ (nativeUVC3ShellPropagator_zero_contDiff chirality)
  · intro q hq
    by_contra hball
    have hrad : 2 < momentumNorm q := by
      have hnorm : 2 < ‖q‖ := lt_of_not_ge (by
        intro hnorm
        exact hball (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hnorm))
      exact lt_of_lt_of_le hnorm (momentumProductNorm_le q)
    have hzero := nativeUVC3ProfileCutoff_zero_above q hrad.le
    apply hq
    simp [nativeUVC3ShellPropagator_eq_quotient, hzero]
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjet q n 0
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjet q 0 n

/-- The exact dyadic scaling of the Appendix C.3 chiral multiplier. -/
theorem nativeUVC3ShellPropagator_rescale (h : ℤ) (chirality : Bool) (q : ℝ × ℝ) :
    nativeUVC3ShellPropagator h chirality q =
      (((2 : ℝ)^(-h) : ℝ) : ℂ) * nativeUVC3ShellPropagator 0 chirality ((2 : ℝ)^(-h) • q) := by
  let s : ℝ := (2 : ℝ)^(-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hprev : (2 : ℝ)^(-(h-1)) = 2*s := by
    rw [show -(h-1) = -h+1 by omega, zpow_add₀ (by norm_num), zpow_one]
    dsimp [s]
    ring
  have hRad : momentumNorm (s • q) = s * momentumNorm q := momentumNorm_scale q _ hs
  have hcut : nativeUVC3ProfileCutoff h q = nativeUVC3ProfileCutoff 0 (s • q) := by
    rw [nativeUVC3ProfileCutoff_zero_apply, hRad, nativeUVC3ProfileCutoff, hprev, mul_assoc]
  have hD : referenceDensityShellDispersion chirality (s • q) =
      (s : ℂ) * referenceDensityShellDispersion chirality q := by
    rw [referenceDensityShellDispersion_eq_linearMap chirality, map_smul, Complex.real_smul]
  rw [nativeUVC3ShellPropagator_eq_quotient, nativeUVC3ShellPropagator_eq_quotient,
    hcut, hD, ← mul_div_assoc, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]

/-- Fourier transforms of both unit shell profiles have a common Gevrey-two stretched exponential
bound. This is the continuous estimate used before torus periodization. -/
theorem nativeUVC3ShellPropagator_zero_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (nativeUVC3ShellPropagator 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨Ctrue, ctrue, hCtrue, hctrue, hdecTrue⟩ :=
    nativeUVC3ShellPropagator_zero_fourier_decay_chirality true
  obtain ⟨Cfalse, cfalse, hCfalse, hcfalse, hdecFalse⟩ :=
    nativeUVC3ShellPropagator_zero_fourier_decay_chirality false
  refine ⟨max Ctrue Cfalse, min ctrue cfalse,
    lt_of_lt_of_le hCtrue (le_max_left _ _), lt_min hctrue hcfalse, ?_⟩
  intro chirality w
  cases chirality
  · have h := hdecFalse w
    have hc : min ctrue cfalse ≤ cfalse := min_le_right _ _
    have he : Real.exp (-cfalse * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Cfalse * Real.exp (-cfalse * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_right _ _) he (Real.exp_nonneg _) (by positivity)
  · have h := hdecTrue w
    have hc : min ctrue cfalse ≤ ctrue := min_le_left _ _
    have he : Real.exp (-ctrue * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Ctrue * Real.exp (-ctrue * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_left _ _) he (Real.exp_nonneg _) (by positivity)

/-- The inverse Fourier transform of a unit shell propagator has stretched-exponential decay.
This is the continuous kernel estimate preceding the torus image sum. -/
theorem nativeUVC3ShellPropagator_zero_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality x,
      ‖shellInverseFourierInterpolation
        (nativeUVC3ShellPropagator 0 chirality) x‖ ≤
          C * Real.exp (-c * Real.sqrt (momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    nativeUVC3ShellPropagator_zero_fourier_decay
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  let C : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * C₀
  let c : ℝ := c₀ / Real.sqrt B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro chirality x
  have h := infrared_scaledInverse_bound hC₀ hc₀ (hdec chirality) 1
    (by norm_num) 0 x
  simpa [C, c, B] using h

theorem nativeUVC3ShellPropagator_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h chirality x,
      ‖shellInverseFourierInterpolation
        (nativeUVC3ShellPropagator h chirality) x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp
            (-c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    nativeUVC3ShellPropagator_zero_inverse_fourier_decay
  refine ⟨C₀, c₀, hC₀, hc₀, ?_⟩
  intro h chirality x
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsinvpos : 0 < s⁻¹ := inv_pos.mpr hs
  have hres := shellInverseFourierInterpolation_rescale
    (nativeUVC3ShellPropagator 0 chirality) s hs (s⁻¹ • x)
  have hsymbol : (fun q => (s : ℂ) *
      nativeUVC3ShellPropagator 0 chirality (s • q)) =
      nativeUVC3ShellPropagator h chirality := by
    funext q
    simpa [s] using
      (nativeUVC3ShellPropagator_rescale h chirality q).symm
  have harg : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hsymbol, harg] at hres
  have hnorm : momentumNorm (s⁻¹ • x) = s⁻¹ * momentumNorm x := by
    change momentumNorm (s⁻¹ * x.1, s⁻¹ * x.2) = _
    exact momentumNorm_scale x s⁻¹ hsinvpos
  have hscale : s⁻¹ = (2 : ℝ) ^ h := by
    dsimp [s]
    rw [← zpow_neg]
    congr 1
    omega
  have hcomplexNorm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hnormEq : ‖shellInverseFourierInterpolation
      (nativeUVC3ShellPropagator 0 chirality) (s⁻¹ • x)‖ =
      s * ‖shellInverseFourierInterpolation
        (nativeUVC3ShellPropagator h chirality) x‖ := by
    rw [hres, norm_mul, hcomplexNorm]
  have hbase := hdec chirality (s⁻¹ • x)
  rw [hnorm] at hbase
  rw [hnormEq] at hbase
  have hbound : ‖shellInverseFourierInterpolation
      (nativeUVC3ShellPropagator h chirality) x‖ ≤
      C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by
    have hdiv : ‖shellInverseFourierInterpolation
        (nativeUVC3ShellPropagator h chirality) x‖ ≤
        (C₀ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x))) / s :=
      (le_div_iff₀ hs).2 (by simpa [mul_comm] using hbase)
    calc
      _ ≤ _ := hdiv
      _ = C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by ring
  simpa [hscale] using hbound

end TiltedIsing.Impl.Reference

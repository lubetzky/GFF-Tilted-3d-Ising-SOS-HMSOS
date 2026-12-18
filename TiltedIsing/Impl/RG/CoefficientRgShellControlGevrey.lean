-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffEstimates
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay
public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import Mathlib.Tactic

/-!
# Tree-shell control from rescaled Gevrey-2 jets of a shell multiplier

A shell multiplier `g` supported in the adapted annulus
`s/2 ≤ |A q| ≤ 2s`, whose rescaled form `u ↦ s g(s u)` has factorial-square
jets `A B^{n} (n!)²`, has `JetKernelTreeShellControl` with constants
depending only on `A, B` and the adapted chart. Equivalently
`|∂^α g| ≤ A B^{|α|} (|α|!)² s^{-1-|α|}` on the annulus. This is the proof of
`lem:infrared-covariance` (Lemma 5.18 [`lem:infrared-covariance`]) for an arbitrary such multiplier:
the Gram vectors need only the sup bound and the annulus area, the weighted
line bound comes from the stretched-exponential Fourier decay of the
rescaled jets (integration by parts, `infrared_fourierIntegral_uniform_decay`).

A finite number of derivatives would give only polynomial decay of the
spatial covariance, which does not control the stretched-exponential line
weight `exp(κ √(s|x|))` with `κ > 0`; the factorial-square jets of all
orders are what the source's Gevrey-2 cutoff provides (§5.4.1 [`sec:infrared-scales`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff Topology FourierTransform

/-- A shell multiplier in scale-one momentum coordinates, `u ↦ s · g(s u)`. -/
@[expose] noncomputable def shellRescaledMultiplier (g : ℝ × ℝ → ℂ) (s : ℝ)
    (u : ℝ × ℝ) : ℂ :=
  (s : ℂ) * g (s • u)

/-- Factorial-square jets of the rescaled multiplier, uniform in the point. -/
@[expose] def ShellRescaledGevreyJets (g : ℝ × ℝ → ℂ) (s A B : ℝ) : Prop :=
  ∀ q (a b : ℕ), ‖shellMultiPartial (shellRescaledMultiplier g s) (a, b) q‖ ≤
    A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2

/-- The common Euclidean support radius of rescaled multipliers on the adapted
annulus. -/
@[expose] noncomputable def adaptedRescaledSupportRadius (D : AdaptedInfraredCutoffData) : ℝ :=
  2 * max ‖D.A.symm.toContinuousLinearMap‖ 1

theorem adaptedRescaledSupportRadius_pos (D : AdaptedInfraredCutoffData) :
    0 < adaptedRescaledSupportRadius D := by
  unfold adaptedRescaledSupportRadius
  positivity

theorem shellRescaledMultiplier_contDiff {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (s : ℝ) : ContDiff ℝ ∞ (shellRescaledMultiplier g s) := by
  have hmap : ContDiff ℝ ∞ (fun u : ℝ × ℝ => s • u) := contDiff_id.const_smul _
  unfold shellRescaledMultiplier
  exact contDiff_const.mul (hg.comp hmap)

/-- Support of a multiplier on the adapted annulus at scale `s`, in
scale-one coordinates: the fixed ball of radius `adaptedRescaledSupportRadius`. -/
theorem shellRescaledMultiplier_support_ball (D : AdaptedInfraredCutoffData) (j : ℕ)
    {g : ℝ × ℝ → ℂ} (hsupp : Function.support g ⊆ adaptedInfraredMomentumAnnulus D j) :
    Function.support (shellRescaledMultiplier g (infraredScale D.shell j)) ⊆
      Metric.closedBall (0 : ℝ × ℝ) (adaptedRescaledSupportRadius D) := by
  intro u hu
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hgu : g (s • u) ≠ 0 := by
    intro h
    apply hu
    simp [shellRescaledMultiplier, s, h]
  have hann := hsupp (Function.mem_support.mpr hgu)
  change s / 2 ≤ momentumNorm (D.A (s • u)) ∧ momentumNorm (D.A (s • u)) ≤ 2 * s at hann
  have hnorm : ‖s • u‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) := by
    calc
      ‖s • u‖ = ‖D.A.symm (D.A (s • u))‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A (s • u)‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A (s • u)) := by
        gcongr
        exact momentumProductNorm_le _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) := by gcongr; exact hann.2
  have hsu : ‖s • u‖ = s * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hu' : ‖u‖ ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ := by
    rw [hsu] at hnorm
    have h2 : s * ‖u‖ ≤ s * (2 * ‖D.A.symm.toContinuousLinearMap‖) := by nlinarith
    exact le_of_mul_le_mul_left h2 hs
  have hR : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ adaptedRescaledSupportRadius D := by
    unfold adaptedRescaledSupportRadius
    nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1]
  simpa [Metric.mem_closedBall, dist_zero_right] using hu'.trans hR

/-- A multiplier supported in the adapted annulus has compact support. -/
theorem hasCompactSupport_of_support_adaptedAnnulus (D : AdaptedInfraredCutoffData) (j : ℕ)
    {g : ℝ × ℝ → ℂ} (hsupp : Function.support g ⊆ adaptedInfraredMomentumAnnulus D j) :
    HasCompactSupport g := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (s * adaptedRescaledSupportRadius D))
  intro q hq
  have hu : s⁻¹ • q ∈ Function.support (shellRescaledMultiplier g s) := by
    rw [Function.mem_support]
    simp only [shellRescaledMultiplier, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    exact mul_ne_zero (by exact_mod_cast hs.ne') (Function.mem_support.mp hq)
  have hball := shellRescaledMultiplier_support_ball D j hsupp hu
  rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
  have hq : q = s • (s⁻¹ • q) := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left hball hs.le

/-- Uniform stretched-exponential Fourier decay of every momentum-power
multiple of a scale-one multiplier with factorial-square jets on a fixed
ball (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem shellRescaled_momentumPower_uniform_fourier_decay
    (R A B : ℝ) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f →
      Function.support f ⊆ Metric.closedBall (0 : ℝ × ℝ) R →
      (∀ q (u v : ℕ), ‖shellMultiPartial f (u, v) q‖ ≤
        A * B ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2) →
      ∀ w, ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂
          (fun q => infraredMomentumPower a b q * f q) w‖ ≤
        C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨P, S, hP, hS, hp⟩ := adaptedInfraredMomentumPower_ballJets a b hR.le
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall _ _)
    (P * A) (2 * (S + B)) (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro f hf hsupp hjet w
  have hfj : AdaptedBallJets f A B R := by
    intro q _ u v
    exact hjet q u v
  have hprod := adaptedBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hS hA hB hp hfj
  have hsuppProd : Function.support (fun q => infraredMomentumPower a b q * f q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) R :=
    (Function.support_mul_subset_right _ _).trans hsupp
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun z => infraredMomentumPower a b z * f z) (u, v) q‖ ≤
        (P * A) * (2 * (S + B)) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ R
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hq
      have hz : (fun z => infraredMomentumPower a b z * f z) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall :
          IsClosed (Metric.closedBall (0 : ℝ × ℝ) R)).isOpen_compl.mem_nhds hq'] with z hz
        exact Function.notMem_support.mp (fun hmem => hz (hsuppProd hmem))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul hf) hsuppProd
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

/-- Each spatial derivative of the inverse-Fourier interpolation of a
multiplier gains one scale per derivative, in scale-one coordinates. -/
theorem shellInverseFourierInterpolation_multiPartial_rescaled
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (s : ℝ) (hs : 0 < s) (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x =
      (s : ℂ) ^ (1 + (a + b)) *
        shellInverseFourierInterpolation
          (fun q => infraredMomentumPower a b q * shellRescaledMultiplier g s q)
          (s • x) := by
  rw [shellInverseFourierInterpolation_multiPartial hg hc,
    shellInverseFourierInterpolation_momentum_rescale _ _ hs]
  have heq : (fun q => infraredMomentumPower a b q * shellRescaledMultiplier g s q) =
      fun q => (s : ℂ) * (infraredMomentumPower a b q * g (s • q)) := by
    funext q
    simp only [shellRescaledMultiplier]
    ring
  rw [heq, shellInverseFourierInterpolation_const_mul]
  ring

/-- The annular `L¹` mass of a multiplier is `s` times the mass of its
scale-one form. -/
theorem shellRescaledMultiplier_integral_norm (g : ℝ × ℝ → ℂ) (s : ℝ) (hs : 0 < s) :
    ∫ q, ‖g q‖ = s * ∫ q, ‖shellRescaledMultiplier g s q‖ := by
  have he : (fun q => ‖shellRescaledMultiplier g s q‖) =
      fun q => s * ‖g (s • q)‖ := by
    funext q
    simp only [shellRescaledMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
  rw [he, integral_const_mul]
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ))
    (fun q => ‖g q‖) s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  rw [hscale]
  change _ = s * (s * ((s ^ 2)⁻¹ * _))
  field_simp

/-- Spatial estimates through derivative order four, with constants uniform
over every scale and every multiplier on the adapted annulus with the given
rescaled factorial-square jets (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem shellMultiplier_uniform_spatial_through_four (D : AdaptedInfraredCutoffData)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
      Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
      ShellRescaledGevreyJets g (infraredScale D.shell j) A B →
      ∀ a b : ℕ, a + b ≤ 4 →
        Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2)‖) ∧
        infraredWeightedL1 (infraredScale D.shell j) c
            (fun x : ℤ × ℤ =>
              shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2)) ≤
          C * infraredScale D.shell j ^ (a + b) / infraredScale D.shell j := by
  classical
  let R := adaptedRescaledSupportRadius D
  have hR : 0 < R := adaptedRescaledSupportRadius_pos D
  choose C₀ c₀ hC₀ hc₀ hdec using fun i : Fin 5 × Fin 5 =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B hR hA hB i.1.val i.2.val
  let Cmax := 1 + ∑ i : Fin 5 × Fin 5, C₀ i
  let cmin := Finset.univ.inf' Finset.univ_nonempty c₀
  have hCmax : 0 < Cmax := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC₀ i).le)
    dsimp [Cmax]
    linarith
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hc₀ i
  have hci (i : Fin 5 × Fin 5) : cmin ≤ c₀ i :=
    Finset.inf'_le c₀ (Finset.mem_univ i)
  have hCi (i : Fin 5 × Fin 5) : C₀ i ≤ Cmax := by
    have h := Finset.single_le_sum (f := C₀) (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
    dsimp [Cmax]
    linarith
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  let Bc : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hBc : 0 < Bc := Real.sqrt_pos.mpr (by positivity)
  let c' := cmin / Bc
  have hc' : 0 < c' := div_pos hcmin hBc
  let S := D.shell.dStar.1
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c' S hc' D.shell.dStar.property
  refine ⟨K * (N * Cmax), c', by positivity, hc', ?_⟩
  intro j g hg hsupp hjets a b hab
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsS : s ≤ S := infraredScale_le_dStar D.shell j
  have hgc : HasCompactSupport g := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  let i : Fin 5 × Fin 5 := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have hfourier := hdec i (shellRescaledMultiplier g s)
    (shellRescaledMultiplier_contDiff hg s) (shellRescaledMultiplier_support_ball D j hsupp)
    hjets
  have hpoint (x : ℝ × ℝ) :
      ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
        (N * Cmax) * s ^ (1 + (a + b)) *
          Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
    rw [shellInverseFourierInterpolation_multiPartial_rescaled hg hgc s hs a b x]
    have h := infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b)) x
    have hrate : Real.exp (-(c₀ i / Real.sqrt (2 * Real.pi * Real.sqrt 2)) *
          Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
      apply Real.exp_le_exp.mpr
      have hroot := Real.sqrt_nonneg (s * momentumNorm x)
      have hdiv : c' ≤ c₀ i / Bc := div_le_div_of_nonneg_right (hci i) hBc.le
      have : c' * Real.sqrt (s * momentumNorm x) ≤
          c₀ i / Bc * Real.sqrt (s * momentumNorm x) :=
        mul_le_mul_of_nonneg_right hdiv hroot
      dsimp [Bc] at this
      linarith
    calc
      _ ≤ (((2 * Real.pi) ^ 2)⁻¹ * C₀ i) * s ^ (1 + (a + b)) *
          Real.exp (-(c₀ i / Real.sqrt (2 * Real.pi * Real.sqrt 2)) *
            Real.sqrt (s * momentumNorm x)) := h
      _ ≤ (N * Cmax) * s ^ (1 + (a + b)) *
          Real.exp (-c' * Real.sqrt (s * momentumNorm x)) := by
        apply mul_le_mul _ hrate (Real.exp_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.le _)
        exact mul_le_mul_of_nonneg_left (hCi i) hN.le
  have hlat := hw s ((N * Cmax) * s ^ (1 + (a + b))) hs hsS (by positivity)
    (fun x : ℤ × ℤ =>
      shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (x.1, x.2))
    (fun x => hpoint (x.1, x.2))
  refine ⟨hlat.1, ?_⟩
  have hpow : s ^ (1 + (a + b)) = s * s ^ (a + b) := by rw [pow_add]; simp
  calc
    _ ≤ K * ((N * Cmax) * s ^ (1 + (a + b))) / s ^ 2 := hlat.2
    _ = K * (N * Cmax) * s ^ (a + b) / s := by
      rw [hpow]
      field_simp

/-- The weighted line control of the source pairing of a generic multiplier
from its spatial estimates through order four (Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem sourceRGShellPairing_lineControl_of_spatial
    (D : AdaptedInfraredCutoffData) (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ)
    (hG : ∀ w, ContDiff ℝ ∞ (G w)) (hGc : ∀ w, HasCompactSupport (G w))
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hspatial : ∀ w (a b : ℕ), a + b ≤ 4 →
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
          (infraredScale D.shell j * momentumNorm (x.1, x.2))) *
        ‖shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)‖) ∧
      infraredWeightedL1 (infraredScale D.shell j) c
          (fun x : ℤ × ℤ =>
            shellMultiPartial (shellInverseFourierInterpolation (G w)) (a, b) (x.1, x.2)) ≤
        C * infraredScale D.shell j ^ (a + b) / infraredScale D.shell j) :
    ∀ l m : JetLeg,
      Summable (fun x : ℤ × ℤ =>
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (c / 2) (infraredScale D.shell j) x) ∧
        (∑' x : ℤ × ℤ,
          ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (c / 2) (infraredScale D.shell j) x) ≤
          C * infraredScale D.shell j ^ (l.2.order + m.2.order) /
            infraredScale D.shell j := by
  intro l m
  let s := infraredScale D.shell j
  let a := l.2.val 0 + m.2.val 0
  let b := l.2.val 1 + m.2.val 1
  let n := l.2.order + m.2.order
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hl : l.2.order ≤ 2 := l.2.property
  have hm : m.2.order ≤ 2 := m.2.property
  have hab : a + b = n := by
    simp [a, b, n, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  have hn : a + b ≤ 4 := by rw [hab]; dsimp [n]; omega
  have hpair (x : ℤ × ℤ)
      (hactive : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
        infraredLabelFlavor l.1 = infraredLabelFlavor m.1) :
      (sourceRGShellPairing D G).value (l, x) (m, 0) =
        (-1 : ℂ) ^ m.2.order *
          shellMultiPartial (shellInverseFourierInterpolation (G (infraredLabelFlavor l.1)))
            (a, b) (x.1, x.2) := by
    change jetKernelOneStepShellPairing
        (jetShellMultiplierJets
          (fun w : Fin 2 => jetShellInverseDensity 1 (G w)))
        ((l.1, l.2), x) ((m.1, m.2), 0) = _
    simp only [jetKernelOneStepShellPairing, hactive.1, hactive.2.1,
      hactive.2.2, and_self, if_true]
    simp only [sub_zero]
    rw [← hactive.2.2]
    rw [jetShellMultiplierJets_eq_multiPartial G 1
      (infraredLabelFlavor l.1) (hG _) (hGc _) l.2 m.2 x]
    simp only [one_mul, rgIntegerDisplacement]
    rfl
  by_cases hactive : l.1.val % 2 = 0 ∧ m.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1 = infraredLabelFlavor m.1
  · obtain ⟨hsum, hL1⟩ := hspatial (infraredLabelFlavor l.1) a b hn
    let g := fun x : ℤ × ℤ => shellMultiPartial
      (shellInverseFourierInterpolation (G (infraredLabelFlavor l.1))) (a, b) (x.1, x.2)
    have hvalue (x : ℤ × ℤ) :
        ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ = ‖g x‖ := by
      rw [hpair x hactive]
      simp [g]
    have hweight (x : ℤ × ℤ) :
        jetKernelOneStepLineWeight (c / 2) s x ≤
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
      unfold jetKernelOneStepLineWeight
      apply Real.exp_le_exp.mpr
      have hdist : ‖rgIntegerDisplacement x‖ ≤ momentumNorm (x.1, x.2) := by
        simpa [rgIntegerDisplacement] using momentumProductNorm_le (x.1, x.2)
      have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist hs.le)
      exact mul_le_mul_of_nonneg_left hroot
        (div_nonneg (le_of_lt hc) (by norm_num))
    have hterm (x : ℤ × ℤ) :
        ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (c / 2) s x ≤
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ := by
      rw [hvalue x]
      calc
        ‖g x‖ * jetKernelOneStepLineWeight (c / 2) s x =
            jetKernelOneStepLineWeight (c / 2) s x * ‖g x‖ := by ring
        _ ≤ Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (hweight x) (norm_nonneg _)
    have hline : Summable (fun x : ℤ × ℤ =>
        ‖(sourceRGShellPairing D G).value (l, x) (m, 0)‖ *
          jetKernelOneStepLineWeight (c / 2) s x) :=
      hsum.of_nonneg_of_le
        (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hterm
    refine ⟨hline, ?_⟩
    calc
      _ ≤ ∑' x : ℤ × ℤ,
          Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖g x‖ :=
        hline.tsum_le_tsum hterm hsum
      _ = infraredWeightedL1 s c g := by rfl
      _ ≤ C * s ^ (a + b) / s := hL1
      _ = C * s ^ n / s := by rw [hab]
  · constructor
    · simpa [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, hactive] using
          (summable_zero : Summable (fun _ : ℤ × ℤ => (0 : ℝ)))
    · simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, if_neg hactive, norm_zero, zero_mul, tsum_zero]
      exact div_nonneg (mul_nonneg hC (pow_nonneg hs.le _)) hs.le

/-- Annular Gevrey jets give tree shell control, with a bound on the
displacement of the same residual Gram vectors (the proof of Proposition 5.31 [`prop:source-flow-bound`]).
The shell constants are uniform in the scale and multiplier. -/
theorem sourceRGShellPairing_treeControlWithDisplacement_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        ∃ S : JetKernelTreeShellControl (sourceRGShellPairing D G) κ
            (infraredScale D.shell j) c₁ cΓ,
          S.HasDisplacementBound (2 * ‖jetAdaptedMomentumInverse D‖ * infraredScale D.shell j) := by
  obtain ⟨C, c, hC, hc, hspatial⟩ := shellMultiplier_uniform_spatial_through_four D A B hA hB
  let R := adaptedRescaledSupportRadius D
  let Bm := A * ((volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal + 1)
  have hBm : 0 < Bm := by dsimp [Bm]; positivity
  let K := 2 * ‖jetAdaptedMomentumInverse D‖ + 1
  have hK : 1 ≤ K := by dsimp [K]; have := norm_nonneg (jetAdaptedMomentumInverse D); linarith
  refine ⟨c / 2, C, ((2 * Real.pi) ^ 2)⁻¹ * Bm * K ^ 4, by positivity, hC,
    by positivity, ?_⟩
  intro j G hG hsupp hjets
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hGc (w : Fin 2) : HasCompactSupport (G w) :=
    hasCompactSupport_of_support_adaptedAnnulus D j (hsupp w)
  have hzero (w : Fin 2) (q : ℝ × ℝ) (hq : q ∉ adaptedInfraredMomentumAnnulus D j) :
      G w q = 0 :=
    Function.notMem_support.mp (fun h => hq (hsupp w h))
  have hmass (w : Fin 2) : ∫ q, ‖G w q‖ ≤ Bm * s := by
    rw [shellRescaledMultiplier_integral_norm (G w) s hs]
    have hsm := shellRescaledMultiplier_contDiff (hG w) s
    have hsup := shellRescaledMultiplier_support_ball D j (hsupp w)
    have hbound := infraredDirectionalJet_integral_le hsm (1, 0) 0
      (isCompact_closedBall (0 : ℝ × ℝ) R) hsup A hA.le (fun q => by
        simpa [infraredDirectionalJet, shellMultiPartial, shellPartialXIterate,
          shellPartialYIterate] using hjets w q 0 0)
    change (∫ q, ‖shellRescaledMultiplier (G w) s q‖) ≤
      A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal at hbound
    calc
      s * ∫ q, ‖shellRescaledMultiplier (G w) s q‖ ≤
          s * (A * (volume (Metric.closedBall (0 : ℝ × ℝ) R)).toReal) :=
        mul_le_mul_of_nonneg_left hbound hs.le
      _ ≤ s * Bm := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        dsimp [Bm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hA.le
      _ = Bm * s := by ring
  have hline := sourceRGShellPairing_lineControl_of_spatial D j G hG hGc C c hC.le hc
    (fun w a b hab => hspatial j (G w) (hG w) (hsupp w) (hjets w) a b hab)
  exact sourceRGShellPairing_treeControlWithDisplacement_of_massLine D j G
    (fun w => (hG w).continuous) hGc hzero Bm K (c / 2) C hBm hK
    (div_pos hc (by norm_num)).le hC le_rfl hmass hline

/-- **Generic shell control.** A shell multiplier supported in the adapted
annulus `s/2 ≤ |A q| ≤ 2s`, smooth, with rescaled factorial-square jets
`‖∂^{(a,b)} (u ↦ s g(s u))‖ ≤ A B^{a+b} ((a+b)!)²`, has the primitive tree-shell
control of `lem:infrared-covariance` with constants `κ, c₁, cΓ` depending only
on `A, B` and the adapted chart `D` — uniformly in the scale index and in the
multiplier (Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem sourceRGShellPairing_treeControl_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D G) κ
          (infraredScale D.shell j) c₁ cΓ) := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, h⟩ :=
    sourceRGShellPairing_treeControlWithDisplacement_of_rescaledJets D A B hA hB
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ?_⟩
  intro j G hG hsupp hjets
  obtain ⟨S, _⟩ := h j G hG hsupp hjets
  exact ⟨S⟩

/-- `SourceRGShellBounds` (support, tree-shell control, and
smoothness of every finite order) for every smooth multiplier on the adapted
annulus with the given rescaled factorial-square jets, with constants
uniform in the scale and the multiplier (Theorem 5.17 [`thm:conditional-renormalized-trees`]; Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem sourceRGShellBounds_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        SourceRGShellBounds D j κ c₁ cΓ G := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, h⟩ :=
    sourceRGShellPairing_treeControl_of_rescaledJets D A B hA hB
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, ?_⟩
  intro j G hG hsupp hjets
  exact ⟨⟨hsupp, h j G hG hsupp hjets⟩, fun w => contDiff_infty.mp (hG w)⟩

end TiltedIsing.Impl.RG

/-!
## `sourceRGShellPairing_treeControl_of_rescaledJets`

```lean
theorem sourceRGShellPairing_treeControl_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (j : ℕ) (G : Fin 2 → ℝ × ℝ → ℂ),
        (∀ w, ContDiff ℝ ∞ (G w)) →
        (∀ w, Function.support (G w) ⊆ adaptedInfraredMomentumAnnulus D j) →
        (∀ w, ShellRescaledGevreyJets (G w) (infraredScale D.shell j) A B) →
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D G) κ
          (infraredScale D.shell j) c₁ cΓ)
```

* Source: the proof of Lemma 5.18 [`lem:infrared-covariance`], applied to
  an arbitrary shell multiplier.
* Quantifier order: the adapted chart `D` and the jet constants `A, B` first;
  then `κ, c₁, cΓ` (depending only on `D, A, B`); then every scale index `j`
  and every multiplier pair `G` with the three hypotheses. Uniform in `j`
  and in `G`.
* Hypotheses (all on the multiplier, none on the source theorem): smoothness,
  support in the adapted annulus `s/2 ≤ |A q| ≤ 2s`, and factorial-square
  jets `‖∂^{(a,b)}(u ↦ s G(s u))‖ ≤ A B^{a+b} ((a+b)!)²`, i.e.
  `|∂^α G| ≤ A B^{|α|} (|α|!)² s^{-1-|α|}`.
* Gram part (`sourceRGShellPairing_treeControl_of_massLine`): the Gram vectors
  are the jet-modulated annular `L²` factors `e^{iqx} q^m |G|^{1/2}` and
  `e^{iqy} q^{m'} sgn(G)|G|^{1/2}`; they need only the annular mass
  `∫|G| ≤ A vol(B_R) s` and `|q| ≤ 2‖A⁻¹‖ s` on the annulus, so
  `cΓ = (2π)^{-2} A (vol B_R + 1) (2‖A⁻¹‖+1)^4`.
* Line part: stretched-exponential Fourier decay of `q^α` times the rescaled
  multiplier (`infrared_fourierIntegral_uniform_decay`, the integration by
  parts with factorial-square jets), the dilation `s^{1+|α|}`, and the
  lattice sum `infraredWeightedL1_le_of_decay`; `κ = c/2`.
* Why factorial-square jets and not finitely many derivatives: `M`
  derivatives give only `|ĝ(x)| ≤ C s (1+s|x|)^{-M}`, which does not control
  the line weight `exp(κ√(s|x|))` for any `κ > 0` required by
  `JetKernelTreeShellControl` and `SourceRGShellBounds`.
-/

end

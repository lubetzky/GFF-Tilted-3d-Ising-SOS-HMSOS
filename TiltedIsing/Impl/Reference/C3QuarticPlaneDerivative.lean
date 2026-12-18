-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticLimit
import TiltedIsing.Impl.Reference.C3QuarticDepthDerivative
import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # First coupling derivative of the normalized plane quartic -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock GMT20Parameters

/-- A locally uniform limit of the actual finite-period quartic readouts
transports their unit derivative to the normalized plane readout. Only the
incoming kinetic derivatives through the chosen stop are needed. -/
theorem packet7C3ComplexQuartic_analytic_hasDerivAt_of_planeReadouts
    (G : AdaptedInfraredCutoffData) (j : ℕ) {r : ℝ} (hr : 0 < r)
    (Q : ℂ → ℂ)
    (hData :
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V (k : ℕ) (g : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k
      let z (k : ℕ) (g : ℂ) := P.scalarRatio (limitLocalValues c (V k g))
      let q (L : ℝ) (g : ℂ) := quarticKernel c L (V j g L)
      (∀ k ≤ j, AnalyticOnNhd ℂ (z k) (ball 0 r)) ∧
      (∀ g ∈ ball (0 : ℂ) r, 1 + z j g ≠ 0) ∧
      (∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (q L) (ball 0 r)) ∧
      TendstoLocallyUniformlyOn q Q atTop (ball 0 r)) :
    AnalyticOnNhd ℂ (packet7C3ComplexQuartic G j) (ball 0 r) ∧
      HasDerivAt (packet7C3ComplexQuartic G j) 1 0 := by
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V (k : ℕ) (g : ℂ) := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g k
  let z (k : ℕ) (g : ℂ) := P.scalarRatio (limitLocalValues c (V k g))
  let q (L : ℝ) (g : ℂ) := quarticKernel c L (V j g L)
  obtain ⟨hz, hzGuard, hDiff, hLimit⟩ :
      (∀ k ≤ j, AnalyticOnNhd ℂ (z k) (ball 0 r)) ∧
      (∀ g ∈ ball (0 : ℂ) r, 1 + z j g ≠ 0) ∧
      (∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (q L) (ball 0 r)) ∧
      TendstoLocallyUniformlyOn q Q atTop (ball 0 r) := hData
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hA := (hLimit.differentiableOn hDiff isOpen_ball).analyticOnNhd isOpen_ball
  have hq0 (L : ℝ) : q L 0 = 0 := by
    change quarticKernel c L (V j 0 L) = 0
    rw [show V j 0 = fun _ => 0 from gmt20NativePotential_zero P packet7C3UVProfile c packet7Gaussian j]
    simp [quarticKernel]
  have hQ0 : Q 0 = 0 := tendsto_nhds_unique (hLimit.tendsto_at h0)
    (tendsto_const_nhds.congr fun L => (hq0 L).symm)
  have hkin (k : ℕ) (hk : k < j) : DifferentiableAt ℂ (z k) 0 :=
    (hz k hk.le 0 h0).differentiableAt
  have hFin : ∀ᶠ L : ℝ in atTop, HasDerivAt (q L) 1 0 := by
    filter_upwards [packet7C3WardNativeDepth_hasDerivAt_on_large_periods_of_kinetic G j hkin]
      with L hL
    obtain ⟨A, hA, _, hQuartic⟩ := hL
    classical
    let φ : Alg (irDim c L) →ₗ[ℂ] ℂ :=
      if h : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L then
        ((L : ℂ)^6) • (basis _).coord (packet7C3QuarticSupport c L (0,0) h)
      else 0
    have hφ (U : Alg (irDim c L)) : φ U = quarticKernel c L U := by
      unfold φ quarticKernel
      split_ifs <;> rfl
    have h := (hA φ).congr_of_eventuallyEq
      (Eventually.of_forall fun g => (hφ (V j g L)).symm)
    rwa [hφ, hQuartic] at h
  have hD : deriv Q 0 = 1 :=
    tendsto_nhds_unique ((hLimit.deriv hDiff isOpen_ball).tendsto_at h0)
      (tendsto_const_nhds.congr' (hFin.mono fun _ h => h.deriv.symm))
  have hQD : HasDerivAt Q 1 0 := by
    rw [← hD]
    exact (hA 0 h0).differentiableAt.hasDerivAt
  have hz0 : z j 0 = 0 := by
    change P.scalarRatio (limitLocalValues c (V j 0)) = 0
    rw [show V j 0 = fun _ => 0 from gmt20NativePotential_zero P packet7C3UVProfile c packet7Gaussian j,
      limitLocalValues_zero]
    change -(0 : ℂ) / (P.sqrtDisc : ℂ) = 0
    simp
  let F (g : ℂ) := Q g / (1 + z j g)^2
  have hEq (g : ℂ) (hg : g ∈ ball 0 r) : F g = packet7C3ComplexQuartic G j g := by
    change Q g / (1 + z j g)^2 = (limUnder atTop (fun L => q L g)) / (1 + z j g)^2
    rw [(hLimit.tendsto_at hg).limUnder_eq]
  have hDen : AnalyticOnNhd ℂ (fun g => (1 + z j g)^2) (ball 0 r) :=
    fun g hg => (analyticAt_const.add (hz j le_rfl g hg)).pow 2
  refine ⟨?_, ?_⟩
  · intro g hg
    apply ((hA g hg).div (hDen g hg) (pow_ne_zero _ (hzGuard g hg))).congr
    filter_upwards [isOpen_ball.mem_nhds hg] with x hx
    exact hEq x hx
  · have hFD : HasDerivAt F 1 0 := by
      have h := hQD.fun_div ((hDen 0 h0).differentiableAt.hasDerivAt) (pow_ne_zero _ (hzGuard 0 h0))
      simpa [F, hz0, hQ0] using h
    apply hFD.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact (hEq x hx).symm

end TiltedIsing.Impl.Reference

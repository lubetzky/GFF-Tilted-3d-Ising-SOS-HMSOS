-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
public import TiltedIsing.Impl.RG.RouteBReferenceUVSourceSlice

public import TiltedIsing.Impl.RG.RouteBReferenceUVVacuum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # Resumming the finite-cutoff scalar at a fixed coupling -/

public section

open Filter Metric
open scoped NNReal ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- A summable symmetric connected vacuum series gives the mixed
derivative of the actual finite log ratio. The principal branch
is evaluated on a neighborhood of the source origin at the selected coupling. -/
theorem packet9UVScalarDFAt_hasSum_of_symmetricVacuumSeries
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    {R : ℝ≥0} (hg : ‖(g : ℂ)‖₊ < R) (δ : ℝ) (hδ : 0 < δ)
    (p : FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ)
    (hSum : Summable (fun n => ‖p n‖ * (R : ℝ)^n))
    (hSym : ∀ n (z : Fin n → ℂ × (Fin m → ℂ)) (σ : Equiv.Perm (Fin n)), p n (z ∘ σ) = p n z) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    (∀ n (z : ℂ × (Fin m → ℂ)), p n (fun _ => z) = (basis _).coord ∅
      (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L (stepLogCoefficient C
        (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
          gmt20SignedUVSourceTerm P packet7C3UVProfile L N F ((δ : ℂ) • z.2))) n))) →
    HasSum (fun r => ((m.factorial : ℂ) * ((m+r).choose r : ℂ)) *
      p (m+r) (fun i => Sum.elim (fun _ => ((g : ℂ), 0)) (fun j => (0, (δ : ℂ)⁻¹ • Pi.single j 1))
        ((finSumFinEquiv.trans (finCongr (Nat.add_comm r m))).symm i)))
      (packet9UVScalarDFAt D g J L N) := by
  intro P c F C hDiag
  let E := ℂ × (Fin m → ℂ)
  let x : E := ((g : ℂ), 0)
  let T : (Fin m → ℂ) →L[ℂ] E := (0 : (Fin m → ℂ) →L[ℂ] ℂ).prod
    ((δ : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin m → ℂ))
  have hx : ‖x‖₊ < R := by
    change ‖((g : ℂ), (0 : Fin m → ℂ))‖₊ < R
    rwa [Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
  have hR : (0 : ℝ≥0∞) < R := ENNReal.coe_pos.mpr (zero_le.trans_lt hx)
  have hr : (R : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm hSum
  have hBall : HasFPowerSeriesOnBall p.sum p 0 R :=
    (p.hasFPowerSeriesOnBall (hR.trans_le hr)).mono hR hr
  let f (t : Fin m → ℂ) := p.sum (x + T t)
  have hxball : x ∈ Metric.eball (0 : E) R := mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr hx)
  have hAt : x + T 0 ∈ Metric.eball (0 : E) R := by
    simpa only [map_zero, add_zero] using hxball
  have hf : AnalyticAt ℂ f 0 := by
    have hA : AnalyticAt ℂ (fun t => x + T t) 0 := analyticAt_const.add (T.analyticAt 0)
    change AnalyticAt ℂ (p.sum ∘ fun t => x + T t) 0
    exact AnalyticAt.comp (f := fun t => x + T t) (hBall.analyticAt_of_mem hAt) hA
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hT (t : Fin m → ℂ) : (δ : ℂ) • (x + T t).2 = t := by
    change (δ : ℂ) • ((0 : Fin m → ℂ) + (δ : ℂ)⁻¹ • t) = _
    rw [zero_add, smul_smul, mul_inv_cancel₀ hδ', one_smul]
  let W (t : Fin m → ℂ) := scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian
    (g : ℂ) F L N t)
  have hW (t : Fin m → ℂ) (ht : x + T t ∈ Metric.eball (0 : E) R) :
      W t = Complex.exp (f t) := by
    have hs := p.summable_norm_apply (Metric.eball_subset_eball hr ht)
    have hD n := hDiag n (x + T t)
    have hgAt : (x + T t).1 = (g : ℂ) := add_zero _
    simp only [hT, hgAt] at hD
    have hv := packet9UV_signedVacuum_eq_exp_of_scalarOrders D (g : ℂ) L N F t
      (hs.congr (fun n => congrArg norm (hD n)))
    refine hv.trans (congrArg Complex.exp (tsum_congr fun n => ?_))
    exact (hD n).symm
  have hW₀ := hW 0 (by simpa only [map_zero, add_zero] using hxball)
  have hNear : packet9UVScalarFunN D g J L N =ᶠ[𝓝 0]
      (fun t => f t - f 0) := by
    have hCont : ContinuousAt (fun t => x + T t) 0 := continuousAt_const.add T.continuous.continuousAt
    have hMem := hCont.eventually_mem (Metric.isOpen_eball.mem_nhds hAt)
    have hDiff : ContinuousAt (fun t => f t - f 0) 0 :=
      hf.continuousAt.sub continuousAt_const
    have hIm : ContinuousAt (fun t => (f t - f 0).im) 0 :=
      Complex.continuous_im.continuousAt.comp hDiff
    have hLow : ∀ᶠ t in 𝓝 0, -Real.pi < (f t - f 0).im :=
      continuousAt_const.eventually_lt hIm (by simp [Real.pi_pos])
    have hHigh : ∀ᶠ t in 𝓝 0, (f t - f 0).im < Real.pi :=
      hIm.eventually_lt continuousAt_const (by simp [Real.pi_pos])
    filter_upwards [hMem, hLow, hHigh] with t ht hlo hhi
    change Complex.log (W t / W 0) = _
    rw [hW t ht, hW₀, ← Complex.exp_sub, Complex.log_exp hlo hhi.le]
  have hDerivative :
      packet9UVScalarDFAt D g J L N =
        gmt20MixedDerivative f := by
    unfold packet9UVScalarDFAt gmt20MixedDerivative
    rw [(hNear.iteratedFDeriv ℂ m).eq_of_nhds]
    change iteratedFDeriv ℂ m (f - fun _ => f 0) 0 _ = _
    rw [iteratedFDeriv_sub_apply (hf.contDiffAt (n := (m : ℕ))) contDiffAt_const,
      iteratedFDeriv_const_of_ne hm.ne']
    simp only [Pi.zero_apply, sub_zero]
  rw [hDerivative]
  exact packet9UV_mixedDerivative_slice_hasSum_of_symmetricSeries hx T hBall hSym

end TiltedIsing.Impl.RG.Weak51
end

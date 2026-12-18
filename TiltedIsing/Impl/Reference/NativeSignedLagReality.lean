-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVSourceReflection
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import TiltedIsing.Impl.Reference.NativeColumnEvolution
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! # Reality of the signed lag limit -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 TwoBlock GMT20Parameters

private theorem im_eq_zero_of_eventually_real {F : ℝ → ℂ} {a : ℂ}
    (hF : Tendsto F atTop (𝓝 a)) (hReal : ∀ᶠ L in atTop, (F L).im = 0) : a.im = 0 :=
  tendsto_nhds_unique ((Complex.continuous_im.tendsto a).comp hF)
    (tendsto_const_nhds.congr' (hReal.mono fun _ h => h.symm))

/-- On each selected chart, real divisors imply reality of every signed
lag limit on the intersection of the UV disc and the two transfer
symmetry discs. The UV producer supplies the source restart and the
limit of the uncalibrated outgoing density on that set. -/
theorem selectedNativeLag_im_eq_zero_of_divisors_and_column_limits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    ∃ d > 0, ∀ (g : ℝ), |g| < d →
      (∀ j, (nativeDivisor D g j).im = 0) →
      ∀ (w : ℤˣ) (j l : ℕ) {K : ℂ},
        Tendsto (fun L : ℝ => nativeBirthColumn D g w L j (j-l) +
          if l = j then nativeInitialColumn D g w L j else 0) atTop (𝓝 K) →
        K.im = 0 := by
  intro D
  obtain ⟨dUV, A, hdUV, _, hUV⟩ := selectedNativeUVInteraction_probe_tendsto P i
  obtain ⟨γq, hγq, hQ⟩ := nativeReceivingTransfer_quarterTurn D
  obtain ⟨γc, hγc, hC⟩ := nativeReceivingTransfer_conjugateReflect_of_realRatios D
  let c := packet7InitialRadius D
  let disc := (packet7C3Parameters D).discriminant
  have hDisc : 0 < disc := (packet7C3Parameters D).discriminant_pos
  let γ := min γq γc
  let d := min dUV (γ * disc)
  refine ⟨d, lt_min hdUV (mul_pos (lt_min hγq hγc) hDisc), ?_⟩
  intro g hg hDiv w j l K hK
  have hgUV : (g : ℂ) ∈ Metric.ball 0 dUV := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hg.trans_le (min_le_left ..)
  have hgTransfer : ‖(g : ℂ) / (disc : ℂ)‖ < γ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hDisc]
    exact (div_lt_iff₀ hDisc).mpr (hg.trans_le (min_le_right ..))
  obtain ⟨H, p, hH, hp, _⟩ := hUV g hgUV w
  have hGuards : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ c/2*L ∧
      ((0 : ℤ), (0 : ℤ)) ∈ irModes c L := by
    filter_upwards [eventually_nativeColumn_cornerGuards D 0 (zero_lt_one' ℝ)] with L hL
    refine ⟨hL.1, ?_, (hL.2.2.1 (0,0) (by simp)).1⟩
    simpa only [pow_zero, inv_one, one_mul] using hL.2.1.le
  let Y (L : ℝ) := gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
    c packet7Gaussian g w w 0 L
  have hProbe : Tendsto (fun L : ℝ => nativeSourceProbe c L (0,0) w w (Y L)) atTop
      (𝓝 (1+p)) := by
    refine (tendsto_const_nhds.add hp).congr' ?_
    filter_upwards [hH, hGuards] with L hHL hG
    rw [show Y L = _ from nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _
        (packet7InitialRadius_pos D) hG.1 w hHL,
      packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one, one_smul, map_add]
    congr 1
    symm
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel_localQuadratic c hG.1 _ _ hG.2.2 w]
    simp
  have hOut : Tendsto (fun L => nativeOutgoingProbe D g w L 0 (Y L)) atTop
      (𝓝 (packet7C3ComplexOutgoingDensity D g 0 w)) := by
    rw [nativeComplexOutgoingDensity_zero_eq_of_uvInteractionLimit D g w H hH hp]
    exact (hProbe.div_const _).congr fun L => by
      simp only [nativeOutgoingProbe, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ac_rfl
  have hCal := im_eq_zero_of_eventually_real hOut (by
    filter_upwards [hH, hGuards] with L hHL hG
    exact nativeOutgoingProbe_sourcePotential_zero_real_of_uvInteractionLimit
      D g w hG.1 hG.2.2 (hDiv 0) hHL)
  apply im_eq_zero_of_eventually_real hK
  filter_upwards [hH, hGuards] with L hHL hG
  have hRatios (k : ℕ) : (nativeStepRatio D g k).im = 0 := by
    simpa [nativeDivisor, nativeStepRatio, Complex.add_im] using hDiv k
  have hQT := hQ g (hgTransfer.trans_le (min_le_left ..)) L hG.1 hG.2.1
  have hCT (k) := hC g (hgTransfer.trans_le (min_le_right ..)) L hG.1 hG.2.1 k
    (fun n _ => hRatios n)
  have hBirth := nativeBirthColumn_im_eq_zero_of_transfer_symmetries
    D g w hG.1 hG.2.2 hDiv hQT hCT
  have hInitial := nativeInitialColumn_im_eq_zero_of_uvInteractionLimit_and_symmetries
    D g w hG.1 hG.2.2 hDiv hCal hHL hQT hCT
  rw [Complex.add_im, hBirth]
  split_ifs <;> simp [hInitial]

/-- Holomorphy extends signed lag reality from the chart-dependent
symmetry neighborhood to the whole real diameter of the given disc. -/
theorem selectedNativeLag_im_eq_zero_on_disc_of_column_limits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (w : ℤˣ) (j l : ℕ) {d : ℝ} (hd : 0 < d) (K : ℂ → ℂ)
    (hDiff : DifferentiableOn ℂ K (Metric.ball 0 d)) :
    let D := packet7C3SelectedChart P i
    (∀ g : ℝ, |g| < d → ∀ k, (nativeDivisor D g k).im = 0) →
    (∀ g : ℝ, |g| < d →
      Tendsto (fun L : ℝ => nativeBirthColumn D g w L j (j-l) +
        if l = j then nativeInitialColumn D g w L j else 0) atTop (𝓝 (K g))) →
    ∀ g : ℝ, |g| < d → (K g).im = 0 := by
  intro D hDiv hK
  obtain ⟨d₀, hd₀, hReal⟩ := selectedNativeLag_im_eq_zero_of_divisors_and_column_limits P i
  have hGerm : (fun g : ℝ => (K g).im) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hd hd₀)] with g hg
    have hg' : |g| < min d d₀ := by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hg
    exact hReal g (hg'.trans_le (min_le_right ..)) (hDiv g (hg'.trans_le (min_le_left ..)))
      w j l (hK g (hg'.trans_le (min_le_left ..)))
  have hAnalytic : AnalyticOnNhd ℝ (fun g : ℝ => (K g).im) (Metric.ball 0 d) := by
    intro g hg
    have hg' : (g : ℂ) ∈ Metric.ball 0 d := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using hg
    exact (Complex.imCLM.analyticAt _).comp
      (((hDiff.analyticOnNhd Metric.isOpen_ball) _ hg').restrictScalars.comp
        (Complex.ofRealCLM.analyticAt g))
  have hEq := hAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℝ) d).isPreconnected (Metric.mem_ball_self hd) hGerm
  intro g hg
  exact hEq (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hg)

end TiltedIsing.Impl.Reference.Packet7R1

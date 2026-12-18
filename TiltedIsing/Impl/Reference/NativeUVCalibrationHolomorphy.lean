-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeUVUniformProbe
import TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import TiltedIsing.Impl.Reference.C3QuarticLocalUniform
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.ReceivingRows
import Mathlib.Tactic

/-! # Analyticity of the actual initial calibration -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The initial calibration is holomorphic and nonzero on a single disc,
before the chart and chirality. -/
theorem selectedNativeInitialCalibration_analyticOnNhd_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ w : ℤˣ, AnalyticOnNhd ℂ (fun g => packet7C3ComplexOutgoingDensity D g 0 w) (ball 0 d) ∧
        ∀ g ∈ ball (0 : ℂ) d, packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 := by
  obtain ⟨a, ha, hFinite⟩ := selectedNativeUVSource_readout_analyticOnNhd_on_disc P
  obtain ⟨b₀, A, hb₀, hA, hBound⟩ := selectedNativeUVInteraction_probe_le_on_disc P
  obtain ⟨p, _, hp, _, hLimit⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  obtain ⟨z, hz, hRatio⟩ := selectedNativeInitialRatio_differentiableOn_disc P
  obtain ⟨q, hq, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  let R := min a (min b₀ (min p (min z q)))
  have hR : 0 < R := lt_min ha (lt_min hb₀ (lt_min hp (lt_min hz hq)))
  refine ⟨R/2, half_pos hR, ?_⟩
  intro i D w
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let F (L : ℝ) (g : ℂ) := nativeSourceProbe c L (0,0) w w
    (gmt20NativeSourcePotential Q packet7C3UVProfile c packet7Gaussian g w w 0 L)
  let G (g : ℂ) := limUnder atTop (fun L => F L g)
  have hSub (d : ℝ) (hd : R ≤ d) : ball (0 : ℂ) (R/2) ⊆ ball 0 d :=
    ball_subset_ball ((half_le_self hR.le).trans hd)
  have hFree g L (hL : 0 < L) (hn : ((0 : ℤ),(0 : ℤ)) ∈ irModes c L) H
      (hH : NativeUVInteractionLimit Q packet7C3UVProfile packet7Gaussian g c L w H) :
      F L g = 1 + nativeSourceProbe c L (0,0) w w H := by
    have ht : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
    have hc : 0 < c := by linarith
    unfold F
    rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit Q packet7C3UVProfile
      packet7Gaussian g hc hL w hH, packet7C3_bareField_eq_one, Complex.ofReal_one,
      inv_one, one_smul, map_add]
    congr 1
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel_localQuadratic c hL _ _ hn w]
    simp
  have hM : ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (F L) (ball 0 R) ∧
      ∀ g ∈ ball (0 : ℂ) R, ‖F L g‖ ≤ 1 + A*R := by
    filter_upwards [hFinite i, hBound i, eventually_nativeSeedTrim_periodGuards D 0]
      with L hFin hB hPer
    obtain ⟨hL, _, hn, _, _⟩ := hPer
    refine ⟨((hFin w).2 _).differentiableOn.mono (ball_subset_ball (by dsimp [R]; simp)), ?_⟩
    intro g hg
    obtain ⟨H,hH,hM⟩ := hB g (ball_subset_ball (by dsimp [R]; simp) hg) w
    rw [hFree g L hL hn H hH]
    exact (norm_add_le _ _).trans (add_le_add (by simp) (hM.trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hA.le)))
  have hPoint (g : ℂ) (hg : g ∈ ball (0 : ℂ) R) :
      Tendsto (fun L => F L g) atTop (𝓝 (G g)) := by
    obtain ⟨H,u,hH,hLim,_⟩ := hLimit i g (ball_subset_ball (by dsimp [R]; simp) hg) w
    have hP : Tendsto (fun L => F L g) atTop (𝓝 (1+u)) := by
      refine (tendsto_const_nhds.add hLim).congr' ?_
      filter_upwards [hH, eventually_nativeSeedTrim_periodGuards D 0] with L hH hPer
      obtain ⟨hL, _, hn, _, _⟩ := hPer
      exact (hFree g L hL hn (H L) hH).symm
    rw [show G g = 1+u from hP.limUnder_eq]
    exact hP
  have hAnalytic : AnalyticOnNhd ℂ G (ball 0 (R/2)) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact (packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded hR (by positivity)
      hM hPoint).differentiableOn (hM.mono fun L h =>
        h.1.mono (ball_subset_ball (half_le_self hR.le))) isOpen_ball
  have hGuard' g (hg : g ∈ ball (0 : ℂ) (R/2)) :=
    hGuard i w g (hSub q (by dsimp [R]; simp) hg)
  refine ⟨?_, fun g hg => (hGuard' g hg).2.1⟩
  intro g hg
  have hz' := ((hRatio i).analyticOnNhd isOpen_ball) g (hSub z (by dsimp [R]; simp) hg)
  have hDiv : AnalyticAt ℂ (fun g => nativeDivisor D g 0) g := analyticAt_const.add hz'
  refine ((hAnalytic g hg).div hDiv (hGuard' g hg).1).congr ?_
  exact Eventually.of_forall fun x => (complexOutgoingDensity_eq_probe_divisor D x 0 w
    (by simp [gmt20NativeField, packet7C3_bareField_eq_one])).symm

end TiltedIsing.Impl.Reference.Packet7R1

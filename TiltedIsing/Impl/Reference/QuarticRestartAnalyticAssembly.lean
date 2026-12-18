-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelection
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.Geometric
import TiltedIsing.Impl.Reference.C3QuarticLocalUniform
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import TiltedIsing.Impl.Reference.PositionUVKineticDiscBound
import TiltedIsing.Impl.Reference.NativeKineticDiscStep
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticLimit
import TiltedIsing.Impl.Reference.SelectedCausalQuarticDefect
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.C3QuarticPlaneDerivative
import TiltedIsing.Impl.Reference.C3QuarticRealSlice
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Restart analyticity from the bounded positive-depth meshes -/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The UV quartic is supplied by its analytic limit. The bounded
positive-depth readouts determine the other quartics on the same disc
and supply their unit derivatives and reality. -/
theorem selectedNativeQuarticRestartEstimates_of_uniformPositiveReadouts_and_signedEndpoints
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S η : ℝ, 0 < S ∧ 0 < η ∧
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
    ∀ {d F : ℝ}, 0 < d → 0 ≤ F →
    let D := packet7C3SelectedChart P
    let c i := packet7InitialRadius (D i)
    let V i j g L := gmt20NativePotential (packet7C3Parameters (D i))
      packet7C3UVProfile (c i) packet7Gaussian g j L
    let K i j L g := nativeKineticTestTwo (c i) L (V i j g L)
    let Q i j L g := quarticKernel (c i) L (V i j g L)
    (∀ i j, ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
      ‖K i (j+1) L g‖ ≤ M ∧ ‖Q i (j+1) L g‖ ≤ M ∧ nativeReceivingVacuum (D i) g L j ≠ 0) →
    (∀ i j g, g ∈ ball (0 : ℂ) d → LocalValuesConverge (c i) (V i (j+1) g)) →
    (∀ i j g, g ∈ ball (0 : ℂ) d → ‖nativeStepRatio (D i) g j‖ ≤ min η (1/2)) →
    (∀ i g, g ∈ ball (0 : ℂ) d → ‖nativeStepRatio (D i) g 0‖ ≤ F * ‖g‖) →
    (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j,
      let q k := packet7C3ComplexQuartic (D i) k g
      let z := nativeStepRatio (D i) g
      ‖z (j+1) - criticalComplexPrefixScalar (D i) j (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*decay (3/4)^j ∧
      ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta (D i) j
        (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*decay (3/4)^j) →
    Packet7C3NativeQuarticRestartEstimates D := by
  obtain ⟨S₁,e,η,hS₁,he,hη,hDefect⟩ := selectedNativeQuartic_halfRate_of_guardedEndpointForcing support hsupport
  obtain ⟨S₀,hS₀,hUV⟩ := packet7C3Selected_zeroStop_real_on_disc support hsupport
  refine ⟨min S₁ S₀,η,lt_min hS₁ hS₀,hη,?_⟩
  intro W b s P hs d F hd hF D c V K Q hRead hLocal hRatio hZ₀ hEndpoint
  obtain ⟨R,A,hR,hA,hSeed⟩ := hUV W s b P (hs.trans (min_le_right ..))
  obtain ⟨a,ha,hAnalytic⟩ := selectedNativeUV_readout_analyticOnNhd_on_disc P
  obtain ⟨m,hm,hBound₀⟩ := selectedNativeUV_kineticTest_bounded_on_disc P
  let lo := s.val / (4*(1+b*s.val))
  let widths := Icc lo (1/2 : ℝ)
  have hlo : 0 < lo := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hWidths : widths ⊆ Ioi 0 := fun _ hw => hlo.trans_le hw.1
  obtain ⟨γ,_,hγ,_,hKinUV⟩ := nativeOrdinaryUVRestart_kinetic_on_compact widths isCompact_Icc hWidths
  let r := min d (min a (min m (γ*s.val^2)))
  have hr : 0 < r := lt_min hd (lt_min ha (lt_min hm (mul_pos hγ (pow_pos s.property 2))))
  have hrd : ball (0 : ℂ) r ⊆ ball 0 d := ball_subset_ball (min_le_left ..)
  have hSmall i j g (hg : g ∈ ball (0 : ℂ) r) :=
    (hRatio i j g (hrd hg)).trans (min_le_right ..)
  have hBound i j : ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ‖K i j L g‖ ≤ M := by
    cases j with
    | zero =>
      obtain ⟨M,hM,hB⟩ := hBound₀ i
      exact ⟨M,hM,hB.mono fun _ h g hg => h g (ball_subset_ball (by dsimp [r]; simp) hg)⟩
    | succ j =>
      obtain ⟨M,hM,hB⟩ := hRead i j
      exact ⟨M,hM,hB.mono fun _ h g hg => (h g (hrd hg)).1⟩
  have hLim i j g (hg : g ∈ ball (0 : ℂ) r) : ∃ k, Tendsto (fun L => K i j L g) atTop (𝓝 k) := by
    cases j with
    | zero =>
      obtain ⟨J,_,hJ⟩ := hKinUV (D i) (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
      have hG : ‖g / ((packet7C3Parameters (D i)).discriminant : ℂ)‖ < γ :=
        (norm_selected_div_discriminant_le P i g).trans_lt
        ((div_lt_iff₀ (pow_pos s.property 2)).2 ((mem_ball_zero_iff.mp hg).trans_le (by dsimp [r]; simp)))
      refine ⟨J g,?_⟩
      simp only [K, nativeKineticTestTwo_eq_grad]
      change Tendsto (fun L => ((finiteLocalValues (c i) L
        (gmt20NativeUVRestart (packet7C3Parameters (D i)) packet7C3UVProfile
          (c i) packet7Gaussian g L)).grad 1).2) atTop (𝓝 (J g))
      exact (hJ g hG).1
    | succ j =>
      simpa only [K, nativeKineticTestTwo_eq_grad] using (hLocal i j g (hrd hg)).2.2.1 1
  have hHol i := nativeKinetic_holomorphy_of_uniformVacua_and_bounds (D i) r
    ((hAnalytic i).mono fun _ h l => (h l).mono (ball_subset_ball (by dsimp [r]; simp)))
    (fun j => by obtain ⟨_,_,h⟩ := hRead i j; exact h.mono fun _ hL g hg => (hL g (hrd hg)).2.2)
    (hSmall i) (hBound i) (hLim i)
  have hQpos i j : ∃ M ≥ 0, ∀ᶠ L : ℝ in atTop, DifferentiableOn ℂ (Q i (j+1) L) (ball 0 r) ∧
      ∀ g ∈ ball (0 : ℂ) r, ‖Q i (j+1) L g‖ ≤ M := by
    obtain ⟨M,hM,hB⟩ := hRead i j
    refine ⟨M,hM,?_⟩
    filter_upwards [(hHol i (j+1)).1, hB, eventually_gt_atTop (0 : ℝ),
      wardKinetic_mode_eventually (c i) (by dsimp [c]; linarith [packet7InitialRadius_half_pos (D i)]) (0,0)] with L hA hBL hL hMode
    refine ⟨?_, fun g hg => (hBL g (hrd hg)).2.1⟩
    exact ((hA (packet7C3QuarticLogReadout (c i) L)).differentiableOn).congr
      (fun g _ => (selectedOrdinaryQuarticLogReadout_eq_quarticKernel (c i) L hL hMode _).symm)
  let r' := min (r/2) R
  have hr' : 0 < r' := lt_min (half_pos hr) hR
  have hSub : ball (0 : ℂ) r' ⊆ ball 0 (r/2) := ball_subset_ball (min_le_left ..)
  have hSub' : ball (0 : ℂ) (r/2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  let τ := decay (1/2)
  let σ := decay (3/4)
  refine ⟨r',e,A,F*(1+τ/σ),hr',he,hA,by positivity [decay_pos (3/4), decay_pos (1/2)],?_⟩
  intro i
  have hAll j : AnalyticOnNhd ℂ (packet7C3ComplexQuartic (D i) j) (ball 0 r') ∧
      HasDerivAt (packet7C3ComplexQuartic (D i) j) 1 0 ∧
      ∀ g : ℝ, |g| < r' → (packet7C3Quartic (D i) g j).im = 0 := by
    cases j with
    | zero =>
      exact ⟨(hSeed i).1.mono (ball_subset_ball (min_le_right ..)),(hSeed i).2.1,
        fun g hg => (hSeed i).2.2.2 g (hg.trans_le (min_le_right ..))⟩
    | succ j =>
      obtain ⟨M,hM,hB⟩ := hQpos i j
      let qlim (g : ℂ) := limUnder atTop (fun L => Q i (j+1) L g)
      have hQlim g (hg : g ∈ ball (0 : ℂ) r) :
          Tendsto (fun L => Q i (j+1) L g) atTop (𝓝 (qlim g)) := by
        obtain ⟨q,hq⟩ := (hLocal i j g (hrd hg)).2.2.2
        change Tendsto (fun L => Q i (j+1) L g) atTop (𝓝 q) at hq
        simpa only [qlim, hq.limUnder_eq] using hq
      have hUniform := packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded hr hM hB hQlim
      obtain ⟨hAn,hDer⟩ := packet7C3ComplexQuartic_analytic_hasDerivAt_of_planeReadouts
        (D i) (j+1) (half_pos hr) qlim
        ⟨fun k _ => ((hHol i k).2).mono hSub', fun g hg => by
            change 1 + nativeStepRatio (D i) g (j+1) ≠ 0
            rw [← nativeDivisor_eq_one_add_stepRatio]
            apply ne_zero_of_norm_sub_one_lt_one
            rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
            exact (hSmall i (j+1) g (hSub' hg)).trans_lt (by norm_num),
          hB.mono (fun _ h => h.1.mono hSub'), hUniform⟩
      refine ⟨hAn.mono hSub,hDer,packet7C3Quartic_real_on_disc_of_real_germ (D i) (j+1) hr' (hAn.mono hSub) ?_⟩
      obtain ⟨δ,hδ,hReal⟩ := packet7C3NativeQuartic_real_of_volumeLimits (D i)
      have hDisc : 0 < (packet7C3Parameters (D i)).discriminant :=
        (packet7C3Parameters (D i)).discriminant_pos
      filter_upwards [ball_mem_nhds (0 : ℝ) (lt_min hr (mul_pos hδ hDisc))] with g hg
      have hG : |g| < min r (δ * (packet7C3Parameters (D i)).discriminant) := by
        simpa only [mem_ball_zero_iff, Real.norm_eq_abs] using hg
      have hG' : (g : ℂ) ∈ ball 0 r := by
        simpa only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] using hG.trans_le (min_le_left ..)
      apply hReal g (j+1) (by
        rw [norm_div, Complex.norm_real, Complex.norm_of_nonneg hDisc.le, div_lt_iff₀ hDisc, Real.norm_eq_abs]
        exact hG.trans_le (min_le_right ..))
      · intro k _
        simpa only [K, nativeKineticTestTwo_eq_grad] using hLim i k g hG'
      · exact ⟨qlim g,hQlim g hG'⟩
  refine ⟨fun j => (hAll j).1,fun j => (hAll j).2.1,fun j => (hAll j).2.2,
    fun g hg => (hSeed i).2.2.1 g (ball_subset_ball (min_le_right ..) hg),?_⟩
  intro g hg j hq
  have hg' := hrd (hSub' (hSub hg))
  exact hDefect P (hs.trans (min_le_left ..)) i g j F hF hq
    (fun k _ => (hRatio i k g hg').trans (min_le_left ..)) (hZ₀ i g hg')
    (fun k _ => hEndpoint i g hg' k)

end TiltedIsing.Impl.Reference.Packet7R1

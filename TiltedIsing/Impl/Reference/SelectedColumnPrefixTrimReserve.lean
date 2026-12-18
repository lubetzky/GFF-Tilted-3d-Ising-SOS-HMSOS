-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
public import TiltedIsing.External.GMT17Proposition10
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionOrdinaryVacuumStep
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison

/-! # Ordinary receiving rows for the selected marked columns -/

public section

open Filter Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual ordinary receiving rows and their plane comparison are available
on the scalar comparison disc. The marked shell estimates may prescribe a
spatial cap and a lower bound on the degree weight before the disc is chosen.
The same degree weight retains the forcing builder's unary trim reserve. -/
theorem selectedNativeColumnOrdinaryPrefix_of_proposition10_and_trimReserve
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      let D := packet7C3SelectedChart P
      let c i := packet7InitialRadius (D i)
      let base := nativePositionOrdinaryTrackSeedLabels
      ∃ d A B κ ρ : ℝ, 0 < d ∧ 0 < A ∧ 0 < B ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧
      20 * Real.sqrt G ≤ ρ ∧
      ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 ∧
      ∃ (u : ∀ _i : W.weights × DressedSourceParameter s.val b, ball (0 : ℂ) d → ℝ →
          NativePositionWords base.2)
        (v : ∀ _i : W.weights × DressedSourceParameter s.val b, ball (0 : ℂ) d →
          NativePositionWords base.2),
      (∀ i,
        (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) d →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1/2)^j) ∧
      ∀ i (g : ball (0 : ℂ) d) (j : ℕ),
        let T (L : ℝ) := c i / 2 * L
        let U := nativePositionTorusTrack base (D i) g.val 0 (u i g)
        let Y := nativePositionPlaneTrack base (D i) g.val 1 0 (v i g)
        let labels := (nativePositionTrackLabels base j).2
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio (D i) g.val j‖ ≤ 1/201 ∧
        (∀ᶠ L in atTop,
          let X := nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0
          (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters (D i))
            packet7C3UVProfile (c i) packet7Gaussian g.val L N) ≠ 0) ∧
          Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance (D i) g.val L j)
            (substitute X) n)‖) ∧
          ∀ k < j+1, nativeReceivingVacuum (D i) g.val L k ≠ 0) ∧
        (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim (c i) L) →ₗ[ℂ] ℂ),
          let mask := nativeReceivingLowModeProjection (c i) L j
          (∀ X, read (mask X) = read X) →
          HasSum (fun l => read (nativePositionTorusTrackRow base (D i) j L hT 0 (U j L) l))
            (read (mask (nativePositionTorusTrackTarget (D i) g.val 1 0 j L 0)))) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
          (labels.directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) ∧
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R
          (labels.directions 0) (Y j 0) ≤ ENNReal.ofReal (B * ‖g.val‖) := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ :=
    selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨Sq, hSq, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ (⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩) hV2 hPrinted
  obtain ⟨Sc, hSc, hCore⟩ := selectedNativeAllDepthComparison_of_neutralSeed support hsupport
  refine ⟨min Sq Sc, lt_min hSq hSc, ?_⟩
  intro W b s P hs G cap hcap D c base
  obtain ⟨θ, Γ, dLog, hθ, _hΓ, hdLog, hLog⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_receivingComparison P
  obtain ⟨d₀, κ, ρ, _hd₀, hκ, hρ, u, v, _, _, r, A, hr, hSub, hA, hOrd, hκcap, hρG, hTrim, B, hB,
    hPrefix⟩ := hCore P (hs.trans (min_le_right Sq Sc)) (max G Γ) cap hcap
      (hRate W s b P (hs.trans (min_le_left Sq Sc)))
  let d := min r (min dLog ((1/(8*θ))/B))
  have hd : 0 < d := lt_min hr (lt_min hdLog (by positivity))
  have hdr : d ≤ r := min_le_left ..
  have hdd₀ : d ≤ d₀ := hdr.trans hSub
  let lift (g : ball (0 : ℂ) d) : ball (0 : ℂ) d₀ := ⟨g.val, ball_subset_ball hdd₀ g.property⟩
  have hWeight (Γ' : ℝ) (hΓ' : Γ' ≤ max G Γ) : 20 * Real.sqrt Γ' ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓ') (by norm_num)).trans hρG
  have hTrimG : ENNReal.ofReal (512*G/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left G Γ) (by norm_num)) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  refine ⟨d, A, B, κ, ρ, hd, hA, hB, hκ, hκcap, hρ, hWeight G (le_max_left ..), hTrimG,
    fun i g => u i (lift g), fun i g => v i (lift g), ?_, ?_⟩
  · intro i
    exact ⟨fun g hg => (hOrd i).1 g (hg.trans_le hdr),
      fun j => ((hOrd i).2.1 j).mono (ball_subset_ball hdr),
      fun j g hg => (hOrd i).2.2 j g (ball_subset_ball hdr hg)⟩
  · intro i g j
    obtain ⟨hz, hVac, hRows, hCmp, hMass⟩ := hPrefix i (lift g) j
    refine ⟨hz, ?_, hRows, hCmp, hMass⟩
    have hg : ‖g.val‖ < d := mem_ball_zero_iff.mp g.property
    have hSmall : B * ‖g.val‖ ≤ 1/(8*θ) := by
      rw [mul_comm]
      exact ((le_div_iff₀ hB).mp (hg.le.trans
        ((min_le_right ..).trans (min_le_right ..))))
    have hρΓ : 16 * Real.sqrt Γ ≤ ρ := by
      have h := hWeight Γ (le_max_right G Γ)
      linarith only [h, Real.sqrt_nonneg Γ]
    as_aux_lemma =>
      have h := hLog i g.val j (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
        (hz.trans (by norm_num)) κ ρ hκ.le hρΓ ((nativePositionTrackLabels base j).2)
        (nativePositionTorusTrack base (D i) g.val 0 (u i (lift g)) j)
        (nativePositionPlaneTrack base (D i) g.val 1 0 (v i (lift g)) j)
        (nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0)
        (by simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add,
          nativePositionTorusTrackRow] using hRows)
        (hVac.mono fun _ hL k hk => hL k (hk.trans (Nat.lt_succ_self j)))
        hCmp (hMass.trans (ENNReal.ofReal_le_ofReal hSmall))
      simpa only [nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add] using h

end TiltedIsing.Impl.Reference.Packet7R1

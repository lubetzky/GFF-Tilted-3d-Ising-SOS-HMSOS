-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFiniteKineticRows
public import TiltedIsing.Impl.Reference.PositionFiniteQuarticRows
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PositionOrdinaryUniformMaskedRows
import TiltedIsing.Impl.Reference.PositionForcingConvolution
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Kinetic and quartic finite-period bounds from the same comparison -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Uniform comparison on a compact disc gives one eventual period
threshold per depth for both native mesh tests and the vacuum guard. -/
theorem selectedPositionRestartReadouts_bounds_of_uniformComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (κ ρ r : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ → r ≤ d →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
    ∀ (u : ℂ → ℝ → NativePositionWords base.2) (v : ℂ → NativePositionWords base.2) (a : ℝ),
      0 < a → ENNReal.ofReal θ * (ENNReal.ofReal a + ENNReal.ofReal a) ≤ 1/2 →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let labels j := (nativePositionTrackLabels base j).2
      let U g := nativePositionTorusTrack base D g 0 (u g)
      let Y g := nativePositionPlaneTrack base D g 1 0 (v g)
      let K := closedBall (0 : ℂ) r
      (∀ g ∈ K, ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (U g 0 L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0)))) →
      (∀ g ∈ K, ∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
        ((labels j).directions 0) (Y g j 0) ≤ ENNReal.ofReal a) →
      (∀ j ε, 0 < ε → ∀ᶠ L in atTop, ∀ g ∈ K, nativeJetFamilyMassAt ((labels j).degree 0) (T L)
        κ ρ (R j) (R j) ((labels j).directions 0) (U g j L 0 - Y g j 0) ≤ ε) →
      ∀ j, ∃ M ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) r,
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g (j+1) L
        ‖nativeKineticTestTwo c L V‖ ≤ M ∧ ‖quarticKernel c L V‖ ≤ M ∧ nativeReceivingVacuum D g L j ≠ 0 := by
  obtain ⟨θR,ΓR,κR,dR,hθR,hΓR,hκR,hdR,hRows⟩ := selectedPositionOrdinaryTrack_uniformRows_of_uniformMass P
  obtain ⟨θK,ΓK,κK,dK,hθK,hΓK,hκK,hdK,hKinetic⟩ :=
    selectedPositionOrdinaryKineticTest_le_of_finiteReceivingRows P
  obtain ⟨θQ,ΓQ,κQ,dQ,hθQ,hΓQ,hκQ,hdQ,hQuartic⟩ :=
    selectedPositionOrdinaryQuarticTest_le_of_finiteReceivingRows P
  let θ := max θR (max θK θQ)
  let Γ := max ΓR (max ΓK ΓQ)
  have hΓ : 1 ≤ Γ := hΓR.trans (le_max_left ..)
  refine ⟨θ,Γ,min κR (min κK κQ),min dR (min dK dQ),hθR.trans_le (le_max_left ..),hΓ,
    lt_min hκR (lt_min hκK hκQ),lt_min hdR (lt_min hdK hdQ),?_⟩
  intro i base κ ρ r hκ hCap hρ hDisc hBase u v a ha hBudget
    D c T R labels U Y K hRatio hSeed hPlane hCompare
  have hDegree' (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hRatio' j g (hg : g ∈ ball (0 : ℂ) r) := hRatio g (ball_subset_closedBall hg) j
  have hRad j : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  have hLarge : ∀ᶠ L : ℝ in atTop, 0 < L := eventually_gt_atTop _
  have hMass (θ' : ℝ) (hθ' : θ' ≤ θ) j : ∀ᶠ L in atTop, ∀ g ∈ ball (0 : ℂ) r,
      ENNReal.ofReal θ' * nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ (R j) (R j)
        ((labels j).directions 0) (U g j L 0) ≤ (2 : ℝ≥0∞)⁻¹ := by
    filter_upwards [hCompare j (ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha), hLarge] with L hL hpos g hg
    have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hpos
    have hPeriod : 0 < R j*T L := mul_pos (hRad j) hT
    letI : Fact (0 < R j*T L) := ⟨hPeriod⟩
    have hS := hL g (ball_subset_closedBall hg)
    rw [nativeJetFamilyMassAt, dite_eq_left hPeriod] at hS ⊢
    have hPlane' := (nativeJetFamilyMassAt_le_plane ((labels j).degree 0)
      (fun l => ⟨.inl ⟨0, (labels j).positive 0 l⟩⟩) (T L) κ ρ (R j) (R j) hκ.le
      ((labels j).directions 0) (Y g j 0)).trans (hPlane g (ball_subset_closedBall hg) j)
    rw [nativeJetFamilyMassAt, dite_eq_left hPeriod] at hPlane'
    have hTri := nativeJetFamilyMass_sub_le ((labels j).degree 0) (T L) κ ρ (R j) (R j)
      ((labels j).directions 0) (U g j L 0) (Y g j 0) 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    have hBound := hTri.trans (add_le_add hS hPlane')
    exact ((mul_le_mul' (ENNReal.ofReal_le_ofReal hθ') hBound).trans hBudget).trans (by norm_num)
  have hPrepared := hRows i base u r κ ρ (hDisc.trans (by simp)) hκ
    (hCap.trans (by simp)) (hDegree' ΓR (by simp [Γ])) hBase hRatio' hSeed (hMass θR (by simp [θ]))
  intro j
  obtain ⟨MK,hMK,LK,hKin⟩ := hKinetic i j κ ρ hκ (hCap.trans (by simp)) (hDegree' ΓK (by simp [Γ]))
  obtain ⟨MQ,hMQ,LQ,hQua⟩ := hQuartic i j κ ρ hκ (hCap.trans (by simp)) (hDegree' ΓQ (by simp [Γ]))
  refine ⟨max MK MQ,hMK.trans (le_max_left ..),?_⟩
  filter_upwards [hPrepared j, hMass θK (by simp [θ]) j, hMass θQ (by simp [θ]) j,
    eventually_ge_atTop LK, eventually_ge_atTop LQ, hLarge] with L hL hmassK hmassQ hLK hLQ hpos g hg
  have hT : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) hpos
  have hIn : 0 < R j*T L := mul_pos (hRad j) hT
  letI : Fact (0 < T L) := ⟨hT⟩
  letI : Fact (0 < R j*T L) := ⟨hIn⟩
  letI : Fact (0 < (R j/2)*T L) := ⟨mul_pos (half_pos (hRad j)) hT⟩
  have hgK := (mem_ball_zero_iff.mp hg).trans_le (hDisc.trans (by simp : min dR (min dK dQ) ≤ dK))
  have hgQ := (mem_ball_zero_iff.mp hg).trans_le (hDisc.trans (by simp : min dR (min dK dQ) ≤ dQ))
  have hMK' := hmassK g hg
  have hMQ' := hmassQ g hg
  rw [nativeJetFamilyMassAt, dite_eq_left hIn] at hMK' hMQ'
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase j
  obtain ⟨hk,hVac⟩ := hKin g L hLK hpos hgK (hRatio' j g hg) (labels j) (U g j L)
    hDirs ((hL g hg).1 hT) (hL g hg).2 hMK'
  obtain ⟨hq,_⟩ := hQua g L hLQ hpos hgQ (hRatio' j g hg) (labels j) (U g j L)
    hDirs ((hL g hg).1 hT) (hL g hg).2 hMQ'
  exact ⟨hk.trans (le_max_left ..),hq.trans (le_max_right ..),hVac⟩

end TiltedIsing.Impl.Reference.Packet7R1

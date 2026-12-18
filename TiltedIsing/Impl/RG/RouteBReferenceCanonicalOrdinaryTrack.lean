-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalOrdinaryReceiving
import TiltedIsing.Impl.Reference.PositionPlanePrefixMass
import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly

/-! # The ordinary receiving track started at the canonical sampled input -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary receiving induction uses the actual ratio guards and
quartic rate. Here its plane seed is exactly the sampled bulk's UV seed
at the canonical selected width. -/
theorem routeB_selectedCanonicalOrdinaryTrack_of_rate_and_ratios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (G cap : ℝ) (hcap : 0 < cap) :
    ∃ δ κ ρ B : ℝ, 0 < δ ∧ 0 < κ ∧ κ ≤ cap ∧ 1 ≤ ρ ∧ 20 * Real.sqrt G ≤ ρ ∧ 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let V := selectedOrdinaryUVSeedWords P i g
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
        ∃ U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U V j) ∧
          ∀ j l, let base := nativePositionOrdinaryTrackSeedLabels
            PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
              nativePositionPlaneTrack base D g 1 0 V j 0 l = 0 := by
  obtain ⟨κS, hκS, hSeed⟩ := routeB_selectedCanonicalOrdinarySeed_on_fixedSpatialCap P
  obtain ⟨ΓR, κR, dR, hΓR, hκR, hdR, e, he, hReceiving⟩ :=
    routeB_selectedCanonicalOrdinaryReceiving_of_seed P
  obtain ⟨θV, ΓV, dV, hθV, _, hdV, hVac⟩ := routeB_nativeOrdinaryTrackAt_of_guardedComparison P
  obtain ⟨ΓM, κM, hΓM, hκM, hMass⟩ := selectedPositionPlaneTracks_mass_le_of_seed_and_guardsThrough P
  obtain ⟨κN, hκN, hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass_and_seed P
  obtain ⟨dQ, hdQ, Q, hQ, hQuartic⟩ := selectedOrdinaryRunningQuartic_budget_of_incrementRate P hRate
  let κ := min cap (min κS (min κR (min κM κN)))
  have hκ : 0 < κ := lt_min hcap (lt_min hκS (lt_min hκR (lt_min hκM hκN)))
  let Γ := max ΓM (max ΓR (max ΓV G))
  have hΓ : 1 ≤ Γ := hΓM.trans (le_max_left ..)
  obtain ⟨ρ, hρ, hρΓ, _, hTrim, _⟩ := nativePosition_forcingWeights_choice Γ κ κ hΓ
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hPrice {Γ' : ℝ} (h : Γ' ≤ Γ) : 20 * Real.sqrt Γ' ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hρΓ
  have hTrimM : 512*ΓM/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    refine le_trans ?_ hTrim
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left ΓM _) (by norm_num)) (sq_nonneg ρ))
      (nativePositionPlaneTrimConstant_nonneg κ)
  obtain ⟨dS, C, hdS, hC, hUV⟩ := hSeed ρ hρ
  obtain ⟨B, dM, hB, hdM, hMass⟩ := hMass κ hκ (by simp [κ]) ρ hρpos
    (by linarith only [hPrice (le_max_left ΓM _), Real.sqrt_nonneg ΓM]) hTrimM Q C hQ hC.le
  let reserve := min (e ρ) (1/(8*θV))
  let δ := min (min dS dM) (min (min dQ dR) (min dV (reserve/B)))
  have hδ : 0 < δ := lt_min (lt_min hdS hdM)
    (lt_min (lt_min hdQ hdR) (lt_min hdV (div_pos (lt_min (he ρ hρpos) (by positivity)) hB)))
  refine ⟨δ, κ, ρ, B, hδ, hκ, min_le_left .., hρ, hPrice (by simp [Γ]), hB, ?_⟩
  intro i g hg D V hz
  simp only [δ, lt_min_iff] at hg
  obtain ⟨U, hMass₀, hCmp₀, hRead₀⟩ := hUV i g hg.1.1 κ hκ (by simp [κ])
  let base := nativePositionOrdinaryTrackSeedLabels
  let L (j : ℕ) := (nativePositionTrackLabels base j).2
  let Y := nativePositionPlaneTrack base D g 1 0 V
  let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
  let mass (j : ℕ) := nativeJetPlaneFamilyMass ((L j).degree 0) κ ρ (R j) (R j)
    ((L j).directions 0) (Y j 0)
  have hM (j : ℕ) : mass j ≤ ENNReal.ofReal (B*‖g‖) := by
    exact le_self_add.trans (hMass i g 1 V j hg.1.2 (fun k _ => hz k)
      (hQuartic i g hg.2.1.1).2.2 hMass₀)
  have hSmall : B*‖g‖ ≤ reserve := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp hg.2.2.2.le
  have hN (j : ℕ) (l : (nativePositionTrackLabels base j).1 0) :
      PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0 := by
    exact hNeutral i g 1 j base V (fun _ _ _ => Nat.zero_le _)
      (selectedOrdinaryUVSeedWords_planeRowsNeutral P i g 0) hκ.le (by simp [κ]) hρpos
      (fun k _ => (hz k).trans (by norm_num)) (fun k _ => (hM k).trans_lt ENNReal.ofReal_lt_top) j le_rfl l
  have hR := hReceiving i g κ ρ B hg.2.1.2 hκ (by simp [κ])
    (hPrice (by simp [Γ])) (hSmall.trans (min_le_left ..)) U hz hM hN hCmp₀ hRead₀
  refine ⟨U, fun j => hVac i g j κ ρ B hg.2.2.1 hκ.le ?_
    (hSmall.trans (min_le_right ..)) U V (hR j), hN⟩
  have h := hPrice (Γ' := ΓV) (by simp [Γ])
  linarith [Real.sqrt_nonneg ΓV]

end TiltedIsing.Impl.Reference.Packet7R1

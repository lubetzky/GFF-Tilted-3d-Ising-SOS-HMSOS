-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalOrdinaryTrack
public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackFromOrdinary
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix

/-! # The native marked and ordinary comparisons on the canonical seed -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem ordinaryTrackAt_mono_spatial (D : AdaptedInfraredCutoffData) (g : ℂ)
    {κ κ' : ℝ} (hκ : κ ≤ κ') (ρ B : ℝ)
    (U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (j : ℕ)
    (h : routeB_nativeOrdinaryTrackAt D g κ' ρ B U V j) :
    routeB_nativeOrdinaryTrackAt D g κ ρ B U V j := by
  let base := nativePositionOrdinaryTrackSeedLabels
  let L := (nativePositionTrackLabels base j).2
  let Y := nativePositionPlaneTrack base D g 1 0 V j
  let X := nativePositionTorusTrack base D g 0 U j
  let R := ((2 : ℝ)^j)⁻¹
  let T (t : ℝ) := packet7InitialRadius D/2*t
  have hSlots (l : (nativePositionTrackLabels base j).1 0) :
      Nonempty (Fin (L.degree 0 l) ⊕ Fin 0) := ⟨.inl ⟨0, L.positive 0 l⟩⟩
  obtain ⟨hz, hMass, hDiff, hLog, hRead⟩ := h
  refine ⟨hz, (nativeJetPlaneFamilyMass_mono_spatial _ hSlots hκ _ _ _ _ _).trans hMass,
    ?_, hLog, hRead⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDiff (fun _ => bot_le)
    (fun t => nativeJetFamilyMassAt_mono_spatial (L.degree 0) hSlots (T t) hκ ρ R R
      (L.directions 0) (X t 0 - Y 0))

/-- Use the sampled ordinary UV seed in both marked tracks and the
ordinary track, with a common period and common spatial and degree prices. -/
theorem routeB_selectedCanonicalNativeTracks_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ G cap : ℝ, 0 < cap →
      ∃ δ κ ρ B : ℝ, 0 < δ ∧ 0 < κ ∧ κ ≤ cap ∧ 1 ≤ ρ ∧ 20 * Real.sqrt G ≤ ρ ∧ 0 < B ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
          let D := packet7C3SelectedChart P i
          let V := selectedOrdinaryUVSeedWords P i g
          (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
          ∃ U : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
            (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B U V j) ∧
            (∀ (w : ℤˣ) j, routeB_nativeRestoredTrackAt D g w κ ρ V j) ∧
            ∀ j l, let base := nativePositionOrdinaryTrackSeedLabels
              PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
                nativePositionPlaneTrack base D g 1 0 V j 0 l = 0 := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ :=
    selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨Sq, hSq, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ (⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩) hV2 hPrinted
  obtain ⟨Sm, hSm, hMarked⟩ :=
    routeB_selectedNativeRestoredTrack_of_comparedOrdinary support hsupport hPrinted
  refine ⟨min Sq Sm, lt_min hSq hSm, ?_⟩
  intro W b s P hs G cap hcap
  obtain ⟨θ, Γ, κM, hθ, _, hM⟩ := hMarked P (hs.trans (min_le_right ..))
  obtain ⟨d₀, κ₀, ρ, B, hd₀, hκ₀, hκcap, hρ, hρΓ, hB, hO⟩ :=
    routeB_selectedCanonicalOrdinaryTrack_of_rate_and_ratios P
      (hRate W s b P (hs.trans (min_le_left ..))) (max G Γ) cap hcap
  have hPrice {Γ' : ℝ} (h : Γ' ≤ max G Γ) : 20 * Real.sqrt Γ' ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)).trans hρΓ
  obtain ⟨κ₁, d₁, hκ₁, _, hd₁, hM⟩ := hM ρ hρ (hPrice (le_max_right ..))
  let κ := min κ₀ κ₁
  let d := min d₀ (min d₁ ((1/(8*θ))/B))
  refine ⟨d, κ, ρ, B, lt_min hd₀ (lt_min hd₁ (by positivity)), lt_min hκ₀ hκ₁,
    (min_le_left ..).trans hκcap, hρ, hPrice (le_max_left ..), hB, ?_⟩
  intro i g hg D V hz
  simp only [d, lt_min_iff] at hg
  obtain ⟨U, hOrd, hNeutral⟩ := hO i g hg.1 hz
  have hOrd' j := ordinaryTrackAt_mono_spatial D g (min_le_left κ₀ κ₁) ρ B U V j (hOrd j)
  have hSmall : B*‖g‖ ≤ 1/(8*θ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp hg.2.2.le
  exact ⟨U, hOrd', hM i g hg.2.1 κ B (lt_min hκ₀ hκ₁) (min_le_right ..) hB hSmall U V hOrd', hNeutral⟩

end TiltedIsing.Impl.Reference.Packet7R1

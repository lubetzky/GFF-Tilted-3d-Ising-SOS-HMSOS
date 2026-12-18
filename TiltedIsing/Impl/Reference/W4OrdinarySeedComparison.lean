-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysical
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import TiltedIsing.Impl.Reference.PositionOrdinaryMatchedContacts
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # First ordinary shell from the actual incoming rows -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The small, neutral ordinary UV seed has the full ordinary depth-one
comparison, including the signed kinetic-subtracted contact atoms. -/
theorem selectedW4OrdinaryTrack_depthOne_tendsto_of_neutralSeedData
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ C : ℝ),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      ‖g‖ < d → 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      C * ‖g‖ < 1/(8*θ) →
      ‖nativeStepRatio D g 0‖ ≤ 1/201 → ‖nativeStepRatio D g 1‖ ≤ 1/201 →
      ∀ (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
      Packet7W1SelectedOrdinarySeedData P i κ ρ C g u v →
      (∀ l, PlaneFlavourNeutral D (base.2.colors 0 l) ∨ v 0 l = 0) →
      let labels := (nativePositionTrackLabels base 1).2
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0)
        (packet7InitialRadius D / 2 * L) κ ρ (1/2) (1/2) (labels.directions 0)
        (nativePositionTorusTrack base D g 0 u 1 L 0 -
          nativePositionPlaneTrack base D g 1 0 v 1 0)) atTop (𝓝 0) := by
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hShell⟩ :=
    selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison P
  obtain ⟨θc, Γc, κc, d, hθc, hΓc, hκc, hd, hContacts⟩ :=
    selectedPositionOrdinaryTrack_contacts_of_neutralComparison P
  let θ := max θs θc
  let Γ := max Γs Γc
  refine ⟨θ, Γ, min κs κc, d, hθs.trans_le (le_max_left ..), hΓs.trans (le_max_left ..),
    lt_min hκs hκc, hd, ?_⟩
  intro i g κ ρ C D base hg hκ hcap hρ hSmall hz₀ hz₁ u v hSeed hNeutral labels
  have hR : ((2 : ℝ)^(0 : ℕ))⁻¹ = 1 := by norm_num
  have hDirs (m : Fin 2) (l : base.1 m) (k : Fin (base.2.degree m l)) :
      (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hWeight {G : ℝ} (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  let c := packet7InitialRadius D
  have hRows : ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < c / 2 * L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let mask := nativeReceivingLowModeProjection c L 0
      (∀ X, read (mask X) = read X) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L hT 0 (u L) l))
        (read (mask (nativePositionTorusTrackTarget D g 1 0 0 L 0))) := by
    filter_upwards [hSeed.1] with L hL
    intro hT read mask hRead
    simpa only [ite_eq_left rfl, if_true, id_eq, mask, D, base] using hL hT 0 read hRead
  have hVac : ∀ᶠ L : ℝ in atTop, ∀ k < (0 : ℕ), nativeReceivingVacuum D g L k ≠ 0 :=
    Eventually.of_forall fun _ _ hk => (Nat.not_lt_zero _ hk).elim
  let M := nativeJetPlaneFamilyMass (base.2.degree 0) κ ρ 1 1 (base.2.directions 0) (v 0)
  have hM : M < ⊤ := hSeed.2.2.1.trans_lt ENNReal.ofReal_lt_top
  have hActivity {a : ℝ} (ha : 0 < a) (haθ : a ≤ θ) : M ≤ ENNReal.ofReal (1/(8*a)) :=
    hSeed.2.2.1.trans (ENNReal.ofReal_le_ofReal (hSmall.le.trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))))
  have hSmallS : M.toReal < 1/(4*θs) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (hActivity hθs (le_max_left ..))).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hz := nativeDivisor_ne_zero_of_stepRatio_le D g 1 (hz₁.trans (by norm_num))
  have hIn := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 0 hz₀).trans
    (by norm_num : (201 : ℝ)/200 ≤ 17/16)
  have hOut := (nativeDivisor_inv_norm_le_of_smallStepRatio D g 1 hz₁).trans
    (by norm_num : (201 : ℝ)/200 ≤ 17/16)
  have hC := (hContacts i g 0 base u v hg hz₀ hz₁ κ ρ hκ (hcap.trans (min_le_right ..))
    (hWeight (le_max_right ..)) hDirs hNeutral hRows hVac
    (by
      rw [hR]
      exact hSeed.2.2.2)
    (by simpa only [hR, M, nativePositionTrackLabels, nativePositionPlaneTrack] using
      hActivity hθc (le_max_right ..))).2
  have hStep := (hShell i g 1 0 base u v hDirs (hz₀.trans (by norm_num)) hz hIn hOut κ ρ hκ
    (hcap.trans (min_le_left ..)) (hWeight (le_max_left ..))
    (by simpa only [hR, M, nativePositionTrackLabels, nativePositionPlaneTrack] using hM)
    (by simpa only [hR, M, nativePositionTrackLabels, nativePositionPlaneTrack] using hSmallS)
    (by
      rw [hR]
      exact hSeed.2.2.2)).2 hC
  simpa only [Nat.zero_add, pow_one, one_div] using hStep

end TiltedIsing.Impl.Reference.Packet7R1

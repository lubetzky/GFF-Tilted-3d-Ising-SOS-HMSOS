-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrack
import TiltedIsing.Impl.Reference.NativeColumnPlaneStep
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # Finite incoming variation of the deterministic birth column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The deterministic marked birth column has finite mass at each lag
on an ordinary history of small incoming activity. The seed is the
actual chart's unit atom and each receiving shell uses centered rows. -/
theorem selectedPositionPlaneBirthTrack_markedMass_lt_top_of_ordinaryActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (t n : ℕ),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let labels k := (nativePositionPlaneBirthLabels (decide (w = 1)) t k).2
      let Y := nativePositionPlaneBirthTrack D g w t seed
      (∀ k < n, ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      (∀ k < n,
        let j := t+k
        let L := (nativePositionTrackLabels base j).2
        let E := nativeJetPlaneFamilyMass (L.degree 0) κ ρ (R j) (R j) (L.directions 0)
          (nativePositionPlaneTrack base D g 1 0 seed j 0)
        E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
      nativeJetPlaneFamilyMass ((labels n).degree 1) κ ρ
        (R (t+n)) (R (t+n)) ((labels n).directions 1) (Y n 1) < ⊤ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneColumn_mass_lt_top_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram i g w seed t n D base R labels Y hz hOrd
  have hDirs (k : ℕ) : ∀ m l q, ((labels k).directions m l q).length ≤ 2 := by
    induction k with
    | zero =>
      exact nativeSeedLabels_directions_length_le _ _
        (nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) t 0)
    | succ k ih =>
      refine Fin.cases ?_ (fun m => ?_)
      · exact nativePositionTrackLabels_directions_length_le_two base
          (fun _ _ _ => Nat.zero_le _) (t+(k+1)) 0
      · obtain rfl : m = 0 := Fin.eq_zero m
        exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
          nativePositionLocalWordLabels_directions_length_le_two 1
  induction n with
  | zero =>
    let : Unique ((nativePositionPlaneBirthLabels (decide (w = 1)) t 0).1 1) :=
      inferInstanceAs (Unique PUnit)
    exact nativePositionContactAtoms_plane_mass_lt_top (labels 0)
      (fun _ _ => nativeSourceUnitAtomAmplitude D g t) 1 κ ρ (R t)
  | succ k ih =>
    let j := t+k
    have hk : k < k+1 := Nat.lt_succ_self k
    have hMk := ih (fun q hq => hz q (hq.trans hk)) (fun q hq => hOrd q (hq.trans hk))
    have hMO := hOrd k hk
    have hOrdY : Y k 0 = nativePositionPlaneTrack base D g 1 0 seed j 0 :=
      nativePositionPlaneBirthTrack_ordinary D g w t k seed
    have hM (m : Fin 2) : nativeJetPlaneFamilyMass ((labels k).degree m) κ ρ (R j) (R j)
        ((labels k).directions m) (Y k m) < ⊤ := by
      fin_cases m
      · change nativeJetPlaneFamilyMass ((labels k).degree 0) κ ρ (R j) (R j)
          ((labels k).directions 0) (Y k 0) < ⊤
        rw [hOrdY]
        exact hMO.1
      · exact hMk
    let V : NativePositionPlaneWords (labels k) κ ρ (R j) := fun m => ⟨Y k m, hM m⟩
    have hd : ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      exact norm_inv_one_add_le_of_small ((hz k hk).trans (by norm_num))
    have hActivity : ENNReal.ofReal θ * nativeJetPlaneFamilyMass ((labels k).degree 0)
        κ ρ (R j) (R j) ((labels k).directions 0) (V 0).val ≤ 1/2 := by
      change ENNReal.ofReal θ * nativeJetPlaneFamilyMass ((labels k).degree 0)
        κ ρ (R j) (R j) ((labels k).directions 0) (Y k 0) ≤ 1/2
      rw [hOrdY]
      exact hMO.2
    have hResult := hStep i g j ((hz k hk).trans (by norm_num)) hd κ ρ hκ hcap hρ hGram
      (labels k) V (hDirs k) hActivity
    have hRadius : R (t+(k+1)) = R j / 2 := by
      change ((2 : ℝ)^(j+1))⁻¹ = _
      simp only [R, pow_succ, mul_inv_rev]
      ring
    have hYNext := nativePositionPlaneBirthTrack_marked_succ D g w t k seed
    change nativeJetPlaneFamilyMass ((labels (k+1)).degree 1) κ ρ
      (R (t+(k+1))) (R (t+(k+1))) ((labels (k+1)).directions 1)
      (nativePositionPlaneBirthTrack D g w t seed (k+1) 1) < ⊤
    rw [hRadius, hYNext]
    exact hResult

end TiltedIsing.Impl.Reference.Packet7R1

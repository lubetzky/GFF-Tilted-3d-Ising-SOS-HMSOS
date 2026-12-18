-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneContactsNeutral
public import TiltedIsing.Impl.Reference.PositionPlanePureSeed
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import Mathlib.Tactic

/-! # Flavour neutrality along the ordinary pure plane prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The prescribed quartic seed has one neutral nonzero colour word. -/
theorem nativePositionPlanePureQuarticSeed_neutral (D : AdaptedInfraredCutoffData) (g : ℂ) :
    PlaneRowsNeutral D nativePositionOrdinaryTrackSeedLabels.2
      (nativePositionPlanePureQuarticSeed D g) := by
  classical
  intro m l
  fin_cases m
  · by_cases h : l = nativePositionPureQuarticSeedLabel
    · subst l
      exact Or.inl (planeFlavourNeutral_localQuarticColors D)
    · right
      change nativePositionPlanePureQuarticSeed D g 0 l = 0
      simp only [nativePositionPlanePureQuarticSeed, Fin.cases_zero, dite_eq_right h]
  · exact PEmpty.elim l

/-- A neutral seed retains charge balance along the actual plane shell recursion
whenever the weighted spatial moments of the incoming words are finite. -/
theorem selectedPositionPlaneTrack_neutral_of_spatialMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g w 0 seed
      PlaneRowsNeutral D base.2 seed →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      (∀ j m l, (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
        ∂(U j m l).variation) < ⊤) →
      ∀ j, PlaneRowsNeutral D (labels j) (U j) := by
  obtain ⟨κ₀, hκ₀, hMass⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g w base seed D labels U hSeed hDirs hz κ hκ hc hWin j
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    letI (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        Nonempty (Fin ((labels j).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels j).positive m l⟩⟩
    letI hfin (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        IsFiniteMeasure (U j m l).variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ _).trans_lt
        (hWin j m l)
    dsimp only [U]
    rw [nativePositionPlaneTrack, Nat.zero_add]
    refine planeRowsNeutral_shellRowsP (labels j) D g w j (hz j) (U j) ih ?_
    intro m r p K _ _
    letI (v : Fin (r+1)) : IsFiniteMeasure (U j _ (p v)).variation := hfin _ (p v)
    exact hMass i g j (hz j) κ hκ hc K 0 (fun v => (labels j).directions _ (p v))
      (fun v => nativePositionTrackLabels_directions_length_le_two base hDirs j _ (p v))
      (fun _ => inferInstance) (fun v => U j _ (p v)) _ (fun v => hWin j _ (p v))

end TiltedIsing.Impl.Reference.Packet7R1

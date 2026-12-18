-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrack
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import all TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.W4MarkedFirstSuccessorNeutral
import Mathlib.Tactic

/-! # Countability and flavor support of the native birth labels -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Each birth sector has countably many actual receiving labels. -/
theorem shortLag_nativeBirthLabels_countable (χ : Bool) (t n : ℕ) (m : Fin 2) :
    Countable ((nativePositionPlaneBirthLabels χ t n).1 m) := by
  induction n generalizing m with
  | zero =>
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable t 0
    · exact inferInstanceAs (Countable PUnit)
  | succ n ih =>
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable (t+(n+1)) 0
    · let L := (nativePositionPlaneBirthLabels χ t n).2
      letI (v : Fin 2) : Countable ((nativePositionPlaneBirthLabels χ t n).1 v) := ih v
      change Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 1)
      exact Countable.of_equiv _ (positionShellLabelEquiv L (C := NativePositionLocalLabel) 1)

/-- Neutrality of the ordinary rows and the finite weighted birth masses
propagate neutrality through all the centered native birth shells. -/
theorem shortLag_nativeBirthTrack_neutral_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ : ℝ),
      0 ≤ κ → κ ≤ cap → 0 < ρ →
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      ∀ (S : NativePositionWords base.2),
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
        (∀ j l, PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
          nativePositionPlaneTrack base D g 1 0 S j 0 l = 0) →
        ∀ (w : ℤˣ) t,
          let L n := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
          let U := nativePositionPlaneBirthTrack D g w t S
          let R n := ((2 : ℝ)^(t+n))⁻¹
          (∀ n m l q, ((L n).directions m l q).length ≤ 2) →
          (∀ n m, nativeJetPlaneFamilyMass ((L n).degree m) κ ρ (R n) (R n)
            ((L n).directions m) (U n m) < ⊤) →
          ∀ n, PlaneRowsNeutral D (L n) (U n) := by
  obtain ⟨cap, hCap, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨cap, hCap, ?_⟩
  intro i g κ ρ hκ hκCap hρ D base S hz hOrd w t L U R hDirs hMass
  have hOrdNeutral (n : ℕ) (l : (nativePositionPlaneBirthLabels (decide (w = 1)) t n).1 0) :
      PlaneFlavourNeutral D ((L n).colors 0 l) ∨ U n 0 l = 0 := by
    exact (hOrd (t+n) l).imp id fun h =>
      (congrFun (nativePositionPlaneBirthTrack_ordinary D g w t n S) l).trans h
  intro n
  induction n with
  | zero =>
    intro m
    fin_cases m
    · exact hOrdNeutral 0
    · intro l
      exact Or.inl (planeFlavourNeutral_localPairColors D (decide (w = 1)))
  | succ n ih =>
    have hWin (m : Fin 2) (l : (nativePositionPlaneBirthLabels (decide (w = 1)) t n).1 m) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R n • y) ∂(U n m l).variation) < ⊤ := by
      have h := (ENNReal.le_tsum l).trans_lt (hMass n m)
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    let : ∀ m l, IsFiniteMeasure (U n m l).variation :=
      fun _ _ => complexMeasure_isFiniteMeasure_variation _
    have hNext := planeRowsNeutral_shellCoefficients (L n) nativePositionLocalWordLabels
      D g (t+n) (hz (t+n)) nativePositionTrimGeometryP (nativeDivisor D g (t+n))
      ((packet7C3NativeOrdinaryHistory D g).normalization (t+n)) (U n)
      (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) ih (by
        intro m l
        exact Or.inr (by simp [nativePositionContactAtoms, VectorMeasure.dirac_zero])) (by
        intro m r p K _ _
        exact hHistory i g (t+n) (hz (t+n)) κ hκ hκCap K 0
          (fun l => (L n).directions _ (p l)) (fun l => hDirs n _ (p l))
          (fun l => ⟨.inl ⟨0, (L n).positive _ (p l)⟩⟩)
          (fun l => U n _ (p l)) _ (fun l => hWin _ (p l)))
    intro m
    fin_cases m
    · exact hOrdNeutral (n+1)
    · exact hNext 1

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackAllDepth
public import TiltedIsing.Impl.Reference.W4MarkedFirstSuccessorNeutral
import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable

/-! # Flavour neutrality of the restored native marked track -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Both marked columns remain flavour neutral on the concrete restored
plane words, given the ordinary track's neutrality and the weighted comparisons. -/
theorem routeB_nativeRestoredPlaneTrack_neutral_of_comparedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ B : ℝ),
      0 ≤ κ → κ ≤ cap → 0 < ρ →
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      ∀ (X : ℝ → NativePositionWords base.2) (V : NativePositionWords base.2),
        (∀ j, routeB_nativeOrdinaryTrackAt D g κ ρ B X V j) →
        (∀ j l, PlaneFlavourNeutral D ((nativePositionTrackLabels base j).2.colors 0 l) ∨
          nativePositionPlaneTrack base D g 1 0 V j 0 l = 0) →
        (∀ (w : ℤˣ) j, routeB_nativeRestoredTrackAt D g w κ ρ V j) →
        ∀ (w : ℤˣ) j l, PlaneFlavourNeutral D ((routeB_nativeRestoredTrackLabels D w j).2.colors 1 l) ∨
          routeB_nativeRestoredPlaneTrack D g w V j 1 l = 0 := by
  obtain ⟨cap, hcap, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨cap, hcap, ?_⟩
  intro i g κ ρ B hκ hκcap hρ D base X V hOrd hOrdNeutral hMark w j
  induction j with
  | zero => exact selectedMarkedUVPositionSeed_sectorOne_rowsNeutral D g w
  | succ j ih =>
    let R := ((2 : ℝ)^j)⁻¹
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let U := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hMass (m : Fin 2) : nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (U m) < ⊤ := by
      fin_cases m
      · exact (hOrd j).2.1.trans_lt ENNReal.ofReal_lt_top
      · obtain ⟨_, _, hMass, _, _⟩ := hMark w j
        exact hMass
    have hWin (m : Fin 2) (l : _) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤ := by
      have h := (ENNReal.le_tsum l).trans_lt (hMass m)
      exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hDirs (m : Fin 2) : ∀ l k, (L.directions m l k).length ≤ 2 := by
      fin_cases m
      · exact nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
      · obtain ⟨_, hDirs, _, _, _⟩ := hMark w j
        exact hDirs
    have hU : PlaneRowsNeutral D L U := by
      intro m
      fin_cases m
      · exact hOrdNeutral j
      · exact ih
    let : ∀ m l, IsFiniteMeasure (U m l).variation := fun _ _ => complexMeasure_isFiniteMeasure_variation _
    have hz : ‖nativeStepRatio D g j‖ ≤ 1/2 := (hOrd j).1.trans (by norm_num)
    have hNext := planeRowsNeutral_shellCoefficients L nativePositionLocalWordLabels D g j hz
      nativePositionTrimGeometryP (nativeDivisor D g j) ((packet7C3NativeOrdinaryHistory D g).normalization j)
      U (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) hU (by
        intro m l
        exact Or.inr (by simp [nativePositionContactAtoms, VectorMeasure.dirac_zero])) (by
        intro m r p K _ _
        exact hHistory i g j hz κ hκ hκcap K 0 (fun i => L.directions _ (p i))
          (fun i => hDirs _ (p i)) (fun i => ⟨.inl ⟨0, L.positive _ (p i)⟩⟩)
          (fun i => U _ (p i)) _ (fun i => hWin _ (p i)))
    intro l
    change (NativePositionShellLabel L (C := NativePositionLocalLabel) 1 ⊕ PUnit) at l
    rcases l with l | l
    · exact hNext 1 l
    · exact Or.inl (planeFlavourNeutral_localPairColors D (decide (w = 1)))

end TiltedIsing.Impl.Reference.Packet7R1

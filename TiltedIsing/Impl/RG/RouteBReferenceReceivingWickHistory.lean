-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedWickAt
import TiltedIsing.Impl.Reference.W4MarkedWickSmall
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable

/-! # History integrability for the matched marked Wick symbol -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The spatially summable incoming words supply the placed-history
integrability before and after restricting the marked root to fields. -/
theorem routeB_receivingWickHistory_of_spatialMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I : Fin 2 → Type} (L : NativePositionWordLabels I) (U : NativePositionWords L) (c : ℂ),
      (∀ m l k, (L.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      let M := markedPush (nativePositionMarkedUntrimmedDegree L)
        (fun l => c • nativePositionMarkedUntrimmedRows L D g j U l)
      let V := markedPlaneBlocks L U (fun l => M (.inl l))
      (∀ a : NativePositionMarkedWickIndex L,
        PlaneHistoryMass D g j a.2.val 0 (fun v => L.directions _ (a.1.2 v))
          (fun v => U _ (a.1.2 v)) 1) ∧
      ∀ n r : ℕ, PlaneHintAtDep P i j (ι := fun v => I (nativePositionTupleSector 1 v))
        (fun v => L.degree (nativePositionTupleSector 1 v))
        (fun v => L.colors (nativePositionTupleSector 1 v))
        (fun v => L.directions (nativePositionTupleSector 1 v))
        (fun v => V (nativePositionTupleSector 1 v)) g n (0 : Fin (r+1)) 1 := by
  obtain ⟨capH, hcapH, hHist⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  obtain ⟨capP, hcapP, hHint⟩ := planeHintAtDep_of_spatialMass.{0} P
  refine ⟨min capH capP, lt_min hcapH hcapP, ?_⟩
  intro i g j D R hz κ hκ hcap I L U c hDirs hWin M V
  refine ⟨?_, ?_⟩
  · intro a
    let _ : ∀ v, IsFiniteMeasure (U _ (a.1.2 v)).variation :=
      fun _ => complexMeasure_isFiniteMeasure_variation _
    exact hHist i g j hz κ hκ (hcap.trans (min_le_left ..)) a.2.val 0
      (fun v => L.directions _ (a.1.2 v)) (fun v => hDirs _ (a.1.2 v))
      (fun v => ⟨.inl ⟨0, L.positive _ (a.1.2 v)⟩⟩) (fun v => U _ (a.1.2 v)) 1
      (fun v => hWin _ (a.1.2 v))
  · have hWinV (m : Fin 2) (l : I m) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V m l).variation) < ⊤ := by
      fin_cases m
      · exact hWin 0 l
      · let a := (nativeDivisor D g j)⁻¹ ^ (L.degree 1 l / 2)
        change (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
          ∂((c • (a • U 1 l)).map (fermionRestrict (L.degree 1 l) 1)).variation) < ⊤
        rw [smul_smul]
        exact steinerMass_map_fermionRestrict_lt_top (L.positive 1 l) κ hκ R _ _ (hWin 1 l)
    intro n r
    let _ : ∀ v : Fin (r+1), ∀ l, IsFiniteMeasure (V (nativePositionTupleSector 1 v) l).variation :=
      fun _ _ => complexMeasure_isFiniteMeasure_variation _
    exact hHint i g j hz κ hκ (hcap.trans (min_le_right ..))
      (fun v => L.degree (nativePositionTupleSector 1 v))
      (fun v => L.colors (nativePositionTupleSector 1 v))
      (fun v => L.directions (nativePositionTupleSector 1 v))
      (fun v => V (nativePositionTupleSector 1 v)) (fun v => L.positive _)
      (fun v => hDirs _) (fun v => hWinV _) n 0 1

end TiltedIsing.Impl.Reference.Packet7R1

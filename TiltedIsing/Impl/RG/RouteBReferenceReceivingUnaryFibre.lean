-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingUnaryLimit
public import TiltedIsing.Impl.RG.RouteBReferenceMatchedUnaryFibre
import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
import TiltedIsing.Impl.Reference.W4MarkedWickDep
import TiltedIsing.Impl.Reference.W4MarkedWickSmall

/-! # Unary lattice fibres from the spatial masses of the incoming labels -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- One spatial mass on the incoming words supplies both the normalized
plane hint and the retained unary history mass at a receiving shell. -/
theorem routeB_receivingUnaryFibre_hasSum_of_spatialMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (t : Fin 2) {I : Fin 2 → Type} [Countable (I 1)]
      (L : NativePositionWordLabels I) (U : NativePositionWords L) (a : I 1 → ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
      let α : Fin 2 → Fin 4 := ![jetBlackLabel t, jetWhiteLabel t]
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D t)
      let amp : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let Y (l : I 1) := (a l * d^(L.degree 1 l / 2)) • (U 1 l).map (fermionRestrict (L.degree 1 l) 1)
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ∀ {κ ρ σ c₁ cΓ : ℝ} (S : JetKernelTreeShellControl G κ σ c₁ cΓ)
        (J B : JetKernel D.shell.p), 0 < κ → 0 < ρ → J.FiniteAt κ ρ σ →
      J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) → J.ReferenceFlavorNeutral →
      PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1) Y j
        (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) J →
      PlaneLabelSizeData D (L.degree 1) (L.directions 1) Y (2 * infraredScale D.shell j) →
      (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ Y l = 0) →
      (∀ l k, (L.directions 1 l k).length ≤ 2) →
      ∀ η, 0 ≤ η → η ≤ cap →
      (∀ l, (∫⁻ u, referencePlanar_steinerWeight η (R • u) ∂(U 1 l).variation) < ⊤) →
      (Summable fun l => ∑' K, ‖a l * routeBReceivingUnaryTest L U D g w j amp l K‖) →
      HasSum (fun l => -(nativeDivisor D g (j+1) *
        (a l * ∑' K, routeBReceivingUnaryTest L U D g w j amp l K)))
        (wickFibreValue G (markedKernel J B) α 0 0) := by
  obtain ⟨cap₁, hc₁, hHint⟩ := planeHintAtDep_of_spatialMass P
  obtain ⟨cap₂, hc₂, hHistory⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨min cap₁ cap₂, lt_min hc₁ hc₂, ?_⟩
  intro i g j t I instI L U a D R d G α w amp Y hz hd κ ρ σ c₁ cΓ S J B hκ hρ hJ hSupp
    hNeutral hInv hSize hFlavor hDirs η hη hcap hWin hAbs
  have hPos (l : I 1) : 0 < L.degree 1 l := L.positive 1 l
  have hMin (l : I 1) : 2 ≤ L.degree 1 l := by
    obtain ⟨k, hk⟩ := L.even 1 l
    have hp := hPos l
    omega
  have hWinY (l : I 1) : (∫⁻ u, referencePlanar_steinerWeight η (R • u) ∂(Y l).variation) < ⊤ := by
    unfold Y
    rw [← VectorMeasure.map_smul]
    exact steinerMass_map_fermionRestrict_lt_top (hPos l) η hη R _ _ (hWin l)
  letI instY (l : I 1) : IsFiniteMeasure (Y l).variation := hSize.1 l
  have hHint' := hHint i g j hz η hη (hcap.trans (min_le_left ..)) (fun _ : Fin 1 => L.degree 1)
    (fun _ => L.colors 1) (fun _ => L.directions 1) (fun _ => Y) (fun _ => hPos)
    (fun _ => hDirs) (fun _ => hWinY) 0 0 1
  have hHistory' (l : I 1) (K : NativePositionProperUnarySubset (L.colors 1 l)) :
      PlaneHistoryMass D g j K.val 0 (fun _ => L.directions 1 l) (fun _ => U 1 l) 1 := by
    letI instU : IsFiniteMeasure (U 1 l).variation := complexMeasure_isFiniteMeasure_variation _
    exact hHistory i g j hz η hη (hcap.trans (min_le_right ..)) (r := 0) K.val 0
      (fun _ => L.directions 1 l) (fun _ => hDirs l) (fun _ => ⟨.inr ⟨0, by decide⟩⟩)
      (fun _ => U 1 l) 1 (fun _ => hWin l)
  exact routeB_wickFibreValue_unary_hasSum_signedProbes_of_matchedRows P i g j t
    (L.degree 1) (L.colors 1) (L.directions 1) (U 1) a hz hd S J B hκ hρ hJ hSupp hNeutral
    hMin (L.even 1) hInv hSize hFlavor hHint' hHistory' hAbs

end TiltedIsing.Impl.Reference.Packet7R1

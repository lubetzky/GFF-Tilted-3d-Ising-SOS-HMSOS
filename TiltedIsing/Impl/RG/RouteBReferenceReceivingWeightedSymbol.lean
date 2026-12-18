-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingProbeData
import TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeSymbol

/-! # Propagate the weighted marked symbol before the receiving trim -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The weighted track carry is exactly the carry in the complete untrimmed
Wick family, so the ordinary and marked invariants give its raw kernel symbol. -/
theorem routeB_receivingWeightedSymbol_of_matchedTracks
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let σ := infraredScale D.shell j
      let R := ((2 : ℝ)^j)⁻¹
      ‖z j‖ ≤ 1/2 → ∀ κ a : ℝ, 0 ≤ κ → κ ≤ cap → 1 ≤ a →
      ∀ (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) (c : Fin 2 → ℂ),
        let base := nativePositionOrdinaryTrackSeedLabels
        let O := (nativePositionTrackLabels base j).2
        let M (w : ℤˣ) := (routeB_nativeRestoredTrackLabels D w j).2
        let S := nativePositionSumWordLabels (M (-1)) (M 1)
        let L := nativeColumnLabels O S
        let q (w : ℤˣ) := -c (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
        let Y (w : ℤˣ) := q w • routeB_nativeRestoredPlaneTrack D g w V j
        let U := nativeColumnWords O S (nativePositionPlaneTrack base D g 1 0 V j 0)
          (nativePositionSumWords (Y (-1)) (Y 1) 1)
        let deg := nativePositionMarkedUntrimmedDegree L
        let col := nativePositionMarkedUntrimmedColors L
        let dirs := nativePositionMarkedUntrimmedDirections L
        let F := nativePositionMarkedUntrimmedRows L D g j U
        let cf (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
        (∀ m l k, (L.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
        PlaneRowsNeutral D L U → (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
        nativeJetPlaneFamilyMass (L.degree 0) κ a R R (L.directions 0) (U 0) < ⊤ →
        nativeJetPlaneFamilyMass deg κ a R R dirs F < ⊤ →
        ∀ {η ρ c₁ cΓ : ℝ}, 0 < η → 0 < ρ →
        JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j)) η σ c₁ cΓ →
        (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
        ∀ (B J : JetKernel D.shell.p),
          B.FiniteAt η ρ σ → J.FiniteAt η ρ σ →
          c₁ / cΓ * (B.normAt η ρ σ).toReal ≤ 1 →
          B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          B.ReferenceFlavorNeutral → J.ReferenceFlavorNeutral →
          PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) j cf B →
          RouteBRestoredMarkedTrackSymbol D g c V j J →
          PlaneLeafSymbolInv D deg col dirs (markedPush deg F) j cf
            (J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D
              (criticalComplexShells D z true)) j B J))) := by
  obtain ⟨cap, hcap, hRaw⟩ := routeB_receivingUntrimmedSymbol_of_matchedRows P
  refine ⟨cap, hcap, ?_⟩
  intro i g j D z σ R hz κ a hκ hc ha V c base O M S L q Y U deg col dirs F cf
    hDirs hWin hNeu hF hOrdMass hMarkMass η ρ c₁ cΓ hη hρ G hReserve B J
    hB hJ hSmall hBS hJS hBN hJN hOrd hInv
  have hCarry : PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => markedPush deg F (.inl l)) j cf J := by
    dsimp only [RouteBRestoredMarkedTrackSymbol] at hInv
    have he (l : _) : markedPush deg F (.inl l) =
        (nativeDivisor D g j)⁻¹ ^ (S.degree 1 l / 2) • markedPush (S.degree 1) (U 1) l :=
      VectorMeasure.map_smul _
    simp only [he]
    exact hInv
  let _ (m : Fin 2) : Countable (nativeColumnSectorIndex
      ((nativePositionTrackLabels base j).1 0)
      ((routeB_nativeRestoredTrackLabels D (-1) j).1 1 ⊕
        (routeB_nativeRestoredTrackLabels D 1 j).1 1) m) := by
    fin_cases m
    · exact nativePositionOrdinaryTrackLabels_countable j 0
    · let instLeft := routeB_nativeRestoredTrackLabels_countable D (-1) j 1
      let instRight := routeB_nativeRestoredTrackLabels_countable D 1 j 1
      exact inferInstanceAs (Countable (_ ⊕ _))
  exact hRaw i g j hz κ a hκ hc ha L U hDirs hWin hNeu hF hOrdMass hMarkMass
    hη hρ ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSmall G hReserve B J
    (ENNReal.ofReal_toReal hB.ne).ge (ENNReal.ofReal_toReal hJ.ne).ge
    hBS hJS hBN hJN hOrd hCarry

end TiltedIsing.Impl.Reference.Packet7R1

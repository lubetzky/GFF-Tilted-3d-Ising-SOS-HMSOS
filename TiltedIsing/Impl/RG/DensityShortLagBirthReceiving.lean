-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthPlaneNeutral
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingColumnData
import TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeSymbol

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Propagate the incoming symbol of the native birth through the entire
receiving shell, including the contracted carry and all positive Wick orders. -/
theorem shortLag_birthUntrimmedSymbol_of_trackMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (w : ℤˣ) (t n : ℕ) (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
        let D := packet7C3SelectedChart P i
        let j := t+n
        let z := nativeStepRatio D g
        let σ := infraredScale D.shell j
        let R := ((2 : ℝ)^j)⁻¹
        let L := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
        let U := nativePositionPlaneBirthTrack D g w t seed n
        let deg := nativePositionMarkedUntrimmedDegree L
        let F := nativePositionMarkedUntrimmedRows L D g j U
        let c (f : ℕ) := (packet7C3SeedPhysicalFactor D f : ℂ)
        ‖z j‖ ≤ 1/201 → ∀ κ a A ρ B : ℝ, 0 ≤ κ → κ ≤ cap →
        1 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A →
        Γ ≤ (A/4)^2 → 2*A ≤ ρ → ENNReal.ofReal θ * ENNReal.ofReal (B * ‖g‖) ≤ 1/2 →
        (∀ m l k, (L.directions m l k).length ≤ 2) → PlaneRowsNeutral D L U →
        nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (U 0) ≤ ENNReal.ofReal (B * ‖g‖) →
        nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (U 1) < ⊤ →
        ∀ {η p c₁ cΓ : ℝ}, 0 < η → 0 < p →
        JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j)) η σ c₁ cΓ →
        (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / p) ≤ 1 →
        ∀ (O J : JetKernel D.shell.p), O.FiniteAt η p σ → J.FiniteAt η p σ →
          c₁ / cΓ * (O.normAt η p σ).toReal ≤ 1 →
          O.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
          O.ReferenceFlavorNeutral → J.ReferenceFlavorNeutral →
          PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (U 0) j c O →
          PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
            (fun l => markedPush deg F (.inl l)) j c J →
          (∀ l, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors L l) ∨ F l = 0) ∧
          (∀ l k, (nativePositionMarkedUntrimmedDirections L l k).length ≤ 2) ∧
          nativeJetPlaneFamilyMass deg κ a R R (nativePositionMarkedUntrimmedDirections L) F < ⊤ ∧
          PlaneLeafSymbolInv D deg (nativePositionMarkedUntrimmedColors L)
            (nativePositionMarkedUntrimmedDirections L) (markedPush deg F) j c
            (J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D
              (criticalComplexShells D z true)) j O J))) := by
  obtain ⟨θ, Γ, capM, hθ, hΓ, hCapM, hMass⟩ := routeB_receivingColumnData_of_trackMass P
  obtain ⟨capS, hCapS, hSymbol⟩ := routeB_receivingUntrimmedSymbol_of_matchedRows P
  refine ⟨θ, Γ, min capM capS, hθ, hΓ, lt_min hCapM hCapS, ?_⟩
  intro i g w t n seed D j z σ R L U deg F c hz κ a A ρ B hκ hCap ha hA haA haA'
    hΓA hAρ hSmall hDirs hNeu hOrdMass hMarkMass η p c₁ cΓ hη hp G hReserve O J hO hJ
    hActivity hOS hJS hON hJN hOrd hCarry
  let _ (m : Fin 2) : Countable ((nativePositionPlaneBirthLabels (decide (w = 1)) t n).1 m) :=
    shortLag_nativeBirthLabels_countable (decide (w = 1)) t n m
  obtain ⟨hWin, hOrdRaw, hRows, hRawDirs, hRawMass⟩ := hMass i g j hz κ hκ
    (hCap.trans (min_le_left ..)) L U hDirs hNeu a A ρ B ha hA haA haA'
    hΓA hAρ hSmall hOrdMass hMarkMass
  refine ⟨hRows, hRawDirs, hRawMass, ?_⟩
  exact hSymbol i g j (hz.trans (by norm_num)) κ a hκ (hCap.trans (min_le_right ..)) ha
    L U hDirs hWin hNeu hRows hOrdRaw hRawMass hη hp ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hActivity G hReserve O J (ENNReal.ofReal_toReal hO.ne).ge (ENNReal.ofReal_toReal hJ.ne).ge
    hOS hJS hON hJN hOrd hCarry

end TiltedIsing.Impl.Reference.Packet7R1

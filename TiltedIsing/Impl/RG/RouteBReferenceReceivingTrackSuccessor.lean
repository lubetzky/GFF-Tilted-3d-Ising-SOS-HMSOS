-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingInduction
import TiltedIsing.Impl.Reference.W4MarkedFlavorNeutral

/-! # Use the restored native track in the sampled receiving successor -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open Weak51.FiniteWindow.TwoRun

/-- A restored raw track read, together with the sampled diagonal,
advances the compact marked marginal in the outgoing field units. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingSuccessor_of_trackRead
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j : ℕ) (e : Fin 3)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c F hfin)).toPrimitive
    let s := infraredScale D.shell j
    let z := nativeStepRatio D g
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let ζ := 1 + (X.history (j+1)).2
    (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0) →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    (∀ i, X.bilinearRead j (0,e) i i = c e i * (nativeDivisor D g (j+1) *
      packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D i)))) →
    ‖z j‖ < 1 → s ≤ 1 →
    ∀ {κ ρ c₁ cΓ : ℝ}, JetKernelTreeShellControl G κ s c₁ cΓ →
    0 < κ → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ → ‖ζ⁻¹‖ ≤ 17/16 →
    ∀ (B J : JetKernel D.shell.p), X.sourcePrepared j [] = B.value →
    B.FiniteAt κ ρ s → J.FiniteAt κ ρ s → (c₁ / cΓ) * (B.normAt κ ρ s).toReal ≤ 1/2 →
    B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    J.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s/2) 0 z * ‖X.sourcePrepared (j+1) [(0,e)] z.1 z.2.1 z.2.2‖) →
    (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n α x) (J.value n α x)) →
    let L := J.add (JetKernel.tsum (markedTerm (sourceRGIntegration D (criticalComplexShells D z true)) j B J))
    let R := nativePositionSumWordLabels (routeB_nativeRestoredTrackLabels D (-1) (j+1)).2
      (routeB_nativeRestoredTrackLabels D 1 (j+1)).2
    let a (w : ℤˣ) := -c e (referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1))
    let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V (j+1)
    let U := markedPush (R.degree 1) (nativePositionSumWords (Y (-1)) (Y 1) 1)
    B.ReferenceFlavorNeutral → J.ReferenceFlavorNeutral →
    (∀ l, PlaneFlavourNeutral D (R.colors 1 l) ∨ U l = 0) →
    (∀ (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ),
      (∀ k, momentumNorm (D.A (p k)) < 2 * s) →
      (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
      (n = 0 → ∑ k, referenceFlavorCharge (β k) = 0) →
      HasSum (fun l => (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
        planeLabelTerm D (R.degree 1) (R.colors 1) (R.directions 1) U (n+2) l β p)
        (L.symbol (n+1) β p)) →
    RouteBRestoredMarkedMarginalAt A X g κ ρ (c e) e V (j+1) := by
  intro D X s z G ζ hF hRatio hDiag hz hs κ ρ c₁ cΓ S hκ hρ hGram hζ B J hOrd hB hJ hSmall
    hBExact hJExact hDisc hNext hJRead L R a Y U hBN hJN hRows hRead
  have hNeutral : L.ReferenceFlavorNeutral := by
    intro n α x hα
    have hTerm (l : MarkIx (sourceRGIntegration D (criticalComplexShells D z true)) j) :=
      markedTerm_referenceFlavorNeutral D (criticalComplexShells D z true) j hBN hJN l n α x hα
    simp only [L, JetKernel.add, JetKernel.tsum, hJN n α x hα, hTerm, tsum_zero, add_zero]
  have hInv := routeB_receivingTrack_normalizedSymbol_of_restoredRead
    D g a V L j hNeutral hRows hRead
  obtain ⟨K, hK, hKN, hKS, hKRead, hKInv⟩ :=
    routeBRestoredInitialOrdinaryQuartic_receivingSuccessor_of_canonicalSymbol
      A b g c F hfin j e hF hRatio hDiag hz hs S hκ hρ hGram hζ B J hOrd hB hJ hSmall
      hBExact hJExact hDisc hNext hJRead (R.degree 1) (R.colors 1) (R.directions 1)
      (fun l => (nativeDivisor D g (j+1))⁻¹ ^ (R.degree 1 l / 2) • U l)
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) hInv
  exact ⟨K, by simpa only [infraredScale_succ] using hK, hKN, hKS, hKRead, hKInv⟩

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingSupport
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredReceivingInvariant
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing

/-! # Transport the canonical plane symbol into the actual restored receiving singleton -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open Weak51.FiniteWindow.TwoRun

/-- The next marginal is finite, supported and has the prescribed
plane symbol once the current diagonal and canonical plane step are identified. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingSuccessor_of_canonicalSymbol
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j : ℕ) (e : Fin 3) :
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
    ∀ {I : Type*} (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
      (dirs : ∀ l, Fin (deg l) → List (Fin 2))
      (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ) (d : ℕ → ℂ),
        PlaneLeafSymbolInv D deg col dirs U (j+1) d (L.normalize ζ) →
        ∃ Jnext : JetKernel D.shell.p, Jnext.FiniteAt κ ρ (s/2) ∧ Jnext.ReferenceFlavorNeutral ∧
          Jnext.ExactMomentumSupport (jetEnlargedSamplingRadius D (j+1)) ∧
          (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
            n α x) (Jnext.value n α x)) ∧ PlaneLeafSymbolInv D deg col dirs U (j+1) d Jnext := by
  intro D X s z G ζ hF hRatio hDiag hz hs κ ρ c₁ cΓ S hκ hρ hGram hζ B J hOrd hB hJ hSmall
    hBExact hJExact hDisc hNext hJRead L I deg col dirs U d hPlane
  have hPair : X.paired j = G :=
    (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c F hfin j (hRatio j)).1
  have S' : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ := hPair.symm ▸ S
  have hFrac : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hRoot : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith
  obtain ⟨Jnext, K, hJn, _, hJnRead, hKRead, hRaw⟩ :=
    routeBRestoredInitialOrdinaryQuartic_receivingMarginals_of_discMass A b g c F hfin j e hF hRatio
      S' hκ hρ hGram hζ B hOrd hB hSmall hDisc hNext
  obtain ⟨hNeutral, hSupport, hSymbol⟩ :=
    routeBRestoredInitialOrdinaryQuartic_receivingSupport_and_symbol_of_discMass A b g c F hfin j e
      hF hRatio hz hs S hκ hρ hReserve B J K Jnext hOrd hB hJ hSmall hBExact hJExact
      hDisc hJRead hJnRead hKRead
  have hPlaneK : PlaneLeafSymbolInv D deg col dirs U (j+1) d K := by
    intro n α q hq hc
    rw [hSymbol]
    exact hPlane n α q hq hc
  refine ⟨Jnext, hJn, hNeutral, hSupport, hJnRead, ?_⟩
  exact routeBRestoredInitialOrdinaryQuartic_receivingInvariant_of_untrimmed A κ hκ
    b g c F hfin j e Jnext K hF hRatio hDiag S' hρ hGram B hOrd hB hSmall hDisc hNext hRaw
    hJnRead hKRead deg col dirs U d hPlaneK

end TiltedIsing.Impl.RG.Packet3

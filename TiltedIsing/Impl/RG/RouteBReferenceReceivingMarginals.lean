-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedReceivingCanonical
public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedMarginal
import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
import TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw

/-! # Sampled receiving marginals and their common outgoing disc bounds -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open Weak51.FiniteWindow.TwoRun

private theorem receivingGramReserve_of_inverse_norm {ζ : ℂ} {cΓ ρ : ℝ}
    (hρ : 0 < ρ) (hGram : 50 * Real.sqrt cΓ ≤ ρ) (hζ : ‖ζ⁻¹‖ ≤ 17/16) :
    Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4/5 ∧
      Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
  have hRatio : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  have hRoot : Real.sqrt (‖ζ⁻¹‖ / 2) ≤ 3/4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hζ]⟩
  exact ⟨by linarith, by linarith⟩

/-- The actual restored singleton and its normalized untrimmed
predecessor are finite at the same receiving scale. -/
theorem routeBRestoredInitialOrdinaryQuartic_receivingMarginals_of_discMass
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j : ℕ) (e : Fin 3) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c F hfin)).toPrimitive
    let s := infraredScale D.shell j
    let ζ := 1 + (X.history (j+1)).2
    (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, F f m hf χ α r = 0) →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    ∀ {κ ρ c₁ cΓ : ℝ}, JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ →
    0 < κ → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ → ‖ζ⁻¹‖ ≤ 17/16 →
    ∀ B : JetKernel D.shell.p, X.sourcePrepared j [] = B.value →
    B.FiniteAt κ ρ s → (c₁ / cΓ) * (B.normAt κ ρ s).toReal ≤ 1/2 →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s/2) 0 z * ‖X.sourcePrepared (j+1) [(0,e)] z.1 z.2.1 z.2.2‖) →
    let L (l : SourceWord) := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    ∃ J K : JetKernel D.shell.p,
      J.FiniteAt κ ρ (s/2) ∧ K.FiniteAt κ ρ (s/2) ∧
      (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
        n α x) (J.value n α x)) ∧
      (∀ n α x, HasSum (fun t : Pt => L [(selectedPatchFourierCoord t,e)] n α x) (K.value n α x)) ∧
      Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s/2) 0 z * ‖L [(0,e)] z.1 z.2.1 z.2.2‖) := by
  intro D X s ζ hF hRatio κ ρ c₁ cΓ G hκ hρ hGram hζ B hOrd hB hSmall hDisc hNext L
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A b g c F hfin hF hRatio
  have hLaw := routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A b g c F hfin
  obtain ⟨hSelf, hBranch⟩ := receivingGramReserve_of_inverse_norm hρ hGram hζ
  have hζ' := hζ.trans (show (17/16 : ℝ) ≤ 2 by norm_num)
  obtain ⟨J, hJ, hJRead⟩ := routeB_zeroTransferKernel_exists_of_discMass
    (X.sourcePrepared (j+1)) e (hCov (j+1)) (hLaw (j+1)) hκ.le hρ (half_pos G.scale_pos) hNext
  obtain ⟨K, hK, hKRead⟩ := X.zeroTransfer_untrimmedKernel_exists_of_discMass j e G hκ hρ
    ζ hζ' hSelf hBranch (hCov j) (hLaw j) B hOrd hB hSmall hDisc
  exact ⟨J, K, hJ, hK, hJRead, hKRead, X.orderedField_singleton_halfDiscMass_of_discMass
    j e G hκ hρ ζ hζ' hSelf hBranch B hOrd hB hSmall hDisc⟩

end TiltedIsing.Impl.RG.Packet3

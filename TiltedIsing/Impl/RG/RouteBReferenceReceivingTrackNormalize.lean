-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackMatched
import TiltedIsing.Impl.Reference.W4FirstShellSupportHalf

/-! # Advance the marked symbol invariant in the outgoing field units -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A restored track read at the old shell radius gives the normalized leaf invariant
on the next shell. Charged quadratic tests vanish by neutrality of each row and kernel. -/
theorem routeB_receivingTrack_normalizedSymbol_of_restoredRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (a : ℤˣ → ℂ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (K : JetKernel D.shell.p) (j : ℕ) (hK : K.ReferenceFlavorNeutral) :
    let L := nativePositionSumWordLabels (routeB_nativeRestoredTrackLabels D (-1) (j+1)).2
      (routeB_nativeRestoredTrackLabels D 1 (j+1)).2
    let Y (w : ℤˣ) := a w • routeB_nativeRestoredPlaneTrack D g w V (j+1)
    let U := markedPush (L.degree 1) (nativePositionSumWords (Y (-1)) (Y 1) 1)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let ζ := nativeDivisor D g (j+1)
    (∀ l, PlaneFlavourNeutral D (L.colors 1 l) ∨ U l = 0) →
    (∀ (n : ℕ) (β : Fin (n+2) → Fin 4) (p : Fin (n+2) → ℝ × ℝ),
      (∀ k, momentumNorm (D.A (p k)) < 2 * infraredScale D.shell j) →
      (∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) →
      (n = 0 → ∑ k, referenceFlavorCharge (β k) = 0) →
      HasSum (fun l => c (n+2) * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
        U (n+2) l β p) (K.symbol (n+1) β p)) →
    PlaneLeafSymbolInv D (L.degree 1) (L.colors 1) (L.directions 1)
      (fun l => ζ⁻¹ ^ (L.degree 1 l / 2) • U l) (j+1) c (K.normalize ζ) := by
  intro L Y U c ζ hRows hRead
  apply PlaneLeafSymbolInv.normalize
  intro n β p hp hc
  by_cases hβ : n = 0 → ∑ k, referenceFlavorCharge (β k) = 0
  · have hσ : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    exact hRead n β p (fun k => (hp k).trans_le (by
      rw [infraredScale_succ]
      linarith only [hσ])) hc hβ
  · have hCharge : ∑ k, referenceFlavorCharge (β k) ≠ 0 := fun h => hβ (fun _ => h)
    rw [hK.symbol_eq_zero β p hCharge]
    have hz (l : _) : c (n+2) * planeLabelTerm D (L.degree 1) (L.colors 1)
        (L.directions 1) U (n+2) l β p = 0 := by
      rw [planeLabelTerm_eq_zero_of_not_neutral D _ _ _ U _ l (hRows l) β p hCharge, mul_zero]
    exact hasSum_zero.congr_fun fun l => hz l

end TiltedIsing.Impl.Reference.Packet7R1

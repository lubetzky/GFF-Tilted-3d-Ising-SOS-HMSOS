-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredTrack
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
import TiltedIsing.Impl.RG.RouteBReferenceReceivingSizes
import TiltedIsing.Impl.Reference.PlaneTrimMassSummability

/-! # Absolute convergence of the centered part of a restored track -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The centered shell series is a subseries of the actual restored
successor. Its absolute convergence follows from that track's mass on
the receiving shell. -/
theorem routeB_nativeRestoredTrack_centered_summable_of_mass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (j N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    {κ ρ r R : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hr : 0 < r) (hR : 0 ≤ R)
    (hp : ∀ k, momentumNorm (D.A (p k)) ≤ R) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let U := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let Y := nativePositionShellRowsP L nativePositionLocalWordLabels D g j U (fun _ _ => 0)
    let next := (routeB_nativeRestoredTrackLabels D w (j+1)).2
    let Z := routeB_nativeRestoredPlaneTrack D g w V (j+1)
    (∀ l k, (next.directions 1 l k).length ≤ 2) →
    nativeJetPlaneFamilyMass (next.degree 1) κ ρ r r (next.directions 1) (Z 1) < ⊤ →
    Summable (fun l => planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (Y 1)) N l β p) := by
  intro base O M L U A Y next Z hDirs hMass
  let _ : Countable ((routeB_nativeRestoredTrackLabels D w (j+1)).1 1) :=
    routeB_nativeRestoredTrackLabels_countable D w (j+1) 1
  have hSize := routeB_markedReceivingSize_of_mass D (next.degree 1) (next.directions 1)
    (Z 1) hκ hρ hr hR hDirs hMass
  have hSum := planeLabelTerm_summable_of_sizeData D (next.degree 1) (next.colors 1)
    (next.directions 1) (markedPush (next.degree 1) (Z 1)) R hR hSize N β p hp
  let i (l : NativePositionShellLabel L (C := NativePositionLocalLabel) 1) :
      (routeB_nativeRestoredTrackLabels D w (j+1)).1 1 := Sum.inl l
  have hi : Function.Injective i := Sum.inl_injective
  exact (hSum.comp_injective hi).congr (fun l => rfl)

end TiltedIsing.Impl.Reference.Packet7R1

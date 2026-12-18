-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityInitialContractions
public import TiltedIsing.Impl.RG.DensityPositiveLagRemainder
public import TiltedIsing.Impl.RG.RouteBProjectedTrimJointRows
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverRows
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverTransport
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedTestedPairing
public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.RouteBScaledPlaneIdentity
import TiltedIsing.Impl.RG.ChiralityDictionary

/-! # Transport of the compact receiver comparison to the leaf -/

public section

open Filter MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Packet3

/-- Two coefficient families pinned to the same unit-top UV limits agree
on every coefficient measure. -/
theorem RouteBReferenceOrders.PinnedViaUV.unique
    {D : AdaptedInfraredCutoffData} {F V : RouteBReferenceOrders}
    (hF : F.PinnedViaUV D) (hV : V.PinnedViaUV D) : F = V := by
  funext f m hf χ α n
  apply VectorMeasure.ext
  intro E _
  exact tendsto_nhds_unique ((hF f m hf χ α n).2 E).2 ((hV f m hf χ α n).2 E).2

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Apply the selected comparison at the leaf's wide band and at its
small coupling, then restore its two source factors. -/
theorem routeB_selectedLeafIdentity_of_pinnedPlaneIdentity
    (A D : AdaptedInfraredCutoffData) (bWide g r d ℓ : ℝ)
    (cL : Fin 3 → Fin 2 → ℂ) (F V : RouteBReferenceOrders) (hfin)
    (hF : F.PinnedViaUV D) (hV : V.PinnedViaUV D)
    (hg : ‖g‖ < d) (hℓ : 0 < ℓ)
    (hSelected : ‖g‖ < d → ∃ hfinF,
      let X := routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A bWide g cL F hfinF)
      Packet8F54PlaneIdentity D g r
        (fun i χ => cL i (referenceLatticeOrientedFlavor D (if χ then 0 else 1))) 1 X) :
    let X := routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A bWide g cL V hfin)
    Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
      (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ) := by
  intro X
  have hOrders : V = F := hV.unique hF
  subst V
  obtain ⟨hfinF, hPlane⟩ := hSelected hg
  have hColour : packet9ChiralityTransport D cL =
      (fun i χ => cL i (referenceLatticeOrientedFlavor D (if χ then 0 else 1))) := by
    funext i χ
    rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
  rw [hColour]
  exact packet8F54PlaneIdentity_routeBScale_of_planeIdentity hℓ hPlane

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

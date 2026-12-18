-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVScalarDisc

/-! # Empty-support cutoff-zero vacuum orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Transfer the absolute cutoff-zero vacuum estimate from zero amplitude
on the auxiliary support to every amplitude on the empty support. -/
theorem physicalT3_nativeUV_emptyDiscMass_of_zeroAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (E : Finset CoefficientRgEdge) (Bvac : ℝ) :
    let vac (k : ℕ) := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource E) 0 k
    Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac →
    ∀ X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge),
      let empty (k : ℕ) := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k
      Summable (fun k => ‖empty k‖) ∧ (∑' k, ‖empty k‖) ≤ Bvac := by
  intro vac hVac X
  have hX : X = 0 := by
    funext e
    exact False.elim (Finset.notMem_empty e.val e.property)
  subst X
  have hOrder : vac = fun k => physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0 k :=
    funext (physicalTorusUVSiteLogOrder_zero_eq_empty F β ξ hT G S O cut r E 0)
  simpa only [hOrder] using hVac

end TiltedIsing.Impl.RG.Packet3

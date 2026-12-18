-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVConnectedScalar
import Mathlib.Tactic

/-! # The ultraviolet scalar guard on the source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- At zero amplitude each connected site order is the empty-support
order. This permits the ordinary vacuum estimate to be read on a
nonempty auxiliary support at zero amplitude. -/
theorem physicalTorusUVSiteLogOrder_zero_eq_empty
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (E : Finset CoefficientRgEdge) (j : Fin 2) (n : ℕ) :
    physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource E) j n =
    physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) j n := by
  classical
  have hZero (U : Finset CoefficientRgEdge) :
      torusFirstStepProjectSources T U (0 : CoefficientRgFiniteSource U) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  simp only [physicalTorusUVSiteLogOrder, hZero]
  congr 2
  simp only [physicalTorusUVBareSiteInsertion, TorusFirstTreesInput, Fintype.sum_sum_type]
  simp [torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
    torusFirstTreesInputSourceFactor]

/-- Absolute convergence of the cutoff-zero site orders gives the
nonzero scalar guard of D2 on the same disc. The free factors remain in
the exact vacuum, so no principal-log branch estimate enters this guard. -/
theorem physicalT3_nativeUV_scalarDisc_of_summableSiteOrders
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r R : ℝ)
    {E : Finset CoefficientRgEdge}
    (hFactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0)
    (hOrders : ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R →
      Summable (fun k => ‖physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 k‖)) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    ∀ X, ‖X‖ ≤ R → GrassmannEven (UV X) ∧ grassmannScalarPart G.modes (UV X) ≠ 0 := by
  intro UV X hX
  refine ⟨physicalTorusCompensatedUVPolynomial_even F β ξ hT G S O cut r G.sites E X, ?_⟩
  have h := physicalTorusUVVacuum_eq_exp_siteOrders_of_summable F β ξ hT G S O cut r
    G.sites 0 X 0 hFactor (hOrders X hX)
  simp only [ite_true] at h
  change grassmannScalarPart G.modes (UV X) = _ at h
  rw [h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hFactor i) (Complex.exp_ne_zero _)

end TiltedIsing.Impl.RG.Packet3

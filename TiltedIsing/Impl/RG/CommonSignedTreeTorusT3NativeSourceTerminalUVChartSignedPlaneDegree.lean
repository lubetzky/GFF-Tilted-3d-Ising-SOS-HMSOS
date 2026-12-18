-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlanarHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedHistoryDegree

/-! # Degree readback on the signed fixed-tuple equivalence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The signed fixed-tuple equivalence used for the short comparison
preserves emitted degree, including when restricted to positive degree. -/
theorem physicalFieldRegularPlaneFastHistory_symm_degree_of_signedSlots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}) :
    let signed := physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT word owner u
    let G := signed.choose_spec.choose
    ∀ g : UVPlaneFastTupleHistory u.val.val.1, (G.symm g).degree = g.degree := by
  intro signed G g
  have hTransport := signed.choose_spec.choose_spec.2.2.1
  have hDegree := hTransport.externalCount (G.symm g)
  change (G.symm g).degree = (G (G.symm g)).degree at hDegree
  exact hDegree.trans (congrArg UVPlaneFastTupleHistory.degree (G.apply_symm_apply g))

end TiltedIsing.Impl.RG.Packet3

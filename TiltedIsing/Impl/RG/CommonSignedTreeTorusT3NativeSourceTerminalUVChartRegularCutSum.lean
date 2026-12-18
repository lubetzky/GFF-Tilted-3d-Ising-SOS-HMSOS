-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularOriginalSum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- The canonical signed transport matches the short difference and
the long planar size-and-length tail on the same regular fibre. -/
theorem physicalT3_uvSmoothAlternating_regular_sub_le_of_shortAndLongBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E)
    {κ ρ s H Bshort Btorus Bplane : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hH : D.shapeConstant ≤ H) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := Σ i : I, (a i).Lifts hT
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let positive (j : J) := 2 ≤ j.1.val.2.2.2.degree
    let pick (i : I) := (a i).shortestLift hT
    let isShort (j : J) := (a j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let t (i : I) := alt (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o w κ ρ s hρ hs i.val)
    let p (k : R) := alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ w) k.val.2.1 k.val.2.2.1 k.val.2.2.2.val
        (Nat.sub_add_cancel k.val.2.2.2.property) src κ ρ s hρ hs)
    let far (j : R) := (T.scale : ℝ) / (24*H) ≤
      2 * (∑ v, ((j.val.2.2.1.val.1 v).edges.card : ℝ)) + j.val.2.2.2.val.selectedLength
    Summable (fun i => ‖t i‖) → Summable (fun k => ‖p k‖) →
    physicalT3_uvSmoothOriginalShortNormBound D β ξ hT G S O cut r o w κ ρ s hρ hs Bshort →
    (∑' i : {i : I // ¬isShort ⟨i,pick i⟩}, ‖t i.val‖) ≤ Btorus →
    (∑' k : Subtype far, ‖p k.val‖) ≤ Bplane →
    ‖(∑' i, t i) - ∑' k, p k‖ ≤ Bshort + Btorus + Bplane := by
  intro Γ src I a J K R positive pick isShort alt t p far ht hp hShort hTorus hPlane
  let history k (owner : Fin (m+1) → Fin (k+1))
      (u : {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u}) :=
    (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner u).choose_spec.choose
  let data := (physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT w history).choose
  obtain ⟨hd, hFar⟩ := physicalT3_uvRegularPositiveLift_mem_planarCut_of_signedSlots D hT hH w
  let F : Subtype positive ≃ R := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w data hd
  unfold physicalT3_uvSmoothOriginalShortNormBound at hShort
  exact physicalT3_uvSmoothAlternating_regular_sub_le_of_originalLiftBounds D β ξ hT G S O cut r o w
    hρ hs F far hFar ht hp hShort.2 hTorus hPlane

end TiltedIsing.Impl.RG.Packet3

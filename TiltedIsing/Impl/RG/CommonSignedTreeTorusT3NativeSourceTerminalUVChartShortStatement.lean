-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortMemberStencilSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlaneDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularPositivePlaneTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- The short positive regular fibre at the original signed lift, with
the sum of the norms of the alternating chart differences. -/
@[expose] noncomputable def physicalT3_uvSmoothOriginalShortNormBound
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (B : ℝ) : Prop :=
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I := {i : PhysicalT3UVChartFibre T e // VacuumRegularInputs D i.2.2.1.val}
    let hist (i : I) := physicalT3_uvSmoothChartRegularHistory D e i.val i.property
    let J := Σ i : I, (hist i).Lifts hT
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ e) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {k : K // VacuumPlanarTupleRegular D k.2.2.1}
    let pick (i : I) := (hist i).shortestLift hT
    let isShort (j : J) := (hist j.1).treeLength hT j.2 < vacuumTreeSystole T / 4
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    let torus (i : I) := alt (physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o e κ ρ s hρ hs i.val)
    let planar (k : R) := alt (physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O
      (Subtype.val ∘ e) k.val.2.1 k.val.2.2.1 k.val.2.2.2.val
        (Nat.sub_add_cancel k.val.2.2.2.property) src κ ρ s hρ hs)
    let history _ owner u :=
      (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT e owner u).choose_spec.choose
    let data := physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT e history
    let hd := physicalT3_uvSmoothChartRegularPlaneOrders_degree_of_historyDegree D hT e history
      (fun _ owner u => physicalFieldRegularPlaneFastHistory_symm_degree_of_signedSlots D hT e owner u)
    let F := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT e data.choose hd
    let Short := {i : I // isShort ⟨i,pick i⟩ ∧ 2 ≤ i.val.2.2.2.degree}
    let diff (i : Short) := ‖torus i.val - planar (F ⟨⟨i.val,pick i.val⟩,i.property.2⟩)‖
    Summable diff ∧ (∑' i, diff i) ≤ B

end TiltedIsing.Impl.RG.Packet3

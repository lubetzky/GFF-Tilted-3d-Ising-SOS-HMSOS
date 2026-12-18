-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlanarHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftCut
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularPlaneInverse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlaneDegree
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlaneLength
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftPositiveInverse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularPositivePlaneTransport

/-! # The original planar cutoff on the signed all-order transport -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The signed fast-history maps give a positive-degree all-order
transport. A long lift lands in the original planar size and length
cutoff, with the same choice of signed map at every tuple. -/
theorem physicalT3_uvRegularPositiveLift_mem_planarCut_of_signedSlots
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let U k (owner : Fin (m+1) → Fin (k+1)) :=
      {u : VacuumPlanarTuple T (Subtype.val ∘ w) owner // VacuumPlanarTupleRegular D u}
    let J := {f : (Σ i : I, (a i).Lifts hT) // 2 ≤ f.1.val.2.2.2.degree}
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {j : K // VacuumPlanarTupleRegular D j.2.2.1}
    let len (f : J) := (a f.val.1).treeLength hT f.val.2
    let budget (j : R) :=
      2 * (∑ v, ((j.val.2.2.1.val.1 v).edges.card : ℝ)) + j.val.2.2.2.val.selectedLength
    let history k (owner : Fin (m+1) → Fin (k+1)) (u : U k owner) :=
      (physicalFieldRegularPlaneFastHistory_equiv_of_signedSlots D hT w owner u).choose_spec.choose
    let F := (physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT w history).choose
    ∃ hd : ∀ f, f.1.val.2.2.2.degree = (F f).2.2.2.degree,
      let G := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w F hd
      ∀ f : J, ¬ len f < vacuumTreeSystole T / 4 →
        (T.scale : ℝ) / (24*H) ≤ budget (G f) := by
  intro I a U J K R len budget history F
  have hd : ∀ f : (Σ i : I, (a i).Lifts hT),
      f.1.val.2.2.2.degree = (F f).2.2.2.degree := physicalT3_uvSmoothChartRegularPlaneOrders_degree_of_historyDegree D hT w history
    (fun _ owner u => physicalFieldRegularPlaneFastHistory_symm_degree_of_signedSlots D hT w owner u)
  let G : J ≃ R := physicalT3_uvRegularPositiveLift_equiv_of_degree D hT w F hd
  refine ⟨hd, ?_⟩
  have hLen (j : R) : len (G.symm j) ≤ budget j := by
    rcases j with ⟨⟨k,owner,u,g⟩,hu⟩
    let v : U k owner := ⟨u,hu⟩
    let read (f : Σ i : I, (a i).Lifts hT) := (a f.1).treeLength hT f.2
    have hPositive := physicalT3_uvRegularPositiveLift_symm_val_of_degree D hT w F hd
      ⟨⟨k,owner,u,g⟩,hu⟩
    have hInverse :=
      (physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT w history).choose_spec
        k owner v g.val
    have hParts := physicalFieldRegularPlaneFastHistory_symm_length_of_signedSlots D hT w owner v g.val
    have hLength : read (F.symm ⟨k,owner,v,g.val⟩) ≤
        (∑ v, 2 * ((u.val.1 v).edges.card : ℝ)) + g.val.selectedLength :=
      (congrArg read hInverse).le.trans hParts
    change read (G.symm ⟨⟨k,owner,u,g⟩,hu⟩).val ≤
      2 * (∑ v, ((u.val.1 v).edges.card : ℝ)) + g.val.selectedLength
    rw [Finset.mul_sum]
    exact (congrArg read hPositive).le.trans hLength
  exact physicalT3_uvRegularPositiveLift_mem_planarCut_of_inverseLength D hT hH w G hLen

end TiltedIsing.Impl.RG.Packet3

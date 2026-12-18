-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularLiftPositive
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- A long lifted history belongs to the original planar cutoff when
its inverse readback bounds lift length by endpoint size and selected
line length. This is the cutoff of the planar size and length budget. -/
theorem physicalT3_uvRegularPositiveLift_mem_planarCut_of_inverseLength
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {H : ℝ} (hH : D.shapeConstant ≤ H)
    {E : Finset CoefficientRgEdge} {m : ℕ} (w : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T w // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D w i.val i.property
    let J := {f : (Σ i : I, (a i).Lifts hT) // 2 ≤ f.1.val.2.2.2.degree}
    let K := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1))
      (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let R := {j : K // VacuumPlanarTupleRegular D j.2.2.1}
    let len (f : J) := (a f.val.1).treeLength hT f.val.2
    let budget (j : R) :=
      2 * (∑ v, ((j.val.2.2.1.val.1 v).edges.card : ℝ)) + j.val.2.2.2.val.selectedLength
    ∀ (F : J ≃ R), (∀ j : R, len (F.symm j) ≤ budget j) →
      ∀ f : J, ¬ len f < vacuumTreeSystole T / 4 →
        (T.scale : ℝ) / (24*H) ≤ budget (F f) := by
  intro I a J K R len budget F hLen f hf
  have hbound := hLen (F f)
  rw [F.symm_apply_apply] at hbound
  exact (vacuumTreeSystole_quarter_ge D hT hH).trans ((le_of_not_gt hf).trans hbound)

end TiltedIsing.Impl.RG.Packet3

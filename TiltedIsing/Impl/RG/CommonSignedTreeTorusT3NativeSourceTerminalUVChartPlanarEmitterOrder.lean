-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartSignedPlanarHistory

/-! # Emitted slots on the original short planar lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- Restrict the signed occurrence transport to the emitted block and
read its original planar labels in torus slot order. -/
theorem physicalT3_uvPlanarEmitterOrder_of_liftSlots
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m n d : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k d) (u : a.Lifts hT)
    (h : UVPlaneFastTupleHistory (a.planarLiftEquiv hT u).val.val.val.1)
    (hn : n + 2 = physicalT3OuterEmittedDegree a.outer)
    (hp : n + 2 = h.degree) :
    let N := physicalTorusOuterWords a.outer.1
    let P := vacuumBarePlanarWords (a.planarLiftEquiv hT u).val.val.val.1
    let L := firstTreeInputSlotLabel N
    let t := firstTreeChoiceRole (fun j => (L j).2 != 0) a.outer.2.1.val
    let s := firstTreeChoiceRole (fun j => !(firstTreeInputSlotLabel P j).2) h.1.val
    let es := firstTreeRoleExternalSlot t a.outer.2.1.property
    let ep := firstTreeRoleExternalSlot s h.1.property
    ∀ (F : Fin (Fintype.card (FirstTreeInputSlot N)) ≃ Fin (Fintype.card (FirstTreeInputSlot P)))
      (A : Fin (physicalT3OuterEmittedDegree a.outer) ≃ Fin h.degree),
      (∀ j, F (es j) = ep (A j)) →
      (∀ j, firstTreeInputSlotLabel P (F j) =
        (a.liftedSlot hT u j, decide ((L j).2 = 0))) →
      let π : Equiv.Perm (Fin (n+2)) := ((finCongr hn).trans A).trans (finCongr hp).symm
      ∀ i, (h.emitter (Fin.cast hp (π i))).2 =
        (a.liftedSlot hT u (es (Fin.cast hn i)), decide ((L (es (Fin.cast hn i))).2 = 0)) := by
  intro N P L t s es ep F A hA hF π i
  have hIndex : Fin.cast hp (π i) = A (Fin.cast hn i) :=
    (finCongr hp).apply_symm_apply (A (Fin.cast hn i))
  rw [hIndex]
  change firstTreeInputSlotLabel P (ep (A (Fin.cast hn i))) = _
  exact (congrArg (firstTreeInputSlotLabel P) (hA (Fin.cast hn i)).symm).trans
    (hF (es (Fin.cast hn i)))

end TiltedIsing.Impl.RG.Packet3

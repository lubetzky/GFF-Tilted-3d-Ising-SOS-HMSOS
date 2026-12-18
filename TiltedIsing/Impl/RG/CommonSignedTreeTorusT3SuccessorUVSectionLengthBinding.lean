-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVEmitterLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowCarrier
import Mathlib.Tactic

/-! # Bind the section length to its pinned emitter

At matching degree, the section length is the regular tuple length, the pinned emitter's distance
from the root, and the source margin one. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

/-- Distance from the pinned root of a section emitter. -/
@[expose] noncomputable def uvSectionEmitterDistance (T : RGTorusShape) (root : HexCoord)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ :=
  momentumNorm (rgIntegerDisplacement (uvSectionOwners T root x.1 - root))

private theorem sum_at_unique_root {ι : Type*} {n : ℕ} [Fintype ι] [DecidableEq ι]
    (g : ι → Fin n) (hg : Function.Injective g) (r : ι) (f : ι → ℝ)
    (hr : (g r).val = 0) :
    (∑ s, if (g s).val = 0 then f s else 0) = f r := by
  rw [Finset.sum_eq_single r]
  · simp [hr]
  · intro s _ hne
    have hs : (g s).val ≠ 0 := by
      intro hs0
      have hgr : g s = g r := Fin.ext (by simp [hs0, hr])
      exact hne (hg hgr)
    simp [hs]
  · simp

/-- The root displacement of a field history is the distance of its slot mapped to coordinate
zero. -/
theorem uvSectionRootLegDisplacement_eq_labelDistance
    {T : RGTorusShape} (root : HexCoord) {k d : ℕ}
    (h : UVNativeFieldHistory T k) (σ : Equiv.Perm (Fin d))
    (s : Fin (physicalT3OuterEmittedDegree h.val))
    (hd : d = physicalT3OuterEmittedDegree h.val)
    (hroot : (σ (Fin.cast hd.symm s)).val = 0) :
    uvSectionRootLegDisplacement T root σ h =
      momentumNorm (rgIntegerDisplacement (uvSectionOwners T root
        (rgBerezinCoordinateIndex T (physicalT3OuterEmittingLabel h.val s).1) - root)) := by
  let g : Fin (physicalT3OuterEmittedDegree h.val) → Fin d :=
    fun i => σ (Fin.cast hd.symm i)
  have hg : Function.Injective g := by
    intro a b hab
    exact Fin.cast_injective hd.symm (σ.injective hab)
  have hr : (g s).val = 0 := hroot
  unfold uvSectionRootLegDisplacement
  rw [dif_pos hd]
  rw [sum_at_unique_root g hg s _ hr]

/-- At matching degree, the root displacement is the tuple emitter distance for the slot sent to
receiver zero. -/
theorem uvSectionRootLegDisplacement_eq_emitterDistance_of_rootSlot
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} {k : ℕ} (root : HexCoord)
    {q : Fin (k+1) → TorusFirstTreesSmallPattern D T} {d : ℕ}
    (t : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T])))
    (σ : Equiv.Perm (Fin d)) (s : Fin t.degree) (hdeg : d = t.degree)
    (hroot : (σ (Fin.cast hdeg.symm s)).val = 0) :
    uvSectionRootLegDisplacement T root σ (uvFieldHistoryOfTree t) =
      uvSectionEmitterDistance T root (t.emitter s).2 := by
  have hd : d = physicalT3OuterEmittedDegree (uvFieldHistoryOfTree t).val :=
    hdeg.trans (uvFieldHistoryOfTree_degree t).symm
  rw [uvSectionRootLegDisplacement_eq_labelDistance root (uvFieldHistoryOfTree t) σ s hd hroot]
  rw [uvTupleEmitter_eq_label t s (fun _ => 0)]
  rfl

/-- The section length equals the tuple regular length plus the distance of its pinned emitter and
the margin one. -/
theorem uvSectionFieldLength_eq_regularLength_add_emitterDistance
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) (root : HexCoord) {k d : ℕ}
    (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (t : UVNativeTupleHistory (fun i => (.inl (q i).val : TorusFirstTreesInput T J[T])))
    (σ : Equiv.Perm (Fin d)) (s : Fin t.degree) (hdeg : d = t.degree)
    (hroot : (σ (Fin.cast hdeg.symm s)).val = 0) :
    uvSectionFieldLength D hT root σ (uvFieldHistoryOfTree t) =
      some (t.regularLength D hT q + uvSectionEmitterDistance T root (t.emitter s).2 + 1) := by
  rw [uvSectionFieldLength_eq_regularLength D hT root σ q t]
  rw [uvSectionRootLegDisplacement_eq_emitterDistance_of_rootSlot root t σ s hdeg hroot]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

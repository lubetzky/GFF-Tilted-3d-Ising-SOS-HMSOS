-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarFinite

/-! # Plane incidence slices with their actual physical slots

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Plane slots are squares of ℤ²;
they are not quotiented. Each slice retains its owning defect, sorting
direction and face normal, including empty slices. Their union is the
actual carried component footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

namespace SosLocalPlanarHistory
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}

/-- The direction of an actual planar defect (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
def defectAxis (h : SosLocalPlanarHistory φ S) : h.Defect → Fin 3 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The outer footprint or common-reference inner footprint used by the
stack cover, before cutting it into normal-and-slot slices. -/
def coverFaces (h : SosLocalPlanarHistory φ S) : h.Defect → Set OrientedReferenceFace :=
  Sum.elim h.outerFootprint (fun g => h.innerFootprint g ∩ orientedReferenceFaces φ.1)

theorem coverFaces_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.Defect) : (h.coverFaces d).Finite := by
  cases d with
  | inl a => exact h.outerFootprint_finite hS a
  | inr g => exact (h.innerFootprint_finite hS g).inter_of_left _

/-- One source incidence slice, retaining the actual square of the plane
and the face normal rather than identifying their period orbits. -/
def sliceFaces (h : SosLocalPlanarHistory φ S) (d : h.Defect)
    (v : Square) (j : Fin 3) : Set OrientedReferenceFace :=
  {q ∈ h.coverFaces d | q.1.2 = j ∧ axisPlanePoint (h.defectAxis d) q.1.1 = v}

theorem sliceFaces_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.Defect) (v : Square) (j : Fin 3) : (h.sliceFaces d v j).Finite :=
  (h.coverFaces_finite hS d).subset (fun _ hq => hq.1)

/-- All slot-and-normal slices recover precisely the unsliced physical
footprint, with no injectivity or diameter premise. -/
theorem coverFaces_eq_slices (h : SosLocalPlanarHistory φ S) (d : h.Defect) :
    h.coverFaces d = ⋃ v, ⋃ j, h.sliceFaces d v j := by
  ext q
  constructor
  · intro hq
    exact Set.mem_iUnion₂.mpr ⟨axisPlanePoint (h.defectAxis d) q.1.1, q.1.2,
      hq, rfl, rfl⟩
  · intro hq
    obtain ⟨_, _, hq⟩ := Set.mem_iUnion₂.mp hq
    exact hq.1

/-- The actual finite set of nonempty planar incidence slots for a defect.
This carrier counts a geometric slot once even if it contains many faces. -/
def sliceSlots (h : SosLocalPlanarHistory φ S) (d : h.Defect) : Set (Square × Fin 3) :=
  (fun q : OrientedReferenceFace => (axisPlanePoint (h.defectAxis d) q.1.1, q.1.2)) ''
    h.coverFaces d

theorem sliceSlots_finite (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.Defect) : (h.sliceSlots d).Finite := (h.coverFaces_finite hS d).image _

theorem mem_sliceSlots_iff (h : SosLocalPlanarHistory φ S) (d : h.Defect)
    (v : Square) (j : Fin 3) :
    (v, j) ∈ h.sliceSlots d ↔ (h.sliceFaces d v j).Nonempty := by
  constructor
  · rintro ⟨q, hq, he⟩
    exact ⟨q, hq, congrArg Prod.snd he, congrArg Prod.fst he⟩
  · rintro ⟨q, hq, hj, hv⟩
    exact ⟨q, hq, Prod.ext hv hj⟩

/-- The full plane stack-cover union equals the actual carried footprint
of the component. The proof uses the creating-owner reduction, so it
also covers faces produced by more than one outer candidate. -/
theorem componentFootprint_eq_slices (h : SosLocalPlanarHistory φ S)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ v, ⋃ j, h.sliceFaces d v j := by
  rw [← show (⋃ d ∈ C.supp, h.coverFaces d) =
    (⋃ d ∈ C.supp, ⋃ v, ⋃ j, h.sliceFaces d v j) by
      simp only [← coverFaces_eq_slices]]
  rw [h.componentFootprint_eq_outer_union_common]
  ext q
  constructor
  · rintro (hq | hq)
    · obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨Sum.inl a, ha, hqa⟩
    · obtain ⟨g, hg, hqg⟩ := Set.mem_iUnion₂.mp hq
      exact Set.mem_iUnion₂.mpr ⟨Sum.inr g, hg, hqg⟩
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    cases d with
    | inl a => exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hd, hqd⟩)
    | inr g => exact Or.inr (Set.mem_iUnion₂.mpr ⟨g, hd, hqd⟩)

/-- Empty slots can be removed from the plane stack cover without changing
any covered face. This is the finite index used for the planar coefficient. -/
theorem componentFootprint_eq_nonemptySlices (h : SosLocalPlanarHistory φ S)
    (C : h.overlapGraph.ConnectedComponent) :
    h.componentFootprint C =
      ⋃ d ∈ C.supp, ⋃ p ∈ h.sliceSlots d, h.sliceFaces d p.1 p.2 := by
  rw [h.componentFootprint_eq_slices]
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨v, j, hq⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨d, hd, Set.mem_iUnion₂.mpr
      ⟨(v,j), (h.mem_sliceSlots_iff d v j).mpr ⟨q, hq⟩, hq⟩⟩
  · intro hq
    obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨p, _, hq⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨d, hd, Set.mem_iUnion₂.mpr ⟨p.1, p.2, hq⟩⟩

end SosLocalPlanarHistory
end
end TiltedIsing.Impl.Sos
end

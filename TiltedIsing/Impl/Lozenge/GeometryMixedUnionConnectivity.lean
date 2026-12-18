-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedGasBijection

/-!
# Connected patterns of overlap components

Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]: connected enlarged patterns joined by shared lozenges
have connected union in the actual honeycomb triangle-support graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set SimpleGraph TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A connected mixed summand has a connected union pattern. -/
theorem mixedSummand_pattern_connected (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F) :
    (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected := by
  let H := honeycomb.induce (triangleSupport P : Set HexVertex)
  let G := (enlargedPatternOverlapGraph φ β hR).induce (F : Set _)
  have hsub (D : ↥F) : triangleSupport (enlargedPattern φ β hR D.val) ⊆ triangleSupport P := by
    apply triangleSupport_mono
    intro e he
    rw [← hF.2.2.2.2]
    exact Finset.mem_biUnion.mpr ⟨D.val,D.property,he⟩
  have hc (D : ↥F) := enlargedPattern_connected φ β hR D.val (hF.2.1 D.val D.property)
  let r (D : ↥F) : ↥(triangleSupport (enlargedPattern φ β hR D.val)) :=
    Classical.choice (hc D).nonempty
  let f (D : ↥F) : (honeycomb.induce
      (triangleSupport (enlargedPattern φ β hR D.val) : Set HexVertex)) →g H :=
    { toFun := fun v => ⟨v.val,hsub D v.property⟩
      map_rel' := by intro u v huv; exact huv }
  have localReach (D : ↥F) (u v : ↥(triangleSupport (enlargedPattern φ β hR D.val))) :
      H.Reachable (f D u) (f D v) := ((hc D).preconnected u v).map (f D)
  have link {D E : ↥F} (hDE : G.Adj D E) : H.Reachable (f D (r D)) (f E (r E)) := by
    obtain ⟨e,heD,heE⟩ := Finset.not_disjoint_iff.mp hDE.2
    let u : ↥(triangleSupport (enlargedPattern φ β hR D.val)) :=
      ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,heD,Or.inl rfl⟩⟩
    let v : ↥(triangleSupport (enlargedPattern φ β hR E.val)) :=
      ⟨e.1,(mem_triangleSupport_iff _ _).mpr ⟨e,heE,Or.inl rfl⟩⟩
    exact (localReach D (r D) u).trans (localReach E v (r E))
  have roots {D E : ↥F} (p : G.Walk D E) : H.Reachable (f D (r D)) (f E (r E)) := by
    induction p with
    | nil => exact .refl _
    | cons h p ih => exact (link h).trans ih
  obtain ⟨D,hD⟩ := hF.1
  let d : ↥F := ⟨D,hD⟩
  apply (connected_iff_exists_forall_reachable H).mpr
  refine ⟨f d (r d),?_⟩
  intro v
  obtain ⟨e,he,hve⟩ := (mem_triangleSupport_iff P v.val).mp v.property
  rw [← hF.2.2.2.2] at he
  obtain ⟨E,hE,heE⟩ := Finset.mem_biUnion.mp he
  let e' : ↥F := ⟨E,hE⟩
  let w : ↥(triangleSupport (enlargedPattern φ β hR E)) :=
    ⟨v.val,(mem_triangleSupport_iff _ _).mpr ⟨e,heE,hve⟩⟩
  exact (roots ((hF.2.2.2.1.preconnected d e').some)).trans (localReach e' (r e') w)

/-- Every pattern with an actual coefficient summand lies in the
reference tiling and is connected (Step 3 of the proof of Lemma 3.11 [`st:mixed-locality-gas`]). -/
theorem mixedSummand_pattern (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex))
    (F : Finset (Finset Square)) (hF : IsPlanarMixedSummand φ β hR P F) :
    (P : Set _) ⊆ φ.tiling ∧
      (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected := by
  refine ⟨?_,mixedSummand_pattern_connected φ β hR P F hF⟩
  rw [← hF.2.2.2.2]
  exact mixedFamilyPattern_subset_tiling φ β hR F

end
end TiltedIsing.Impl.Lozenge

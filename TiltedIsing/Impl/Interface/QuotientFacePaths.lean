-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.GraphSurfaceFootprint
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

/-! # Paths in physical face orbits

Lemma 3.16 [`lem:sos-carried-components`] include noncontractible supports.
The graph here is the image of physical edge adjacency on the physical face quotient. Paths in its induced patches cannot leave the
patch. A collapsed physical edge becomes a zero-length path.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

/-- Physical edge adjacency after identifying prescribed periods. -/
def quotientPhysicalFaceGraph (Q : FiniteTransverseQuotient) :
    SimpleGraph (QuotientOrientedFace Q) := physicalFaceGraph.map (quotientOrientedFace Q)

/-- Path inside the physical orbit image of a footprint, Lemma 3.16 [`lem:sos-carried-components`]. -/
def FaceOrbitReach (Q : FiniteTransverseQuotient) (P : Set OrientedReferenceFace)
    (q r : OrientedReferenceFace) : Prop :=
  ∃ (hq : quotientOrientedFace Q q ∈ quotientOrientedFace Q '' P)
    (hr : quotientOrientedFace Q r ∈ quotientOrientedFace Q '' P),
    ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' P)).Reachable
      ⟨quotientOrientedFace Q q, hq⟩ ⟨quotientOrientedFace Q r, hr⟩

theorem FaceOrbitReach.refl (Q : FiniteTransverseQuotient) {P : Set OrientedReferenceFace}
    {q : OrientedReferenceFace} (hq : q ∈ P) : FaceOrbitReach Q P q q :=
  ⟨⟨q,hq,rfl⟩, ⟨q,hq,rfl⟩, .refl _⟩

theorem FaceOrbitReach.symm {Q : FiniteTransverseQuotient} {P : Set OrientedReferenceFace}
    {q r : OrientedReferenceFace} (h : FaceOrbitReach Q P q r) : FaceOrbitReach Q P r q := by
  obtain ⟨hq,hr,h⟩ := h; exact ⟨hr,hq,h.symm⟩

theorem FaceOrbitReach.trans {Q : FiniteTransverseQuotient} {P : Set OrientedReferenceFace}
    {q r s : OrientedReferenceFace} (h : FaceOrbitReach Q P q r)
    (h' : FaceOrbitReach Q P r s) : FaceOrbitReach Q P q s := by
  obtain ⟨hq,hr,h⟩ := h; obtain ⟨_,hs,h'⟩ := h'; exact ⟨hq,hs,h.trans h'⟩

theorem FaceOrbitReach.of_orbit_eq (Q : FiniteTransverseQuotient)
    {P : Set OrientedReferenceFace} {q r : OrientedReferenceFace} (hq : q ∈ P)
    (he : quotientOrientedFace Q q = quotientOrientedFace Q r) : FaceOrbitReach Q P q r := by
  refine ⟨⟨q,hq,rfl⟩, ⟨q,hq,he⟩, ?_⟩
  have he' : (⟨quotientOrientedFace Q q, ⟨q,hq,rfl⟩⟩ : ↥(quotientOrientedFace Q '' P)) =
      ⟨quotientOrientedFace Q r, ⟨q,hq,he⟩⟩ := Subtype.ext he
  rw [he']

/-- An actual physical patch path descends to a path in its orbit image. -/
theorem PatchFaceReach.orbits (Q : FiniteTransverseQuotient)
    {P : Set OrientedReferenceFace} {q r : OrientedReferenceFace}
    (h : PatchFaceReach P q r) : FaceOrbitReach Q P q r := by
  obtain ⟨hq,hr,h⟩ := h
  have hp := ((physicalFaceGraph.induce P).reachable_iff_reflTransGen _ _).mp h
  have aux : ∀ {a b : ↥P}, Relation.ReflTransGen (physicalFaceGraph.induce P).Adj a b →
      FaceOrbitReach Q P a.val b.val := by
    intro a b hp
    induction hp with
    | refl => exact FaceOrbitReach.refl Q a.property
    | @tail b c hp hbc ih =>
      apply ih.trans
      by_cases he : quotientOrientedFace Q b.val = quotientOrientedFace Q c.val
      · exact FaceOrbitReach.of_orbit_eq Q b.property he
      · exact ⟨⟨b.val,b.property,rfl⟩, ⟨c.val,c.property,rfl⟩,
          SimpleGraph.Adj.reachable (SimpleGraph.map_adj_apply' hbc he)⟩
  exact aux hp

/-- Passing to a larger footprint retains all vertices and edges of a path. -/
theorem FaceOrbitReach.mono {Q : FiniteTransverseQuotient}
    {P P' : Set OrientedReferenceFace} (hPP' : P ⊆ P')
    {q r : OrientedReferenceFace} (h : FaceOrbitReach Q P q r) : FaceOrbitReach Q P' q r := by
  obtain ⟨hq,hr,h⟩ := h
  have hm := Set.image_mono (f := quotientOrientedFace Q) hPP'
  let f : ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' P)) →g
      ((quotientPhysicalFaceGraph Q).induce (quotientOrientedFace Q '' P')) :=
    ⟨fun v => ⟨v.val, hm v.property⟩, fun ha => ha⟩
  exact ⟨hm hq, hm hr, h.map f⟩

/-- A support-period identification also identifies its unique reference dots.
This is valid in every sorting direction, including for folded references. -/
theorem axisColumnDot_orbit_eq {n Θ₁ Θ₂ : ℕ+}
    (i : Fin 3) (σ : PeriodicTorusSurface n Θ₁ Θ₂) (h : Square → ℤ)
    (hg : AxisHeightGraph i σ.1 h) (a b : Square)
    (hab : (QuotientAddGroup.mk a : AxisSquareTorus n Θ₁ Θ₂ i) = QuotientAddGroup.mk b) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (axisColumnDot i a (h a)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) (axisColumnDot i b (h b)) := by
  obtain ⟨p,hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hab
  let t := physicalPeriods n Θ₁ Θ₂ p
  let c := axisColumnCube i a (h a - 1)
  let d := c - t
  have ht : axisPlanePoint i t = a - b := hp
  have hd : axisPlanePoint i d = b := by
    have he := map_sub (axisProjection i) c t
    change axisPlanePoint i d = axisPlanePoint i c - axisPlanePoint i t at he
    rw [show axisPlanePoint i c = a by exact axisColumnCube_plane i a _, ht] at he
    simpa using he
  have hper : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (c - d) := by
    apply (mem_physicalLattice n Θ₁ Θ₂ _).mp
    exact ⟨p, by change physicalPeriods n Θ₁ Θ₂ p = c - (c - t); dsimp [t]; abel⟩
  have hc : σ.1 c = true := by dsimp [c]; rw [hg a _]; simp
  have hc' : σ.1 (c + TiltedIsing.unitVec i) = false := by
    dsimp [c]; rw [← axisColumnCube_succ, hg]; simp
  have hs := spin_eq_of_period n Θ₁ Θ₂ σ.property.choose σ.1 σ.property.choose_spec hper
  have hs' := spin_eq_of_period n Θ₁ Θ₂ σ.property.choose σ.1 σ.property.choose_spec
    (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      ((c + TiltedIsing.unitVec i) - (d + TiltedIsing.unitVec i)) from by
      simpa only [add_sub_add_right_eq_sub] using hper)
  have hd₀ : σ.1 (axisColumnCube i b (cubeCoord d i)) = true := by
    rw [← hd, axisColumnCube_eta]; exact hs.trans hc
  have hd₁ : σ.1 (axisColumnCube i b (cubeCoord d i + 1)) = false := by
    rw [axisColumnCube_succ, ← hd, axisColumnCube_eta]; exact hs'.trans hc'
  rw [hg] at hd₀ hd₁
  have hk : cubeCoord d i = h b - 1 := by
    have hk₀ := of_decide_eq_true hd₀
    have hk₁ := of_decide_eq_false hd₁
    omega
  have hdc : d = axisColumnCube i b (h b - 1) := by
    rw [← hk, ← hd, axisColumnCube_eta]
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [interface_quotientPhysicalPeriods]
      change c - axisColumnCube i b (h b - 1) ∈ physicalLattice n Θ₁ Θ₂
      rw [← hdc]
      exact (mem_physicalLattice n Θ₁ Θ₂ _).mpr hper
    · rfl
  · rfl

end TiltedIsing.Impl.Interface

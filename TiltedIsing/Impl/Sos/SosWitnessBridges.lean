-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.Sos.StackCoverFootprintDecomposition
public import TiltedIsing.Impl.Sos.StackCoverIncidenceExactRows
public import TiltedIsing.Impl.Interface.ReferenceOrbitIncidence
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintCover
public import TiltedIsing.Impl.Transfer.InterfaceTranslateCanonicalPiece
@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
noncomputable local instance sosWitnessPeriodicTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
/-- Choose the positive plaquette lift of a quotient face in the final monotone reference
(Proposition 3.21 [`prop:sos-witness`]). -/
noncomputable def sosWitnessFaceLift {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) : SurfacePlaquette φ.1 := by
  classical
  let q : OrientedReferenceFace := Classical.choose t.property
  have hq := Classical.choose_spec t.property
  have hpositive := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq.1
  exact ⟨q.1, by simpa using hpositive.2⟩
/-- Restore the positive physical orientation to a monotone surface face. -/
def sosWitnessFaceOrientation {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (q : SurfacePlaquette φ.1) : OrientedReferenceFace :=
  ((q.val.1, q.val.2), true)
/-- The chosen positive face has the quotient orbit from which it was chosen. -/
theorem sosWitnessFaceLift_orbit {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) t)) = t.1 := by
  classical
  let q : OrientedReferenceFace := Classical.choose t.property
  have hq := Classical.choose_spec t.property
  have hpositive := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq.1
  have hface : sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) t) = q := by
    apply Prod.ext
    · rfl
    · exact hpositive.1.symm
  rw [hface]
  exact hq.2
/-- The honeycomb tile represented by an oriented physical face orbit in the final
reference. -/
noncomputable def sosStackCoverTileToPeriodicTile {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ) : PeriodicTile n Θ₁ Θ₂ :=
  projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge φ.1 (sosWitnessFaceLift (hφ := hφ) t))
private theorem sosWitness_faceProjection_eq_of_orbit_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (q r : SurfacePlaquette φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1.1, q.1.2), true) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((r.1.1, r.1.2), true)) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r) := by
  let F := physicalFootprintReference φ hφ
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hnormal : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [interface_quotientPhysicalPeriods] at hmem
  have hface : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
    refine ⟨q.1.1 - r.1.1, hperiod, ?_, hnormal⟩
    abel
  exact (F.projectFace_eq_iff q r).2 hface
private theorem sosWitness_orbit_eq_of_faceProjection_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (q r : SurfacePlaquette φ.1)
    (hproject : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r)) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1.1, q.1.2), true) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((r.1.1, r.1.2), true) := by
  let F := physicalFootprintReference φ hφ
  obtain ⟨γ, hγ, hcoord, hnormal⟩ := (F.projectFace_eq_iff q r).1 hproject
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [interface_quotientPhysicalPeriods]
      have hsub : q.1.1 - r.1.1 = γ := by rw [hcoord]; abel
      rw [hsub]
      exact hγ
    · exact hnormal
  · rfl
/-- The map from actual quotient reference faces to quotient honeycomb lozenges is injective
and has exactly the projected reference tiling as its range. This is the carrier bridge needed
to transfer the history incidence to `StackCoverPiece` (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverTileToPeriodicTile_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Function.Injective (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) := by
  intro x y hxy
  apply Subtype.ext
  have hqOrbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) x)) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) y)) := by
    exact sosWitness_orbit_eq_of_faceProjection_eq (hφ := hφ) _ _ hxy
  exact (sosWitnessFaceLift_orbit (hφ := hφ) x).symm.trans
    (hqOrbit.trans (sosWitnessFaceLift_orbit (hφ := hφ) y))
/-- Every projected reference lozenge is represented by exactly one oriented face orbit in the
SOS stack-cover carrier (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverTileToPeriodicTile_range {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Set.range (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨surfacePlaquetteEdge φ.1 (sosWitnessFaceLift (hφ := hφ) s), ?_, rfl⟩
    exact ⟨sosWitnessFaceLift (hφ := hφ) s, rfl⟩
  · rintro ⟨e, ⟨q, rfl⟩, rfl⟩
    have hqpos : sosWitnessFaceOrientation q ∈ orientedReferenceFaces φ.1 := by
      refine ⟨?_, q.property.1⟩
      change φ.1 q.val.1 ≠ φ.1 (q.val.1 + TiltedIsing.unitVec q.val.2)
      have hqprop := q.property
      change φ.1 q.val.1 = true ∧
        φ.1 (q.val.1 + TiltedIsing.unitVec q.val.2) = false at hqprop
      rw [hqprop.1, hqprop.2]
      decide
    let s : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation q), ⟨_, hqpos, rfl⟩⟩
    refine ⟨s, ?_⟩
    have hOrbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) s)) =
          quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (sosWitnessFaceOrientation q) := by
      rw [sosWitnessFaceLift_orbit (hφ := hφ) s]
    exact sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ)
      (sosWitnessFaceLift (hφ := hφ) s) q hOrbit
/-- The finite set of physical face orbits in the carried footprint of one canonical history
component (Proposition 3.21 [`prop:sos-witness`]). -/
noncomputable def sosStackCoverComponentFaceTiles {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Finset (SosStackCoverTile n Θ₁ Θ₂ φ) := by
  classical
  exact Finset.univ.filter fun t =>
    ∃ q ∈ Interface.historyFootprint h C,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1
/-- The component's oriented face-orbit pattern is exactly covered by its nonempty
normal-and-slot incidences (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). This is the finite face-carrier
form of the union step before each incidence is represented by its singleton or straight row. -/
theorem sosStackCover_componentFaceTiles_eq_actualOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentFaceTiles h C =
      Finset.univ.biUnion fun i : SosStackCoverActualPieceIndex h C =>
        sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨_, ⟨q, hqP, hqt⟩⟩ := Finset.mem_filter.mp ht
    obtain ⟨hdecomp, _, _⟩ := sosStackCover_footprintDecomposition h C
    rw [hdecomp] at hqP
    rcases hqP with houter | hinner
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp houter
      have haRef : q ∈ Interface.orientedReferenceFaces φ.1 := by
        change q ∈ Interface.axisReferenceFootprint 0 φ.1 _ at ha
        exact ha.1
      let s : SosStackCoverTile n Θ₁ Θ₂ φ :=
        ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          ⟨q, haRef, rfl⟩⟩
      have hst : t = s := by apply Subtype.ext; exact hqt.symm
      obtain ⟨i, hiOwner, hit⟩ := sosStackCoverOuterFootprintTile_hasActualPiece
        h C a.1 a.2 s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, ha, rfl⟩⟩)
      refine Finset.mem_biUnion.mpr ⟨Sum.inl i, Finset.mem_univ _, ?_⟩
      simpa [sosStackCoverActualPieceCandidate, hst] using hit
    · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hinner
      let s : SosStackCoverTile n Θ₁ Θ₂ φ :=
        ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
          ⟨q, hg.2, rfl⟩⟩
      have hst : t = s := by apply Subtype.ext; exact hqt.symm
      obtain ⟨i, hiOwner, hit⟩ := sosStackCoverInnerFootprintTile_hasActualPiece
        h C g.1 g.2 s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, hg, rfl⟩⟩)
      refine Finset.mem_biUnion.mpr ⟨Sum.inr i, Finset.mem_univ _, ?_⟩
      simpa [sosStackCoverActualPieceCandidate, hst] using hit
  · intro ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    have hsubset := (sosStackCoverIncidenceOfComponent h C).piece_subset i
    cases i with
    | inl o =>
        have hmem : t ∈ sosStackCoverOuterFootprintTiles h o.1.1.1 := by
          change t ∈ Sum.elim
            (sosStackCoverIncidenceOfComponent h C).outerFootprint
            (sosStackCoverIncidenceOfComponent h C).innerFootprint
            (Sum.inl o.1.1.1)
          exact hsubset hi
        rcases Finset.mem_filter.mp hmem with ⟨_, ⟨q, hq, hqt⟩⟩
        have howner : Sum.inl o.1.1.1 ∈ C.supp := o.1.property.1
        have hfoot : q ∈ Interface.historyFootprint h C :=
          Set.mem_iUnion₂.mpr ⟨Sum.inl o.1.1.1, howner, hq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hfoot, hqt⟩
    | inr o =>
        have hmem : t ∈ sosStackCoverInnerFootprintTiles h o.1.1.1 := by
          change t ∈ Sum.elim
            (sosStackCoverIncidenceOfComponent h C).outerFootprint
            (sosStackCoverIncidenceOfComponent h C).innerFootprint
            (Sum.inr o.1.1.1)
          exact hsubset hi
        rcases Finset.mem_filter.mp hmem with ⟨_, ⟨q, hq, hqt⟩⟩
        have howner : Sum.inr o.1.1.1 ∈ C.supp := o.1.property.1
        have hcarrier : q ∈ Interface.historyCarriedFootprint h o.1.1.1 := by
          have hcommon : q ∈ Interface.orientedReferenceFaces h.intermediate ∩
              Interface.orientedReferenceFaces φ.1 := by
            refine ⟨?_, hq.2⟩
            have hqInner := hq.1
            change q ∈ Interface.axisReferenceFootprint 1 h.intermediate _ at hqInner
            exact hqInner.1
          have hsingleton := Interface.historyFaceCarrier_eq_singleton h q hcommon
          change q ∈ ⋃ r ∈ Interface.historyInnerFootprint h o.1.1.1,
            Interface.historyFaceCarrier h r
          exact Set.mem_iUnion₂.mpr ⟨q, hq.1, by rw [hsingleton]; simp⟩
        have hfoot : q ∈ Interface.historyFootprint h C :=
          Set.mem_iUnion₂.mpr ⟨Sum.inr o.1.1.1, howner, hcarrier⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hfoot, hqt⟩
/-- The quotient map is injective on the straight row cut out by one inner wall stack.
Its lift keeps the first and third cube coordinates fixed, and a physical period with both
coordinates fixed is zero (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
private theorem sosStackCoverInnerStraightRow_project_injective
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (s : InnerWallStack n Θ₁ Θ₂ M h.intermediate)
    (J : StraightRow)
    (hcommonNonempty : (innerStackCommonFaces φ.1 s).Nonempty)
    (htiles : J.tiles = innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s)) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  classical
  let F := Interface.physicalFootprintReference φ hφ
  obtain ⟨y₀, hy₀⟩ := hcommonNonempty
  obtain ⟨hy₀range, hmatch₀⟩ := Finset.mem_filter.mp hy₀
  have hw₀ := s.wallFaces y₀ hy₀range
  have hleft₀ : φ.1 (innerStackFaceBase s y₀) = s.orientationPositive :=
    hmatch₀.1.symm.trans hw₀.1
  have hright₀ :
      φ.1 (innerStackFaceBase s y₀ + TiltedIsing.unitVec s.axis) =
        !s.orientationPositive := hmatch₀.2.symm.trans hw₀.2
  have hdiff₀ :
      φ.1 (innerStackFaceBase s y₀) ≠
        φ.1 (innerStackFaceBase s y₀ + TiltedIsing.unitVec s.axis) := by
    rw [hleft₀, hright₀]
    cases s.orientationPositive <;> decide
  let q₀ : Interface.OrientedReferenceFace :=
    ((innerStackFaceBase s y₀, s.axis), s.orientationPositive)
  have hq₀ : q₀ ∈ Interface.orientedReferenceFaces φ.1 := by
    change (φ.1 (innerStackFaceBase s y₀) ≠
      φ.1 (innerStackFaceBase s y₀ + TiltedIsing.unitVec s.axis) ∧
      φ.1 (innerStackFaceBase s y₀) = s.orientationPositive)
    exact ⟨hdiff₀, hleft₀⟩
  have hpositive : s.orientationPositive = true :=
    (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q₀ hq₀).1
  let faceAt : ∀ y, y ∈ innerStackCommonFaces φ.1 s → SurfacePlaquette φ.1 :=
    fun y hy => by
      obtain ⟨hyrange, hmatch⟩ := Finset.mem_filter.mp hy
      have hw := s.wallFaces y hyrange
      have hleft : φ.1 (innerStackFaceBase s y) = true := by
        calc
          φ.1 (innerStackFaceBase s y) = s.orientationPositive :=
            hmatch.1.symm.trans hw.1
          _ = true := hpositive
      have hright :
          φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) = false := by
        calc
          φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
              !s.orientationPositive := hmatch.2.symm.trans hw.2
          _ = false := by rw [hpositive]; rfl
      refine ⟨(innerStackFaceBase s y, s.axis), ?_⟩
      change IsSurfacePlaquette φ.1 (innerStackFaceBase s y) s.axis
      exact ⟨hleft, hright⟩
  intro e he f hf hef
  rw [htiles] at he hf
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he
  obtain ⟨z, hz, hfq⟩ := Finset.mem_image.mp hf
  have hproj : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.1 (faceAt y hy)) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 (faceAt z hz)) := by
    have he' : e = surfacePlaquetteEdge φ.1 (faceAt y hy) := by
      simpa [surfacePlaquetteEdge, faceAt] using heq.symm
    have hf' : f = surfacePlaquetteEdge φ.1 (faceAt z hz) := by
      simpa [surfacePlaquetteEdge, faceAt] using hfq.symm
    rw [he', hf'] at hef
    exact hef
  obtain ⟨γ, hγ, hbase, _⟩ :=
    (F.projectFace_eq_iff (faceAt y hy) (faceAt z hz)).mp hproj
  have hbase' : innerStackFaceBase s y =
      innerStackFaceBase s z + γ := by
    change (faceAt y hy).val.1 = (faceAt z hz).val.1 + γ at hbase
    simpa [faceAt] using hbase
  have hfirst : (innerStackFaceBase s y).1 = (innerStackFaceBase s z).1 := by
    rcases s.axis_cases with haxis | haxis
    · simp [innerStackFaceBase, innerStackFaceBaseCoords, haxis]
    · simp [innerStackFaceBase, innerStackFaceBaseCoords, haxis]
  have hthird : (innerStackFaceBase s y).2.2 =
      (innerStackFaceBase s z).2.2 := by
    rcases s.axis_cases with haxis | haxis
    · simp [innerStackFaceBase, innerStackFaceBaseCoords, haxis]
    · simp [innerStackFaceBase, innerStackFaceBaseCoords, haxis]
  have hγfirst : γ.1 = 0 := by
    have hh := congrArg (fun c : Cube => c.1) hbase'
    rw [hfirst] at hh
    simp [Prod.add_def] at hh
    omega
  have hγthird : γ.2.2 = 0 := by
    have hh := congrArg (fun c : Cube => c.2.2) hbase'
    rw [hthird] at hh
    simp [Prod.add_def] at hh
    omega
  obtain ⟨p, rfl⟩ := hγ
  have hp₁ : p.1 = 0 := by
    have hh : p.1 * (n : ℕ) = 0 := by simpa [physicalPeriods] using hγfirst
    have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
    exact (mul_eq_zero.mp hh).resolve_right hn
  have hp₂ : p.2 = 0 := by
    have hh : -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) = 0 := by
      simpa [physicalPeriods] using hγthird
    rw [hp₁] at hh
    have hh' : p.2 * (Θ₂ : ℕ) = 0 := by omega
    have hΘ₂ : ((Θ₂ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Θ₂.ne_zero
    exact (mul_eq_zero.mp hh').resolve_right hΘ₂
  have hγzero : physicalPeriods n Θ₁ Θ₂ p = 0 := by
    simp [physicalPeriods, hp₁, hp₂]
  rw [hγzero, add_zero] at hbase'
  have hyz : y = z := by
    have hh := congrArg (fun c : Cube => c.2.1) hbase'
    rcases s.axis_cases with haxis | haxis
    · simpa [innerStackFaceBase, innerStackFaceBaseCoords, haxis] using hh
    · simpa [innerStackFaceBase, innerStackFaceBaseCoords, haxis] using hh
  calc
    e = plaquetteEdge (innerStackFaceBase s y) s.axis := heq.symm
    _ = plaquetteEdge (innerStackFaceBase s z) s.axis := by rw [hyz]
    _ = f := hfq
/-- A nonempty inner normal-and-slot occurrence is the quotient projection of an actual
`StackCoverPiece` row. This packages the interval theorem for `InnerWallStack` together with the
face-orbit to periodic-tile map (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverInnerOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 ≠ 0) :
    ∃ J : StraightRow,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ (.inr J) ∧
      (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  classical
  obtain ⟨M, s, lo, hi, J, hinterval, htiles, hocc⟩ :=
    sosStackCoverInnerOccurrence_is_oneStraightRow h C i hkind
  have hcommonNonempty : (innerStackCommonFaces φ.1 s).Nonempty := by
    obtain ⟨t, ht⟩ := i.2
    have ht' : t ∈ sosStackCoverProjectedStackTiles h s := by
      rw [← hocc]
      exact ht
    change ∃ y ∈ innerStackCommonFaces φ.1 s, _ at ht'
    rcases ht' with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  have hpositive : s.orientationPositive = true := by
    obtain ⟨y, hy⟩ := hcommonNonempty
    have hy' := Finset.mem_filter.mp hy
    have hw := s.wallFaces y hy'.1
    have hmatch := hy'.2
    change h.intermediate (innerStackFaceBase s y) = φ.1 (innerStackFaceBase s y) ∧
      h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
        φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) at hmatch
    have hleft : φ.1 (innerStackFaceBase s y) = s.orientationPositive :=
      hmatch.1.symm.trans hw.1
    have hright : φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
        !s.orientationPositive := hmatch.2.symm.trans hw.2
    let q : Interface.OrientedReferenceFace :=
      ((innerStackFaceBase s y, s.axis), s.orientationPositive)
    have hq : q ∈ Interface.orientedReferenceFaces φ.1 := by
      change φ.1 (innerStackFaceBase s y) ≠
          φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) ∧
        φ.1 (innerStackFaceBase s y) = s.orientationPositive
      refine ⟨?_, hleft⟩
      rw [hleft, hright]
      cases s.orientationPositive <;> decide
    exact (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).1
  let faceAt : ∀ (y : ℤ), y ∈ innerStackCommonFaces φ.1 s → SurfacePlaquette φ.1 :=
      fun y hy => by
      have hy' := Finset.mem_filter.mp hy
      have hw := s.wallFaces y hy'.1
      have hmatch := hy'.2
      change h.intermediate (innerStackFaceBase s y) = φ.1 (innerStackFaceBase s y) ∧
        h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
          φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) at hmatch
      have hleft : φ.1 (innerStackFaceBase s y) = true := by
        calc
          φ.1 (innerStackFaceBase s y) = h.intermediate (innerStackFaceBase s y) :=
            hmatch.1.symm
          _ = s.orientationPositive := hw.1
          _ = true := hpositive
      have hright : φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) = false := by
        calc
          φ.1 (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) =
              h.intermediate (innerStackFaceBase s y + TiltedIsing.unitVec s.axis) :=
            hmatch.2.symm
          _ = !s.orientationPositive := hw.2
          _ = false := by rw [hpositive]; rfl
      exact ⟨(innerStackFaceBase s y, s.axis), ⟨hleft, hright⟩⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      have hu' : u ∈ sosStackCoverProjectedStackTiles h s := by
        rw [← hocc]
        exact hu
      change ∃ y ∈ innerStackCommonFaces φ.1 s,
        u.1 = Interface.quotientOrientedFace
          (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
          ((innerStackFaceBase s y, s.axis), true) at hu'
      obtain ⟨y, hy, hOrbit⟩ := hu'
      let q := faceAt y hy
      have hqOrbit :
          Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) u)) =
          Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            ((q.1.1, q.1.2), true) := by
        dsimp [q, faceAt]
        exact (sosWitnessFaceLift_orbit (hφ := hφ) u).trans hOrbit
      have hproject := sosWitness_faceProjection_eq_of_orbit_eq
        (hφ := hφ) (sosWitnessFaceLift (hφ := hφ) u) q hqOrbit
      have hrow : surfacePlaquetteEdge φ.1 q ∈ J.tiles := by
        rw [htiles]
        change surfacePlaquetteEdge φ.1 q ∈
          Finset.image (fun z => plaquetteEdge (innerStackFaceBase s z) s.axis)
            (innerStackCommonFaces φ.1 s)
        dsimp [q, faceAt, surfacePlaquetteEdge]
        exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
      change sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) u ∈
        J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)
      exact Finset.mem_image.mpr ⟨surfacePlaquetteEdge φ.1 q, hrow, hproject.symm⟩
    · intro ht
      simp only [projectedPieceTiles] at ht
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
      have he' : e ∈ innerStackDiagonalProjection s (innerStackCommonFaces φ.1 s) := by
        rw [← htiles]
        exact he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he'
      let q := faceAt y hy
      let qref : Interface.OrientedReferenceFace := ((q.1.1, q.1.2), true)
      have hqref : qref ∈ Interface.orientedReferenceFaces φ.1 := by
        change φ.1 q.1.1 ≠ φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) ∧
          φ.1 q.1.1 = true
        dsimp [q, faceAt]
        exact ⟨by rw [q.property.1, q.property.2]; decide, q.property.1⟩
      let u : SosStackCoverTile n Θ₁ Θ₂ φ :=
        ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) qref,
          ⟨qref, hqref, rfl⟩⟩
      have huStack : u ∈ sosStackCoverProjectedStackTiles h s := by
        change ∃ z ∈ innerStackCommonFaces φ.1 s,
          u.1 = Interface.quotientOrientedFace
            (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            ((innerStackFaceBase s z, s.axis), true)
        refine ⟨y, hy, ?_⟩
        dsimp [u, qref, q, faceAt]
        rfl
      have hu : u ∈ sosStackCoverOccurrenceTiles (Sum.inr i.1) := by
        change u ∈ (sosStackCoverOccurrenceTiles (Sum.inr i.1) : Set _)
        rw [hocc]
        exact huStack
      have hqOrbit :
          Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) u)) =
          Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
            ((q.1.1, q.1.2), true) := by
        simpa [qref, q, faceAt] using sosWitnessFaceLift_orbit (hφ := hφ) u
      have hproject := sosWitness_faceProjection_eq_of_orbit_eq
        (hφ := hφ) (sosWitnessFaceLift (hφ := hφ) u) q hqOrbit
      apply Finset.mem_image.mpr
      refine ⟨u, hu, ?_⟩
      change sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) u =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q)
      exact hproject
  · intro e he
    change e ∈ J.tiles at he
    rw [htiles] at he
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp he
    refine ⟨faceAt y hy, ?_⟩
    dsimp [faceAt, surfacePlaquetteEdge]
    exact heq
  · exact sosStackCoverInnerStraightRow_project_injective h s J
      hcommonNonempty htiles
/-!
## `sosStackCoverInnerOccurrence_hasStackCoverPiece`
```lean
theorem sosStackCoverInnerOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 ≠ 0) :
    ∃ J : StraightRow,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ (.inr J) ∧
      (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)
```
* The carried history `h` and its graph component `C` appear in the binders.
* `i` is one nonempty actual inner normal-and-slot occurrence.
* `hkind` selects a wall occurrence, excluding the singleton kind.
* The conclusion constructs the interval row `J`, identifies its projected tiles exactly with
  the occurrence's image in `PeriodicTile`, proves every row edge belongs to the final
  reference matching, and proves that row projection is injective.
-/

/-- The periodic-lozenge image of the component footprint is the union of the projected actual
incidence slices. The face-orbit projection is injective, so this transfer neither loses nor
identifies any covered tile (Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentFaceTiles h C).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      Finset.univ.biUnion fun i : SosStackCoverActualPieceIndex h C =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [sosStackCover_componentFaceTiles_eq_actualOccurrences] at hs
    obtain ⟨i, _, hsi⟩ := Finset.mem_biUnion.mp hs
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨s, hsi, rfl⟩⟩
  · intro ht
    obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hti
    apply Finset.mem_image.mpr
    refine ⟨s, ?_, rfl⟩
    rw [sosStackCover_componentFaceTiles_eq_actualOccurrences]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hs⟩

private noncomputable def sosWitnessSurfaceFace {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.orientedReferenceFaces φ.1) :
    SurfacePlaquette φ.1 :=
  ⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩

private theorem sosWitness_tileMap_eq_of_orbit {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (q : Interface.OrientedReferenceFace)
    (hq : q ∈ Interface.orientedReferenceFaces φ.1)
    (horbit : Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1 (sosWitnessSurfaceFace (hφ := hφ) q hq)) := by
  have horbit' : Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
      (sosWitnessFaceOrientation
        (sosWitnessFaceLift (hφ := hφ) t)) =
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        ((q.1, true)) := by
    calc
      _ = t.1 := sosWitnessFaceLift_orbit (hφ := hφ) t
      _ = Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := horbit.symm
      _ = Interface.quotientOrientedFace
        (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ((q.1, true)) := by
          have hqeq : q = (q.1, true) :=
            Prod.ext rfl (Interface.orientedReferenceFace_positive_of_monotone
              φ.1 hφ q hq).1
          rw [hqeq]
  exact sosWitness_faceProjection_eq_of_orbit_eq (hφ := hφ)
    (sosWitnessFaceLift (hφ := hφ) t) (sosWitnessSurfaceFace (hφ := hφ) q hq) horbit'

private theorem sosWitness_alignTransverseFace {n Θ₁ Θ₂ : ℕ+}
    {F : PeriodicFootprintReference n Θ₁ Θ₂}
    (q r : SurfacePlaquette F.spin)
    (hclass : (QuotientAddGroup.mk (transverseProjection q.val.1) :
        TransverseTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (transverseProjection r.val.1)) :
    ∃ q' : SurfacePlaquette F.spin,
      transverseProjection q'.val.1 = transverseProjection r.val.1 ∧
      q'.val.2 = q.val.2 ∧
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q') =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q) := by
  have hperiod : transverseProjection q.val.1 - transverseProjection r.val.1 ∈
      transverseLattice n Θ₁ Θ₂ := QuotientAddGroup.eq_iff_sub_mem.mp hclass
  obtain ⟨p, hp⟩ := hperiod
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hcoord : transverseProjection q.val.1 =
      transverseProjection r.val.1 + transverseProjection γ := by
    have hh : transverseProjection q.val.1 - transverseProjection r.val.1 =
        transverseProjection γ := by simpa [γ, transversePeriods] using hp.symm
    calc
      transverseProjection q.val.1 =
          (transverseProjection q.val.1 - transverseProjection r.val.1) +
            transverseProjection r.val.1 := by abel
      _ = transverseProjection γ + transverseProjection r.val.1 := by rw [hh]
      _ = transverseProjection r.val.1 + transverseProjection γ := by abel
  let q' := F.translateFace (-γ) ((physicalLattice n Θ₁ Θ₂).neg_mem hγ) q
  have hbase : q'.val.1 = q.val.1 + -γ := rfl
  have htrans : transverseProjection q'.val.1 = transverseProjection r.val.1 := by
    rw [hbase, map_add, map_neg]
    rw [hcoord]
    abel
  have hproject : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q') =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q) := by
    apply (F.projectFace_eq_iff q' q).2
    exact ⟨-γ, (physicalLattice n Θ₁ Θ₂).neg_mem hγ, hbase, rfl⟩
  exact ⟨q', htrans, rfl, hproject⟩

private theorem sosWitness_axis0Class_to_transverseClass {n Θ₁ Θ₂ : ℕ+}
    {σ : Cube → Bool} (q r : SurfacePlaquette σ)
    (hclass : (QuotientAddGroup.mk (axisPlanePoint 0 q.val.1) :
        AxisSquareTorus n Θ₁ Θ₂ 0) =
      QuotientAddGroup.mk (axisPlanePoint 0 r.val.1)) :
    (QuotientAddGroup.mk (transverseProjection q.val.1) : TransverseTorus n Θ₁ Θ₂) =
      QuotientAddGroup.mk (transverseProjection r.val.1) := by
  have hperiod : axisPlanePoint 0 q.val.1 - axisPlanePoint 0 r.val.1 ∈
      (axisPeriodMap n Θ₁ Θ₂ 0).range := QuotientAddGroup.eq_iff_sub_mem.mp hclass
  obtain ⟨p, hp⟩ := hperiod
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change transverseProjection q.val.1 - transverseProjection r.val.1 ∈
    (transversePeriods n Θ₁ Θ₂).range
  refine ⟨p, ?_⟩
  simpa [axisPlanePoint, axisPeriodMap, axisProjection, transversePeriods,
    transverseProjection] using hp

private theorem sosWitness_innerDot_faces_equal_mod_period {n Θ₁ Θ₂ : ℕ+}
    {M : ℕ} {σ : Cube → Bool} (hσ : IsMonotoneSurface σ)
    (hσperiod : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (a b : Interface.OrientedReferenceFace)
    (ha : a ∈ Interface.orientedReferenceFaces σ)
    (hb : b ∈ Interface.orientedReferenceFaces σ)
    (haxisA : a.1.2 = 1) (haxisB : b.1.2 = 1)
    (hslot : (QuotientAddGroup.mk (axisPlanePoint 1 a.1.1) :
        AxisSquareTorus n Θ₁ Θ₂ 1) =
      QuotientAddGroup.mk (axisPlanePoint 1 b.1.1)) :
    ∃ p : Square, a.1.1 = b.1.1 + physicalPeriods n Θ₁ Θ₂ p := by
  have hmem : axisPlanePoint 1 a.1.1 - axisPlanePoint 1 b.1.1 ∈
      (axisPeriodMap n Θ₁ Θ₂ 1).range := QuotientAddGroup.eq_iff_sub_mem.mp hslot
  obtain ⟨p, hp⟩ := hmem
  have hperiodPlane : axisPlanePoint 1 (physicalPeriods n Θ₁ Θ₂ p) =
      axisPlanePoint 1 a.1.1 - axisPlanePoint 1 b.1.1 := by
    change axisPeriodMap n Θ₁ Θ₂ 1 p = _ at hp
    simpa [axisPeriodMap, axisProjection] using hp
  let c := a.1.1 - physicalPeriods n Θ₁ Θ₂ p
  have hplane : axisPlanePoint 1 c = axisPlanePoint 1 b.1.1 := by
    change axisProjection 1 (a.1.1 - physicalPeriods n Θ₁ Θ₂ p) =
      axisProjection 1 b.1.1
    rw [map_sub]
    change axisPlanePoint 1 a.1.1 -
      axisPlanePoint 1 (physicalPeriods n Θ₁ Θ₂ p) = axisPlanePoint 1 b.1.1
    rw [hperiodPlane]
    abel
  have hcoords : (c.1, c.2.2) = (b.1.1.1, b.1.1.2.2) := by
    simpa [axisPlanePoint] using hplane
  rcases Prod.mk.inj hcoords with ⟨hc1, hc3⟩
  have hγ : Function.Periodic σ (physicalPeriods n Θ₁ Θ₂ p) :=
    tiltedConfigs_periodic_physicalPeriod hσperiod p
  have hsideA : a.2 = true :=
    (Interface.orientedReferenceFace_positive_of_monotone σ hσ a ha).1
  have hsideB : b.2 = true :=
    (Interface.orientedReferenceFace_positive_of_monotone σ hσ b hb).1
  have ha' := ha
  have hb' := hb
  change (σ a.1.1 ≠ σ (a.1.1 + TiltedIsing.unitVec a.1.2) ∧
    σ a.1.1 = a.2) at ha'
  change (σ b.1.1 ≠ σ (b.1.1 + TiltedIsing.unitVec b.1.2) ∧
    σ b.1.1 = b.2) at hb'
  have hleftA : σ a.1.1 = true := by rw [ha'.2, hsideA]
  have hleftB : σ b.1.1 = true := by rw [hb'.2, hsideB]
  have hrightA : σ (a.1.1 + TiltedIsing.unitVec 1) = false := by
    have hedge := ha'.1
    rw [haxisA] at hedge
    rw [hleftA] at hedge
    cases h : σ (a.1.1 + TiltedIsing.unitVec 1) <;> simp [h] at hedge ⊢
  have hrightB : σ (b.1.1 + TiltedIsing.unitVec 1) = false := by
    have hedge := hb'.1
    rw [haxisB] at hedge
    rw [hleftB] at hedge
    cases h : σ (b.1.1 + TiltedIsing.unitVec 1) <;> simp [h] at hedge ⊢
  have hleftC : σ c = true := by
    have hp' := hγ c
    have hbase : c + physicalPeriods n Θ₁ Θ₂ p = a.1.1 := by
      dsimp [c]
      abel
    rw [hbase] at hp'
    exact hp'.symm.trans hleftA
  have hrightC : σ (c + TiltedIsing.unitVec 1) = false := by
    have hp' := hγ (c + TiltedIsing.unitVec 1)
    have hbase : c + TiltedIsing.unitVec 1 + physicalPeriods n Θ₁ Θ₂ p =
        a.1.1 + TiltedIsing.unitVec 1 := by
      dsimp [c]
      abel
    rw [hbase] at hp'
    exact hp'.symm.trans hrightA
  let ω : ℤ → Bool := fun y => σ (b.1.1.1, y, b.1.1.2.2)
  have hstep (y : ℤ) : ω (y + 1) ≤ ω y := by
    have hm := hσ.2.1 (b.1.1.1, y, b.1.1.2.2)
    simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord] using hm
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) hstep
  have hcbase : c = b.1.1 := by
    apply Prod.ext
    · exact hc1
    · apply Prod.ext
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : c.2.1 + 1 ≤ b.1.1.2.1 := by omega
          have hh := hanti hle
          have hcEq : c = (b.1.1.1, c.2.1, b.1.1.2.2) := by
            exact Prod.ext hc1 (Prod.ext rfl hc3)
          have hωfalse : ω (c.2.1 + 1) = false := by
            change σ (b.1.1.1, c.2.1 + 1, b.1.1.2.2) = false
            have hunit : c + TiltedIsing.unitVec 1 =
                (b.1.1.1, c.2.1 + 1, b.1.1.2.2) := by
              rw [hcEq]
              simp [TiltedIsing.unitVec]
            rw [← hunit]
            exact hrightC
          have hωtrue : ω b.1.1.2.1 = true := by simpa [ω] using hleftB
          rw [hωfalse, hωtrue] at hh
          exact (by decide : ¬ ((true : Bool) ≤ false)) hh
        · have hle : b.1.1.2.1 + 1 ≤ c.2.1 := by omega
          have hh := hanti hle
          have hrightB' : σ (b.1.1.1, b.1.1.2.1 + 1, b.1.1.2.2) = false := by
            simpa [TiltedIsing.unitVec, Prod.add_def] using hrightB
          have hωfalse : ω (b.1.1.2.1 + 1) = false := by
            simpa [ω] using hrightB'
          have hcEq : c = (b.1.1.1, c.2.1, b.1.1.2.2) := by
            exact Prod.ext hc1 (Prod.ext rfl hc3)
          have hωtrue : ω c.2.1 = true := by
            change σ (b.1.1.1, c.2.1, b.1.1.2.2) = true
            have hbase : (b.1.1.1, c.2.1, b.1.1.2.2) = c := hcEq.symm
            rw [hbase]
            exact hleftC
          rw [hωtrue, hωfalse] at hh
          exact (by decide : ¬ ((true : Bool) ≤ false)) hh
      · exact hc3
  refine ⟨p, ?_⟩
  calc
    a.1.1 = c + physicalPeriods n Θ₁ Θ₂ p := by
      dsimp [c]
      abel
    _ = b.1.1 + physicalPeriods n Θ₁ Θ₂ p := by rw [hcbase]

/-- Every nonempty outer dot or wall occurrence is exactly one singleton or one complete
straight row of the final reference matching (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverOuterOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualOuterPieceIndex h C) :
    ∃ P : StackCoverPiece,
      (sosStackCoverOccurrenceTiles (Sum.inl i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = .inr J →
        (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  classical
  let F := Interface.physicalFootprintReference φ hφ
  obtain ⟨t₀, ht₀⟩ := i.2
  obtain ⟨_, q₀, hq₀, hOrbit₀⟩ := Finset.mem_filter.mp ht₀
  have hOcc₀ := hq₀
  change q₀ ∈ Interface.historyOuterFootprint h i.1.1.1 ∧
      q₀.1.2 = sosOuterPieceNormal i.1.1.2.2 ∧
      (QuotientAddGroup.mk (axisPlanePoint 0 q₀.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
        i.1.1.2.1 at hOcc₀
  have hq₀ref : q₀ ∈ Interface.orientedReferenceFaces φ.1 := hOcc₀.1.1
  let q₀s := sosWitnessSurfaceFace (hφ := hφ) q₀ hq₀ref
  let v : HexCoord := transverseProjection q₀.1.1
  have hvq : transverseProjection q₀s.val.1 = v := rfl
  have hvslot : (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ 0) =
      i.1.1.2.1 := by
    simpa [v, axisPlanePoint, transverseProjection] using hOcc₀.2.2
  have hq₀proj : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t₀ =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q₀s) :=
    sosWitness_tileMap_eq_of_orbit (hφ := hφ) t₀ q₀ hq₀ref hOrbit₀
  have hnormal₀ : q₀.1.2 = i.1.1.2.2 := by
    simpa [sosOuterPieceNormal] using hOcc₀.2.1
  have hcolumn₀ := F.face_in_column q₀s v hvq
  by_cases hdot : i.1.1.2.2 = 0
  · have hqdot : q₀s = F.dot v := by
      rcases hcolumn₀ with hd | ⟨d, hn, _⟩
      · exact hd
      · have : q₀s.val.2 = (if d = 0 then 1 else 2) := hn
        have hqzero : q₀s.val.2 = 0 := by
          have hq₀snormal : q₀s.val.2 = i.1.1.2.2 := by
            simpa [q₀s, sosWitnessSurfaceFace] using hnormal₀
          exact hq₀snormal.trans hdot
        have hdne : (if d = 0 then 1 else 2 : Fin 3) ≠ 0 := by
          fin_cases d <;> simp
        exact False.elim (hdne (this.symm.trans hqzero))
    let P : StackCoverPiece := .inl (surfacePlaquetteEdge F.spin (F.dot v))
    refine ⟨P, ?_, ?_⟩
    · ext z
      constructor
      · intro hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨_, q, hq, horbit⟩ := Finset.mem_filter.mp ht
        change q ∈ Interface.historyOuterFootprint h i.1.1.1 ∧
          q.1.2 = sosOuterPieceNormal i.1.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
            i.1.1.2.1 at hq
        let qs := sosWitnessSurfaceFace (hφ := hφ) q hq.1.1
        have hclassAxis : (QuotientAddGroup.mk (axisPlanePoint 0 qs.val.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) =
            QuotientAddGroup.mk (axisPlanePoint 0 q₀s.val.1) :=
          hq.2.2.trans hOcc₀.2.2.symm
        have hclass := sosWitness_axis0Class_to_transverseClass qs q₀s hclassAxis
        obtain ⟨qs', htrans, hnormal, hproj⟩ :=
          sosWitness_alignTransverseFace (F := F) qs q₀s (by simpa [v] using hclass)
        have hcolumn := F.face_in_column qs' v htrans
        have hdot' : qs' = F.dot v := by
          rcases hcolumn with hd | ⟨d, hn, _⟩
          · exact hd
          · have : qs'.val.2 = (if d = 0 then 1 else 2) := hn
            have hdne' : (if d = 0 then 1 else 2 : Fin 3) ≠ 0 := by
              fin_cases d <;> simp
            have hqsnormal : qs.val.2 = i.1.1.2.2 := by
              simpa [sosOuterPieceNormal, qs, sosWitnessSurfaceFace] using hq.2.1
            have hqnormal : qs'.val.2 = 0 := by
              calc
                qs'.val.2 = qs.val.2 := hnormal
                _ = 0 := by simpa [hdot] using hqsnormal
            have hbad : (if d = 0 then 1 else 2 : Fin 3) = 0 :=
              this.symm.trans hqnormal
            exact False.elim (hdne' hbad)
        have hzproj := sosWitness_tileMap_eq_of_orbit
          (hφ := hφ) t q hq.1.1 horbit
        have hz' : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
            projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs') := by
          calc
            _ = projectPeriodicTile n Θ₁ Θ₂
                (surfacePlaquetteEdge φ.1 (sosWitnessSurfaceFace (hφ := hφ) q hq.1.1)) := hzproj
            _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs) := by
              rfl
            _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs') := hproj.symm
        simpa [P, projectedPieceTiles, hdot'] using hz'
      · intro hz
        simp [P, projectedPieceTiles] at hz
        subst z
        have hu : t₀ ∈ sosStackCoverOccurrenceTiles (Sum.inl i.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₀, hq₀, hOrbit₀⟩
        apply Finset.mem_image.mpr
        refine ⟨t₀, hu, ?_⟩
        rw [hq₀proj, hqdot]
        simpa [F, Interface.physicalFootprintReference]
    · intro J hJ
      simp [P] at hJ
  · have hrowExist : ∃ d : Fin 2,
        q₀s.val.2 = (if d = 0 then 1 else 2) ∧
          surfacePlaquetteEdge F.spin q₀s ∈ (F.wallRow v d).tiles := by
      rcases hcolumn₀ with hdot₀ | ⟨d, hd, hrow⟩
      · have hzero : q₀s.val.2 = 0 := by rw [hdot₀]; rfl
        have hq₀snormal : q₀s.val.2 = i.1.1.2.2 := by
          simpa [q₀s, sosWitnessSurfaceFace] using hnormal₀
        have hbad : i.1.1.2.2 = 0 := hq₀snormal.symm.trans hzero
        exact False.elim (hdot hbad)
      · refine ⟨d, hd, hrow⟩
    obtain ⟨d, hd, hrow₀⟩ := hrowExist
    have hdk : (if d = 0 then 1 else 2 : Fin 3) = i.1.1.2.2 := by
      have hq₀snormal : q₀s.val.2 = i.1.1.2.2 := by
        simpa [q₀s, sosWitnessSurfaceFace] using hnormal₀
      exact hd.symm.trans hq₀snormal
    let P : StackCoverPiece := .inr (F.wallRow v d)
    refine ⟨P, ?_, ?_⟩
    · ext z
      constructor
      · intro hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨_, q, hq, horbit⟩ := Finset.mem_filter.mp ht
        change q ∈ Interface.historyOuterFootprint h i.1.1.1 ∧
          q.1.2 = sosOuterPieceNormal i.1.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
            i.1.1.2.1 at hq
        let qs := sosWitnessSurfaceFace (hφ := hφ) q hq.1.1
        have hclassAxis : (QuotientAddGroup.mk (axisPlanePoint 0 qs.val.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) =
            QuotientAddGroup.mk (axisPlanePoint 0 q₀s.val.1) :=
          hq.2.2.trans hOcc₀.2.2.symm
        have hclass := sosWitness_axis0Class_to_transverseClass qs q₀s hclassAxis
        obtain ⟨qs', htrans, hnormal, hproj⟩ :=
          sosWitness_alignTransverseFace (F := F) qs q₀s (by simpa [v] using hclass)
        have hcolumn := F.face_in_column qs' v htrans
        have hrow : surfacePlaquetteEdge F.spin qs' ∈ (F.wallRow v d).tiles := by
          rcases hcolumn with hdot' | ⟨d', hd', hrow'⟩
          · have hzero : qs'.val.2 = 0 := by rw [hdot']; rfl
            have hkind' : qs'.val.2 = i.1.1.2.2 := by
              have hqsnormal : qs.val.2 = i.1.1.2.2 := by
                simpa [sosOuterPieceNormal, qs, sosWitnessSurfaceFace] using hq.2.1
              calc
                qs'.val.2 = qs.val.2 := hnormal
                _ = i.1.1.2.2 := hqsnormal
            have hbad : i.1.1.2.2 = 0 := hkind'.symm.trans hzero
            exact False.elim (hdot hbad)
          · have hdEq : d' = d := by
              have hkind' : qs'.val.2 = i.1.1.2.2 := by
                calc
                  qs'.val.2 = qs.val.2 := hnormal
                  _ = i.1.1.2.2 := by
                    simpa [sosOuterPieceNormal, qs, sosWitnessSurfaceFace] using hq.2.1
              have hcode : (if d' = 0 then 1 else 2 : Fin 3) =
                  (if d = 0 then 1 else 2) := by
                calc
                  _ = qs'.val.2 := hd'.symm
                  _ = i.1.1.2.2 := hkind'
                  _ = _ := hdk.symm
              by_cases hd'0 : d' = 0
              · by_cases hd0 : d = 0
                · exact hd'0.trans hd0.symm
                · rw [if_pos hd'0, if_neg hd0] at hcode
                  cases hcode
              · by_cases hd0 : d = 0
                · rw [if_neg hd'0, if_pos hd0] at hcode
                  cases hcode
                · have hd'one : d' = 1 := by
                    apply Fin.ext
                    have hp : 0 < d'.val := Nat.pos_of_ne_zero (fun hz => hd'0 (Fin.ext hz))
                    have hu : d'.val < 2 := d'.isLt
                    omega
                  have hdOne : d = 1 := by
                    apply Fin.ext
                    have hp : 0 < d.val := Nat.pos_of_ne_zero (fun hz => hd0 (Fin.ext hz))
                    have hu : d.val < 2 := d.isLt
                    omega
                  exact hd'one.trans hdOne.symm
            simpa [hdEq] using hrow'
        have hzproj := sosWitness_tileMap_eq_of_orbit
          (hφ := hφ) t q hq.1.1 horbit
        have hz' : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
            projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs') := by
          calc
            _ = projectPeriodicTile n Θ₁ Θ₂
                (surfacePlaquetteEdge φ.1 (sosWitnessSurfaceFace (hφ := hφ) q hq.1.1)) := hzproj
            _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs) := by
              rfl
            _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs') := hproj.symm
        have hz'' : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t ∈
            projectedPieceTiles n Θ₁ Θ₂ P := by
          simpa [P, projectedPieceTiles] using
            (Finset.mem_image.mpr ⟨surfacePlaquetteEdge F.spin qs', hrow, hz'.symm⟩)
        exact hz''
      · intro hz
        simp only [P, projectedPieceTiles] at hz
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
        let qs : SurfacePlaquette F.spin :=
          ⟨((F.height (sortingNeighbor v d) + k, v.1, v.2),
            (if d = 0 then 1 else 2)),
            F.wallFace v d k (Finset.mem_range.mp hk)⟩
        let q : Interface.OrientedReferenceFace := (qs.val, true)
        have hqref : q ∈ Interface.orientedReferenceFaces φ.1 := by
          have hq := qs.property
          have hqF : (qs.val, true) ∈ Interface.orientedReferenceFaces F.spin := by
            change IsReferencePlaquette F.spin qs.val ∧ F.spin qs.val.1 = true
            constructor
            · simp [IsReferencePlaquette, hq.1, hq.2]
            · exact hq.1
          simpa [q, F, Interface.physicalFootprintReference] using hqF
        have hqfoot : q ∈ Interface.historyOuterFootprint h i.1.1.1 := by
          change q ∈ Interface.axisReferenceFootprint 0 φ.1
            (nbhd2 (axisSupportLift 0 i.1.1.1.1.support))
          refine ⟨hqref, ?_, ?_⟩
          · have hvbase := hOcc₀.1.2.1
            change axisPlanePoint 0 q₀.1.1 ∈
              nbhd2 (axisSupportLift 0 i.1.1.1.1.support) at hvbase
            simpa [q, qs, axisPlanePoint, transverseProjection, v] using hvbase
          · have hvend := hOcc₀.1.2.2
            change axisPlanePoint 0 (q₀.1.1 + TiltedIsing.unitVec q₀.1.2) ∈
              nbhd2 (axisSupportLift 0 i.1.1.1.1.support) at hvend
            have hnormal' : q₀.1.2 = (if d = 0 then 1 else 2) :=
              hnormal₀.trans hdk.symm
            simpa [q, qs, axisPlanePoint, transverseProjection, v, hnormal'] using hvend
        have hqkind : q.1.2 = sosOuterPieceNormal i.1.1.2.2 := by
          simpa [q, qs, sosOuterPieceNormal] using hdk
        have hqslot : (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) = i.1.1.2.1 := by
          change (QuotientAddGroup.mk (axisPlanePoint 0 qs.val.1) :
            AxisSquareTorus n Θ₁ Θ₂ 0) = i.1.1.2.1
          simpa [qs, axisPlanePoint, transverseProjection, v] using hvslot
        have hqocc : q ∈ sosStackCoverOccurrenceFaces (Sum.inl i.1) := by
          change q ∈ Interface.historyOuterFootprint h i.1.1.1 ∧
            q.1.2 = sosOuterPieceNormal i.1.1.2.2 ∧
            (QuotientAddGroup.mk (axisPlanePoint 0 q.1.1) : AxisSquareTorus n Θ₁ Θ₂ 0) =
              i.1.1.2.1
          exact ⟨hqfoot, hqkind, hqslot⟩
        let t : SosStackCoverTile n Θ₁ Θ₂ φ :=
          ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
            ⟨q, hqref, rfl⟩⟩
        have ht : t ∈ sosStackCoverOccurrenceTiles (Sum.inl i.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqocc, rfl⟩
        have hmap := sosWitness_tileMap_eq_of_orbit
          (hφ := hφ) t q hqref (by rfl)
        have htile : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
            projectPeriodicTile n Θ₁ Θ₂ ((F.wallRow v d).tile k) := by
          rw [hmap]
          change projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin qs) =
            projectPeriodicTile n Θ₁ Θ₂ ((F.wallRow v d).tile k)
          rw [F.wallRow_tile]
          rfl
        apply Finset.mem_image.mpr
        exact ⟨t, ht, htile⟩
    · intro J hJ
      change Sum.inr (F.wallRow v d) = Sum.inr J at hJ
      have hJrow : J = F.wallRow v d := (Sum.inr.inj hJ).symm
      subst J
      refine ⟨?_, F.wallRow_injective v d⟩
      simpa [F, Interface.physicalFootprintReference] using F.wallRow_subset v d

/-- The kind-zero inner slice is one reference lozenge: monotonicity along the second
coordinate gives a unique crossing in each direction-one transverse period class
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverInnerDotOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 = 0) :
    ∃ e : HexVertex × HexVertex,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ (.inl e) ∧
      e ∈ surfacePlaquetteImage φ.1 := by
  classical
  let F := Interface.physicalFootprintReference φ hφ
  obtain ⟨Mφ, hMφ⟩ := φ.property
  obtain ⟨t₀, ht₀⟩ := i.2
  obtain ⟨_, q₀, hq₀, hOrbit₀⟩ := Finset.mem_filter.mp ht₀
  have hOcc₀ : q₀ ∈ Interface.historyInnerFootprint h i.1.1.1 ∩
      Interface.orientedReferenceFaces φ.1 ∧
      q₀.1.2 = sosInnerPieceNormal i.1.1.2.2 ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) :
        AxisSquareTorus n Θ₁ Θ₂ 1) = i.1.1.2.1 := by
    change q₀ ∈ Interface.historyInnerFootprint h i.1.1.1 ∩
        Interface.orientedReferenceFaces φ.1 ∧
      q₀.1.2 = sosInnerPieceNormal i.1.1.2.2 ∧
      (QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) :
        AxisSquareTorus n Θ₁ Θ₂ 1) = i.1.1.2.1 at hq₀
    exact hq₀
  have hq₀ref := hOcc₀.1.2
  have hq₀axis : q₀.1.2 = 1 := by
    simpa [hkind, sosInnerPieceNormal] using hOcc₀.2.1
  let q₀s := sosWitnessSurfaceFace (hφ := hφ) q₀ hq₀ref
  let e := surfacePlaquetteEdge φ.1 q₀s
  have hmap₀ : sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t₀ =
      projectPeriodicTile n Θ₁ Θ₂ e :=
    sosWitness_tileMap_eq_of_orbit (hφ := hφ) t₀ q₀ hq₀ref hOrbit₀
  refine ⟨e, ?_, ?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hz
      obtain ⟨_, q, hq, hOrbit⟩ := Finset.mem_filter.mp ht
      have hOcc : q ∈ Interface.historyInnerFootprint h i.1.1.1 ∩
          Interface.orientedReferenceFaces φ.1 ∧
          q.1.2 = sosInnerPieceNormal i.1.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) = i.1.1.2.1 := by
        change q ∈ Interface.historyInnerFootprint h i.1.1.1 ∩
            Interface.orientedReferenceFaces φ.1 ∧
          q.1.2 = sosInnerPieceNormal i.1.1.2.2 ∧
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) = i.1.1.2.1 at hq
        exact hq
      have hqaxis : q.1.2 = 1 := by
        simpa [hkind, sosInnerPieceNormal] using hOcc.2.1
      have hslot :
          (QuotientAddGroup.mk (axisPlanePoint 1 q.1.1) :
            AxisSquareTorus n Θ₁ Θ₂ 1) =
          QuotientAddGroup.mk (axisPlanePoint 1 q₀.1.1) :=
        hOcc.2.2.trans hOcc₀.2.2.symm
      obtain ⟨p, hbase⟩ := sosWitness_innerDot_faces_equal_mod_period
        hφ hMφ q q₀ hOcc.1.2 hq₀ref hqaxis hq₀axis hslot
      let qs := sosWitnessSurfaceFace (hφ := hφ) q hOcc.1.2
      have hproject :
          projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qs) =
            projectPeriodicTile n Θ₁ Θ₂ e := by
        apply (F.projectFace_eq_iff qs q₀s).2
        refine ⟨physicalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩, hbase, ?_⟩
        change q.1.2 = q₀.1.2
        exact hqaxis.trans hq₀axis.symm
      have hmap := sosWitness_tileMap_eq_of_orbit (hφ := hφ) t q hOcc.1.2 hOrbit
      have hztile : z = projectPeriodicTile n Θ₁ Θ₂ e := by
        calc
          z = sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t := htz.symm
          _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qs) := hmap
          _ = projectPeriodicTile n Θ₁ Θ₂ e := hproject
      simp [projectedPieceTiles, hztile]
    · intro hz
      simp only [projectedPieceTiles, Finset.mem_singleton] at hz
      subst z
      have ht₀ : t₀ ∈ sosStackCoverOccurrenceTiles (Sum.inr i.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q₀, hq₀, hOrbit₀⟩
      exact Finset.mem_image.mpr ⟨t₀, ht₀, hmap₀⟩
  · exact ⟨q₀s, rfl⟩

/-- Every nonempty inner occurrence is a singleton or a complete straight row of quotient
reference lozenges (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCoverInnerOccurrence_hasStackCoverPiece_general {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C) :
    ∃ P : StackCoverPiece,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = .inr J →
        (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  classical
  by_cases hdot : i.1.1.2.2 = 0
  · obtain ⟨e, heq, heφ⟩ := sosStackCoverInnerDotOccurrence_hasStackCoverPiece h C i hdot
    refine ⟨.inl e, ?_, ?_⟩
    · exact heq
    · intro J hJ
      cases hJ
  · obtain ⟨J, heq, hJφ⟩ := sosStackCoverInnerOccurrence_hasStackCoverPiece h C i hdot
    refine ⟨.inr J, heq, ?_⟩
    intro K hK
    have hJK : J = K := Sum.inr.inj hK
    subst K
    exact hJφ

/-- Choose the singleton or row assigned to each nonempty actual incidence of one carried
component (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
@[expose] noncomputable def sosStackCoverActualPieceRow {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) : StackCoverPiece :=
  match i with
  | Sum.inl o =>
      Transfer.canonicalProjectedPiece n Θ₁ Θ₂ _ _
        (sosStackCoverOuterOccurrence_hasStackCoverPiece h C o)
  | Sum.inr g =>
      Transfer.canonicalProjectedPiece n Θ₁ Θ₂ _ _
        (sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g)

/-- Equal projected incidences with the same admissible representing rows select the same piece. -/
theorem sosStackCoverActualPieceRow_eq_of_projected_data {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {hψ : IsMonotoneSurface ψ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (D : (Interface.historyOverlapGraph k).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (j : SosStackCoverActualPieceIndex k D)
    (he : (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
        (sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ)))
    (hv : ∀ J, (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
          projectedPieceTiles n Θ₁ Θ₂ (.inr J) →
      (((J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) ↔
      ((J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage ψ.1 ∧
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)))) :
    sosStackCoverActualPieceRow h C i = sosStackCoverActualPieceRow k D j := by
  have aux (S T : Finset (PeriodicTile n Θ₁ Θ₂)) (v w : StraightRow → Prop)
      (hs : ∃ P : StackCoverPiece, S = projectedPieceTiles n Θ₁ Θ₂ P ∧
        ∀ J, P = .inr J → v J)
      (ht : ∃ P : StackCoverPiece, T = projectedPieceTiles n Θ₁ Θ₂ P ∧
        ∀ J, P = .inr J → w J)
      (hst : S = T) (hw : ∀ J, S = projectedPieceTiles n Θ₁ Θ₂ (.inr J) → (v J ↔ w J)) :
      Transfer.canonicalProjectedPiece n Θ₁ Θ₂ S v hs =
        Transfer.canonicalProjectedPiece n Θ₁ Θ₂ T w ht := by
    subst T
    exact Transfer.canonicalProjectedPiece_congr _ _ _ _ _ _ _ _ hw
  cases i <;> cases j <;>
    unfold sosStackCoverActualPieceRow <;>
    exact aux _ _ _ _ _ _ he hv

/-- Each chosen piece represents exactly the quotient tile image of its actual incidence slice
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverActualPieceRow_occurrence_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) :
    (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow h C i) := by
  cases i with
  | inl o => exact (Transfer.canonicalProjectedPiece_spec _ _ _ _ _
      (sosStackCoverOuterOccurrence_hasStackCoverPiece h C o)).1
  | inr g => exact (Transfer.canonicalProjectedPiece_spec _ _ _ _ _
      (sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g)).1

/-- The image of a carried component footprint is covered exactly by its finite family of
chosen singleton and row pieces (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosStackCover_componentTiles_eq_chosenPieces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentFaceTiles h C).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      Finset.univ.biUnion
        (fun i : SosStackCoverActualPieceIndex h C =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow h C i)) := by
  rw [sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages]
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [sosStackCoverActualPieceRow_occurrence_eq h C i] at hi
    exact hi
  · intro ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [← sosStackCoverActualPieceRow_occurrence_eq h C i] at hi
    exact hi

/-- Every row chosen for a carried component is contained in the final reference matching
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverActualPieceRow_subset {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (J : StraightRow)
    (hrow : sosStackCoverActualPieceRow h C i = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 := by
  cases i with
  | inl o =>
      exact ((Transfer.canonicalProjectedPiece_spec _ _ _ _ _
        (sosStackCoverOuterOccurrence_hasStackCoverPiece h C o)).2 J hrow).1
  | inr g =>
      exact ((Transfer.canonicalProjectedPiece_spec _ _ _ _ _
        (sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g)).2 J hrow).1

/-- Every chosen straight row projects injectively to the quotient torus
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosStackCoverActualPieceRow_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (J : StraightRow)
    (hrow : sosStackCoverActualPieceRow h C i = .inr J) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) := by
  cases i with
  | inl o =>
      exact ((Transfer.canonicalProjectedPiece_spec _ _ _ _ _
        (sosStackCoverOuterOccurrence_hasStackCoverPiece h C o)).2 J hrow).2
  | inr g =>
      exact ((Transfer.canonicalProjectedPiece_spec _ _ _ _ _
        (sosStackCoverInnerOccurrence_hasStackCoverPiece_general h C g)).2 J hrow).2

/-!
## Inner singleton, complete occurrence cover, and projected rows

`sosStackCoverInnerDotOccurrence_hasStackCoverPiece`:

```lean
theorem sosStackCoverInnerDotOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C)
    (hkind : i.1.1.2.2 = 0) :
    ∃ e : HexVertex × HexVertex,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ (.inl e) ∧
      e ∈ surfacePlaquetteImage φ.1
```

The kind-zero inner occurrence is exactly one reference lozenge, identified with its quotient
image. `h`, `C`, `i`, and `hkind` are the history, component, actual occurrence, and singleton
kind clause.

`sosStackCoverInnerOccurrence_hasStackCoverPiece_general`:

```lean
theorem sosStackCoverInnerOccurrence_hasStackCoverPiece_general {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualInnerPieceIndex h C) :
    ∃ P : StackCoverPiece,
      (sosStackCoverOccurrenceTiles (Sum.inr i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = .inr J →
        (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)
```

This packages the singleton and straight-row cases; its two conclusions are the exact occurrence
image and the reference containment plus injective row projection.

`sosStackCoverActualPieceRow_occurrence_eq` states that the chosen piece for each actual outer or
inner occurrence has exactly that occurrence's quotient tile image. The finite union statement
`sosStackCover_componentTiles_eq_chosenPieces` then gives the exact component cover by all chosen
pieces.

`sosStackCoverActualPieceRow_subset` proves every chosen row lies in the final reference matching;
`sosStackCoverActualPieceRow_injective` proves its projection to the quotient tiles is injective.
-/

/-!
## Chosen rows and the exact cover

```lean
theorem sosStackCoverActualPieceRow_occurrence_eq {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) :
    (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow h C i)
```

* `h`, `C`, and `i` quantify the carried history, its component, and each actual occurrence.
* The conclusion identifies that occurrence's projected image with its selected singleton or row.

```lean
theorem sosStackCover_componentTiles_eq_chosenPieces {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentFaceTiles h C).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      Finset.univ.biUnion
        (fun i : SosStackCoverActualPieceIndex h C =>
          projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverActualPieceRow h C i))
```

* The left side is the component footprint on quotient tiles; the right side is the union of all
  selected pieces. Equality is the exact finite cover.

```lean
theorem sosStackCoverActualPieceRow_subset {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (J : StraightRow)
    (hrow : sosStackCoverActualPieceRow h C i = .inr J) :
    (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1
```

The `hrow` clause selects a row, and the conclusion places all of its tiles in the reference.

```lean
theorem sosStackCoverActualPieceRow_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C) (J : StraightRow)
    (hrow : sosStackCoverActualPieceRow h C i = .inr J) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)
```

The same row-case clause is the hypothesis; injectivity preserves its multiplicity under the
quotient projection.
-/

/-!
## Exact finite cover on face orbits

```lean
theorem sosStackCover_componentFaceTiles_eq_actualOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentFaceTiles h C =
      Finset.univ.biUnion fun i : SosStackCoverActualPieceIndex h C =>
        sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)
```

* The two-step history and its graph component occur in the binders.
* The component face pattern is the finite quotient image of `Interface.historyFootprint`.
* The right side indexes every actual nonempty outer and inner incidence once.
* Exact coverage follows from the footprint decomposition and the actual-piece
  assignment lemmas; the reverse inclusion uses the incidence's actual footprint containment.

This is the exact finite cover before the occurrence slices are converted to
`StackCoverPiece` rows.

```lean
theorem sosStackCover_componentPeriodicTiles_eq_actualOccurrenceImages {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (sosStackCoverComponentFaceTiles h C).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      Finset.univ.biUnion fun i : SosStackCoverActualPieceIndex h C =>
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))
```

* `h` and its component `C` appear in the binders.
* The left side is the component's face-orbit footprint mapped to honeycomb tiles.
* The right side is the finite union over every nonempty actual outer or inner occurrence.
* Equality is transported from the face-orbit cover using the map definition.

The theorem `sosStackCoverTileToPeriodicTile` has an injectivity theorem above; the
occurrence equality itself follows by functoriality of finite images.
-/

/-!
## The face-orbit to lozenge bridge

```lean
theorem sosStackCoverTileToPeriodicTile_injective {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Function.Injective (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))
```

* The final monotone reference and its periods are the implicit `φ` and `hφ`.
* Each oriented physical face orbit in `SosStackCoverTile` maps to its projected quotient
  lozenge through `sosStackCoverTileToPeriodicTile`.
* Injectivity says two such face orbits that project to the same quotient lozenge are the same
  physical face orbit; the range theorem gives exactly the projected reference tiling.

```lean
theorem sosStackCoverTileToPeriodicTile_range {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1} :
    Set.range (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1
```

* The range is the full projected reference tiling, by positive orientation of monotone
  reference faces and the `surfacePlaquetteImage` carrier.

-/

/-!
## `sosStackCoverOuterOccurrence_hasStackCoverPiece`

```lean
theorem sosStackCoverOuterOccurrence_hasStackCoverPiece {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (i : SosStackCoverActualOuterPieceIndex h C) :
    ∃ P : StackCoverPiece,
      (sosStackCoverOccurrenceTiles (Sum.inl i.1)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
        projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = .inr J →
        (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)
```

* The final reference `φ`, its monotonicity, carried two-step history `h`, and component `C`
  appear in the binders.
* `i` selects one nonempty outer dot or wall occurrence.
* The conclusion identifies its quotient tile image with a singleton or a projected complete
  straight row; rows lie in the reference matching and project injectively.
* The proof uses the column classification of the periodic reference and transports the local
  slot to one transverse column.

-/

end TiltedIsing.Impl.Sos

end

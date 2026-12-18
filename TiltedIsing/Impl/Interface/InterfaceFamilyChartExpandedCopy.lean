-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExpandedFaces
import TiltedIsing.Impl.Interface.InterfaceChangedCubeCover
import TiltedIsing.Impl.Interface.ExpandedFootprintClosureCount

/-! # Expanded footprints of actual copied atoms

The expanded footprint closes the old faces and the three changed-cube
projections in the final reference tiling (§3.3.6 [`sec:interface-perturbed-projected-history`]). Copying
changes the cube sets by period saturation, which disappears under
projection to the quotient. The closure also respects triangle orbits.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem chart_diagProj_period (n a b : ℕ+) (p : Square) :
    diagProj (physicalPeriods n a b p) = diagonalPeriods n a b p := by
  have hzero : diagProj (0 : Cube) = 0 := by decide
  simpa only [zero_add, hzero] using diagProj_add_physicalPeriods n a b 0 p

private theorem chartReferenceClosure_orbits_of_triangle_image
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (A B : Set HexVertex)
    (h : quotientHex (diagonalLattice n a b) '' A = quotientHex (diagonalLattice n a b) '' B) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceReferenceTilingClosure φ.1 A =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceReferenceTilingClosure φ.1 B := by
  suffices aux : ∀ S T : Set HexVertex,
      quotientHex (diagonalLattice n a b) '' S ⊆ quotientHex (diagonalLattice n a b) '' T →
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceReferenceTilingClosure φ.1 S ⊆
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceReferenceTilingClosure φ.1 T by
    exact Set.Subset.antisymm (aux A B h.le) (aux B A h.ge)
  intro S T hST
  rintro _ ⟨q, ⟨hq, v, hv, hvS⟩, rfl⟩
  obtain ⟨w, hw, he⟩ := hST ⟨v, hvS, rfl⟩
  obtain ⟨hper, hc⟩ := (quotientHex_eq_iff _ _ _).mp he
  obtain ⟨p, hp⟩ := hper
  let δ := physicalPeriods n a b p
  have hδ : δ ∈ physicalLattice n a b := ⟨p, rfl⟩
  let q' : OrientedReferenceFace := ((q.1.1 + δ, q.1.2), q.2)
  have hq' := mem_orientedReferenceFaces_translate hφ hq hδ
  have hw' : w = translateHex (diagProj δ) v := by
    apply Prod.ext
    · dsimp [translateHex, δ]
      rw [chart_diagProj_period, hp]
      abel
    · exact hc
  have htri : w ∈ projectedPlaquetteTriangles q'.1 := by
    change w ∈ (projectedPlaquetteTriangles (interfaceTranslateBond δ q.1) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨v, hv, hw'⟩
  refine ⟨q', ⟨hq', w, htri, hw⟩, ?_⟩
  apply orbit_eq_of_faceTile_eq hφ hq' hq
  exact faceTile_translate hφ hq hδ

private theorem chart_projectCubeTriangle_add_period
    (n a b : ℕ+) (c : Cube) (p : Square) {v : HexVertex}
    (hv : v ∈ cubeProjectionTriangles (c + physicalPeriods n a b p)) :
    ∃ w ∈ cubeProjectionTriangles c,
      quotientHex (diagonalLattice n a b) v = quotientHex (diagonalLattice n a b) w := by
  classical
  rw [cubeProjectionTriangles, Finset.mem_biUnion] at hv
  obtain ⟨j, _, hv⟩ := hv
  let δ := physicalPeriods n a b p
  have hbond : cubeBoundaryBond (c + δ) j = interfaceTranslateBond δ (cubeBoundaryBond c j) := by
    cases hj : j.2 <;> simp only [cubeBoundaryBond, interfaceTranslateBond, hj, Bool.false_eq_true,
      ite_false, ite_true]
    congr 1
    abel
  rw [hbond] at hv
  change v ∈ (projectedPlaquetteTriangles _ : Set HexVertex) at hv
  rw [projectedPlaquetteTriangles_translateBond] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw⟩
  · apply quotientHex_translate_period
    rw [show diagProj δ = diagonalPeriods n a b p from chart_diagProj_period n a b p]
    exact ⟨p, rfl⟩

private theorem chart_copy_changedTriangles
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (S : Set Cube)
    (hinj : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) S)
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b) (sosSmallLocality_surfaceSpin φ) S) :
    let π := (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
    let f := sosSmallLocality_surfaceSpin φ
    quotientHex (diagonalLattice n a b) '' projectCubeSet {c | (LocalCopy.copy π f S σ).1 (π c) ≠ φ.1 c} =
      quotientHex (diagonalLattice n a b) '' projectCubeSet {c | σ.1 c ≠ φ.1 c} := by
  let π := (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n a b)
  let f := sosSmallLocality_surfaceSpin φ
  have hcopy := LocalCopy.copy_disagreement_support π f S hinj σ
  ext t
  change (∃ v, (∃ c, (LocalCopy.copy π f S σ).1 (π c) ≠ f (π c) ∧
      v ∈ cubeProjectionTriangles c) ∧ quotientHex (diagonalLattice n a b) v = t) ↔
    (∃ v, (∃ c, σ.1 c ≠ f (π c) ∧ v ∈ cubeProjectionTriangles c) ∧
      quotientHex (diagonalLattice n a b) v = t)
  constructor
  · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
    have hp : π c ∈ {y | (LocalCopy.copy π f S σ).1 y ≠ f y} := hc
    rw [hcopy] at hp
    obtain ⟨d, hd, hdc⟩ := hp
    have hperiod : c - d ∈ physicalLattice n a b := QuotientAddGroup.eq_iff_sub_mem.mp hdc.symm
    obtain ⟨p, hp⟩ := hperiod
    have he : c = d + physicalPeriods n a b p := by rw [hp]; abel
    rw [he] at hv
    obtain ⟨w, hw, heq⟩ := chart_projectCubeTriangle_add_period n a b d p hv
    exact ⟨w, ⟨d, hd, hw⟩, heq.symm⟩
  · rintro ⟨v, ⟨d, hd, hv⟩, rfl⟩
    refine ⟨v, ⟨d, ?_, hv⟩, rfl⟩
    change π d ∈ {y | (LocalCopy.copy π f S σ).1 y ≠ f y}
    rw [hcopy]
    exact ⟨d, hd, rfl⟩

private theorem chartAtom_expanded_eq_of_all
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) :
    interfaceExpandedFootprint z.history z.component =
      interfaceExpandedFootprintFromData φ.1 (interfaceProposedGroupFootprint z)
        z.history.lower.intermediate z.history.lower.finalSurface z.history.interface := by
  rw [interfaceExpandedFootprint_eq_fromData]
  have hall : (fun D : (interfaceBaseOverlapGraph z.history.lower z.history.verticalDefects).ConnectedComponent =>
      D = z.component) = fun _ => True := by
    funext D
    apply propext
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨d, hd⟩ := D.exists_rep
    exact hd.symm.trans (z.everyMemberBelongs d)
  rw [hall, interfaceRestrictedIntermediate_all z.history,
    interfaceRestrictedOutput_all z.history, interfaceRestrictedInterface_all z.history]
  rfl

private theorem chart_footprintTriangleImage_eq
    (n a b : ℕ+) (A : Set OrientedReferenceFace) :
    quotientHex (diagonalLattice n a b) '' projectedFootprintTriangleSupport A =
      interfaceQuotientPatternTriangles (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' A) := by
  ext v
  rw [mem_interfaceQuotientPatternTriangles_iff]
  constructor
  · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, quotientHex_mem_interfaceQuotientPlaquetteTriangles q.1 t (by
      simpa [projectedPlaquetteTriangles] using ht)⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
    have hqv : v ∈ quotientPlaquetteTriangles q.1 := by
      rw [← interfaceQuotientPlaquetteTriangles_mk q.1]
      exact hv
    have hv' : v = quotientHex (diagonalLattice n a b) (plaquetteEdge q.1.1 q.1.2).1 ∨
        v = quotientHex (diagonalLattice n a b) (plaquetteEdge q.1.1 q.1.2).2 := by
      simpa [quotientPlaquetteTriangles] using hqv
    rcases hv' with rfl | rfl
    · exact ⟨_, ⟨q, hq, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨q, hq, Or.inr rfl⟩, rfl⟩

/-- Once the old footprint is lifted on a chart, the actual expanded
footprint of the copied atom is the projection of the planar construction. -/
theorem interfaceAtom_expanded_orbits_of_copy_and_footprint
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (hz : z.history = interfaceCopyHistory ch H hlow hvert)
    (P : Set OrientedReferenceFace)
    (hP : quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceProposedGroupFootprint z =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' P) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' interfaceExpandedFootprint z.history z.component =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
        interfaceExpandedFootprintFromData φ.1 P H.lower.intermediate.1 H.lower.finalState.1 H.interface.1 := by
  rw [chartAtom_expanded_eq_of_all z]
  apply chartReferenceClosure_orbits_of_triangle_image hφ
  simp only [Set.image_union]
  have hbase : quotientHex (diagonalLattice n a b) ''
      projectedFootprintTriangleSupport (interfaceProposedGroupFootprint z) =
      quotientHex (diagonalLattice n a b) '' projectedFootprintTriangleSupport P := by
    rw [chart_footprintTriangleImage_eq, chart_footprintTriangleImage_eq, hP]
  rw [hbase]
  -- Rewrite only the spin fields, keeping the dependent component and its footprint fixed.
  have h₀ : quotientHex (diagonalLattice n a b) '' projectCubeSet {c | z.history.lower.intermediate c ≠ φ.1 c} =
      quotientHex (diagonalLattice n a b) '' projectCubeSet {c | H.lower.intermediate.1 c ≠ φ.1 c} := by
    rw [hz]
    exact chart_copy_changedTriangles φ (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
      (planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩).intermediate
  have h₁ : quotientHex (diagonalLattice n a b) '' projectCubeSet {c | z.history.lower.finalSurface c ≠ φ.1 c} =
      quotientHex (diagonalLattice n a b) '' projectCubeSet {c | H.lower.finalState.1 c ≠ φ.1 c} := by
    rw [hz]
    exact chart_copy_changedTriangles φ (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
      (interfaceLocalFinal ch H hlow)
  have h₂ : quotientHex (diagonalLattice n a b) '' projectCubeSet {c | z.history.interface c ≠ φ.1 c} =
      quotientHex (diagonalLattice n a b) '' projectCubeSet {c | H.interface.1 c ≠ φ.1 c} := by
    rw [hz]
    exact chart_copy_changedTriangles φ (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
      (interfaceLocalInterface ch H hlow hvert)
  rw [h₀, h₁, h₂]

end
end TiltedIsing.Impl.Interface

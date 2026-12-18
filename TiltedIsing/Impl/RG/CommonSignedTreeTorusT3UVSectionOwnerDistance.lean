-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeUnaryLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # Distances of the root-centred owners

The root-centred owner of a torus site is its shortest lift relative to the pinned root
(`physicalT3UVMatchedSiteLift`). Its distance from the root is therefore at most the distance
from the root of any other lift (`uvSectionOwnerDist_le_of_lift`), and moves by at most the length
of a displacement `g` from one site to a site congruent to it modulo `g`
(`uvSectionOwnerDist_le_add`). This gives the three elementary comparisons that the geometry of a
native history is built from: inside a primitive pattern (the registered internal connecting
length), across a free-source edge, and across a selected tree line (the shortest representative
of the displacement of its endpoints). 
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The distance from the root of the root-centred owner of a torus site. -/
@[expose] noncomputable def uvSectionOwnerDist (T : RGTorusShape) (root : HexCoord) (x : X[T]) : ℝ :=
  momentumNorm (rgIntegerDisplacement (uvSectionOwners T root x - root))

theorem uvSectionOwnerDist_nonneg (T : RGTorusShape) (root : HexCoord) (x : X[T]) :
    0 ≤ uvSectionOwnerDist T root x :=
  momentumNorm_nonneg _

/-- The owner displacement from the root is the shortest lift of the class of the displacement
of the site from the root. -/
theorem uvSectionOwners_sub_root (T : RGTorusShape) (root : HexCoord) (x : X[T]) :
    uvSectionOwners T root x - root =
      finiteVolumeJetShortestLift (rgPeriodLattice T.basis) (x - (root : X[T])) := by
  have hδ : (torusFirstStepModeQuotientEquiv T).symm
      ((torusFirstStepModeQuotientEquiv T x) -
        ((torusFirstStepModeCoordinates root : HexCoord) :
          HexCoord ⧸ torusFirstStepModePeriodLattice T)) = x - (root : X[T]) := by
    apply (torusFirstStepModeQuotientEquiv T).injective
    rw [AddEquiv.apply_symm_apply, map_sub, torusFirstStepModeQuotientEquiv_mk]
  unfold uvSectionOwners physicalT3UVMatchedSiteLift physicalT3CanonicalWindowLeg
  dsimp only
  rw [hδ, ← map_add, AddEquiv.symm_apply_apply]
  abel

/-- The root-centred owner of a site is at least as close to the root as any other lift. -/
theorem uvSectionOwnerDist_le_of_lift (T : RGTorusShape) (root y : HexCoord) (x : X[T])
    (hy : (y : X[T]) = x) :
    uvSectionOwnerDist T root x ≤ momentumNorm (rgIntegerDisplacement (y - root)) := by
  unfold uvSectionOwnerDist
  rw [uvSectionOwners_sub_root]
  exact (infraredTorus_minimal_lift (rgPeriodLattice T.basis)
    (x - (root : X[T]))).choose_spec.2 (y - root) (by rw [← hy]; simp)

/-- Moving by a displacement `g` moves the owner distance from the root by at most the length of
`g`. -/
theorem uvSectionOwnerDist_le_add (T : RGTorusShape) (root : HexCoord) (x₁ x₂ : X[T]) (g : HexCoord)
    (hg : x₂ = x₁ + (g : X[T])) :
    uvSectionOwnerDist T root x₂ ≤
      uvSectionOwnerDist T root x₁ + momentumNorm (rgIntegerDisplacement g) := by
  have hy : ((uvSectionOwners T root x₁ + g : HexCoord) : X[T]) = x₂ := by
    rw [hg, QuotientAddGroup.mk_add]
    exact congrArg (· + (g : X[T])) (physicalT3_uvMatchedSiteLift_project T root x₁)
  refine (uvSectionOwnerDist_le_of_lift T root _ x₂ hy).trans ?_
  have heq : rgIntegerDisplacement (uvSectionOwners T root x₁ + g - root) =
      rgIntegerDisplacement (uvSectionOwners T root x₁ - root) + rgIntegerDisplacement g := by
    simp only [rgIntegerDisplacement_sub', rgIntegerDisplacement_add']
    abel
  rw [heq]
  exact uvMomentumNorm_add_le _ _

theorem uvSection_dist_jetShellSite_eq (x y : HexCoord) :
    dist (jetShellSite x) (jetShellSite y) = momentumNorm (rgIntegerDisplacement (x - y)) := by
  simp [dist_eq_norm, jetShellSite, Complex.norm_def, Complex.normSq_apply,
    momentumNorm, rgIntegerDisplacement, Int.cast_sub, pow_two]

/-- Every quotient vertex in the support of a small torus pattern is the projection of a vertex of
its registered planar lift. -/
theorem uvSection_exists_planarVertex {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (P : RGTorusPattern T)
    (hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ))
    {z : QuotientHexVertex (rgPeriodLattice T.basis)} (hz : z ∈ rgTorusPatternSupport P) :
    ∃ v ∈ rgPlanarPatternSupportFinset (D.planarLift T hT P hs),
      quotientHex (rgPeriodLattice T.basis) v = z := by
  obtain ⟨e, he, hze⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨f, hf, rfl⟩ := (D.planarLift_projects T hT P hs e).mp he
  have hadj := (D.planarLift T hT P hs).1.2.1 f hf
  rw [torusFirstTrees_projectedEdge_support T f hadj] at hze
  have hfmem : f ∈ rgPlanarPatternEdges (D.planarLift T hT P hs) :=
    (D.planarLift T hT P hs).2.1.mem_toFinset.mpr hf
  rcases Finset.mem_insert.mp hze with rfl | hze
  · exact ⟨f.1, Finset.mem_biUnion.mpr ⟨f, hfmem, by simp⟩, rfl⟩
  · exact ⟨f.2, Finset.mem_biUnion.mpr ⟨f, hfmem, by simp⟩, (Finset.mem_singleton.mp hze).symm⟩

/-- Inside a small pattern, the owner distance moves by at most the internal connecting length of
its registered planar lift. -/
theorem uvSectionOwnerDist_le_of_mem_patternSupport {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    (P : RGTorusPattern T) (hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ))
    {z z' : QuotientHexVertex (rgPeriodLattice T.basis)} (hz : z ∈ rgTorusPatternSupport P)
    (hz' : z' ∈ rgTorusPatternSupport P) :
    uvSectionOwnerDist T root z'.1 ≤ uvSectionOwnerDist T root z.1 +
      vacuumInputConnectingLength (.inl (D.planarLift T hT P hs)) := by
  obtain ⟨v, hv, rfl⟩ := uvSection_exists_planarVertex D hT P hs hz
  obtain ⟨v', hv', rfl⟩ := uvSection_exists_planarVertex D hT P hs hz'
  have h1 := uvSectionOwnerDist_le_add T root (quotientHex (rgPeriodLattice T.basis) v).1
    (quotientHex (rgPeriodLattice T.basis) v').1 (v'.1 - v.1) (by
      simp only [quotientHex, QuotientAddGroup.mk_sub]
      abel)
  have h2 := vacuumInputConnectingLength_dist_le (.inl (D.planarLift T hT P hs))
    ⟨v', hv'⟩ ⟨v, hv⟩
  rw [uvSection_dist_jetShellSite_eq] at h2
  exact h1.trans (by linarith)

theorem uvSection_lozengeNeighbor_blackVertex_zero (i : Fin 3) :
    (lozengeNeighbor (blackVertex 0) i).1 = honeycombOffset i := by
  fin_cases i <;> simp [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex,
    honeycombOffset, Prod.ext_iff]

/-- Across a free-source edge, the owner distance moves by at most the displacement of the edge. -/
theorem uvSectionOwnerDist_le_of_mem_edgeSupport {T : RGTorusShape} (root : HexCoord)
    (e : RGTorusEdgeOrbit T) {z z' : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ rgTorusEdgeOrbitSupport e) (hz' : z' ∈ rgTorusEdgeOrbitSupport e) :
    uvSectionOwnerDist T root z'.1 ≤ uvSectionOwnerDist T root z.1 +
      momentumNorm (rgIntegerDisplacement (lozengeNeighbor (blackVertex 0) e.2).1) := by
  rw [uvSection_lozengeNeighbor_blackVertex_zero]
  have hn := momentumNorm_nonneg (rgIntegerDisplacement (honeycombOffset e.2))
  simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] at hz hz'
  have hw : (rgTorusEdgeWhiteEndpoint e).1 = e.1.val.1 + (honeycombOffset e.2 : X[T]) := by
    simp [rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.property]
  rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl
  · linarith
  · exact (uvSectionOwnerDist_le_add T root _ _ (honeycombOffset e.2) hw).trans (by linarith)
  · refine (uvSectionOwnerDist_le_add T root (rgTorusEdgeWhiteEndpoint e).1 _
      (-honeycombOffset e.2) ?_).trans ?_
    · rw [hw]; simp
    · have : rgIntegerDisplacement (-honeycombOffset e.2) =
          -rgIntegerDisplacement (honeycombOffset e.2) := by
        simp [rgIntegerDisplacement]
      rw [this, uvMomentumNorm_neg]
  · linarith

/-- Inside any primitive of a registered size, the owner distance moves by at most the registered
internal length of the primitive. -/
theorem uvSectionOwnerDist_le_of_mem_inputSupport {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    (hp : (uvNativeUnaryPrimitiveLength D hT p).isSome)
    {z z' : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport p) (hz' : z' ∈ torusFirstTreesInputSupport p) :
    uvSectionOwnerDist T root z'.1 ≤ uvSectionOwnerDist T root z.1 +
      (uvNativeUnaryPrimitiveLength D hT p).getD 0 := by
  rcases p with P | e
  · have hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := by
      by_contra hn
      simp [uvNativeUnaryPrimitiveLength, hn] at hp
    simp only [uvNativeUnaryPrimitiveLength, hs, ↓reduceDIte, Option.getD_some]
    exact uvSectionOwnerDist_le_of_mem_patternSupport D hT root P hs hz hz'
  · simp only [uvNativeUnaryPrimitiveLength, Option.getD_some]
    exact uvSectionOwnerDist_le_of_mem_edgeSupport root e.val hz hz'

/-- Across a selected tree line the owner distances of the two endpoint sites differ by at most
the length of the shortest representative (in mode coordinates) of the displacement of the
representatives of the two sites. -/
theorem uvSectionOwnerDist_le_shortestLine (T : RGTorusShape) (root : HexCoord) (xb xw : X[T]) :
    let d := torusFirstStepModeCoordinates xb.out - torusFirstStepModeCoordinates xw.out
    let sd := d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val
    uvSectionOwnerDist T root xb ≤ uvSectionOwnerDist T root xw + momentumNorm ((sd.1, sd.2)) ∧
    uvSectionOwnerDist T root xw ≤ uvSectionOwnerDist T root xb + momentumNorm ((sd.1, sd.2)) := by
  intro d sd
  obtain ⟨y, hy, hyR⟩ := (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).2
  set g : HexCoord := torusFirstStepModeCoordinates.symm sd with hg
  have hsd : sd = torusFirstStepModeCoordinates (xb.out - xw.out + y) := by
    simp only [sd, d, map_add, map_sub]
    congr 1
    exact hyR.symm
  have hg' : g = xb.out - xw.out + y := by
    rw [hg, hsd, AddEquiv.symm_apply_apply]
  have hmk : (g : X[T]) = xb - xw := by
    rw [hg', QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq',
      QuotientAddGroup.out_eq', (QuotientAddGroup.eq_zero_iff y).mpr hy, add_zero]
  have hnorm : momentumNorm (rgIntegerDisplacement g) = momentumNorm ((sd.1, sd.2)) := by
    simp [hg, momentumNorm, rgIntegerDisplacement, torusFirstStepModeCoordinates]
  refine ⟨?_, ?_⟩
  · rw [← hnorm]
    exact uvSectionOwnerDist_le_add T root xw xb g (by rw [hmk]; abel)
  · rw [← hnorm]
    have h := uvSectionOwnerDist_le_add T root xb xw (-g) (by
      rw [show ((-g : HexCoord) : X[T]) = -(g : X[T]) from by simp, hmk]; abel)
    have hneg : momentumNorm (rgIntegerDisplacement (-g)) =
        momentumNorm (rgIntegerDisplacement g) := by
      have : rgIntegerDisplacement (-g) = -rgIntegerDisplacement g := by
        simp [rgIntegerDisplacement]
      rw [this, uvMomentumNorm_neg]
    rwa [hneg] at h

end TiltedIsing.Impl.RG.Packet3

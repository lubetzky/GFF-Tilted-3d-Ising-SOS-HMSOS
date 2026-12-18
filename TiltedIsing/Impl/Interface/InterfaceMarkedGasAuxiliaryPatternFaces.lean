-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedGas

/-! # Reference-face support of the actual auxiliary marked gas -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The cylindrical face above a given lifted black triangle. -/
def auxiliaryMatchingFace (M : InterfaceMatchingSector) (p : HexCoord) :
    InterfaceCylinderPlaquette M :=
  (M.planeMatching.val (blackVertex p), QuotientAddGroup.mk (matchingFaceCube M.planeMatching p))

/-- The lift of a black triangle gives a face of the reference matching. -/
theorem auxiliaryMatchingFace_mem (M : InterfaceMatchingSector) (p : HexCoord) :
    auxiliaryMatchingFace M p ∈ auxiliaryInterfacePlaquettes M (auxiliaryReference M) := by
  let m := M.planeMatching
  have h := matchingFaceCube_surface m p
  refine ⟨(matchingFaceCube m p, m.val (blackVertex p)), ?_, rfl⟩
  change matchingSurface m (matchingFaceCube m p) ≠
    matchingSurface m (matchingFaceCube m p + TiltedIsing.unitVec (m.val (blackVertex p)))
  rw [h.1, h.2]
  decide

/-- The reference-face index is independent of the lifted representative of its black triangle. -/
theorem auxiliaryMatchingFace_periodic (M : InterfaceMatchingSector) (p : HexCoord)
    (d : diagonalLattice M.n M.Θ₁ M.Θ₂) :
    auxiliaryMatchingFace M (p + d.val) = auxiliaryMatchingFace M p := by
  let m := M.planeMatching
  refine Prod.ext ?_ ?_
  · simpa [auxiliaryMatchingFace, m, translateHex, blackVertex] using
      m.choice_translate d d.2 (blackVertex p)
  · change (QuotientAddGroup.mk (matchingFaceCube m (p + d.val)) : Cube ⧸ M.periodLattice) =
      QuotientAddGroup.mk (matchingFaceCube m p)
    rw [matchingFaceCube_translate m d p]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hmem : matchingPeriodHom m d ∈ M.periodLattice := by
      rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range]
      exact ⟨d, rfl⟩
    simpa using hmem

/-- Equality of two on-reference face orbits recovers the same projected black triangle. -/
theorem auxiliaryMatchingFace_black_eq (M : InterfaceMatchingSector) (p q : HexCoord)
    (h : auxiliaryMatchingFace M p = auxiliaryMatchingFace M q) :
    (QuotientAddGroup.mk p : HexCoord ⧸ diagonalLattice M.n M.Θ₁ M.Θ₂) = QuotientAddGroup.mk q := by
  let m := M.planeMatching
  have hd : m.val (blackVertex p) = m.val (blackVertex q) := congrArg Prod.fst h
  have hc : matchingFaceCube m p - matchingFaceCube m q ∈ M.periodLattice :=
    QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd h)
  rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at hc
  obtain ⟨d, hc⟩ := hc
  have hface : matchingFaceCube m (q + d.val) = matchingFaceCube m p := by
    rw [matchingFaceCube_translate m d q, hc]
    abel
  have hdir : m.val (blackVertex (q + d.val)) = m.val (blackVertex p) :=
    (congrArg Prod.fst (auxiliaryMatchingFace_periodic M q d)).trans hd.symm
  have h₁ := congrArg Prod.fst (matchingFaceCube_edge m (q + d.val))
  have h₂ := congrArg Prod.fst (matchingFaceCube_edge m p)
  rw [hface, hdir] at h₁
  have hp : q + d.val = p := congrArg Prod.fst (h₁.symm.trans h₂)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  rw [← hp]
  simp

/-- Every cylindrical reference face is the face of a lifted black triangle. -/
theorem auxiliaryMatchingFace_surjective (M : InterfaceMatchingSector)
    (q : InterfaceCylinderPlaquette M) (hq : q ∈ auxiliaryInterfacePlaquettes M (auxiliaryReference M)) :
    ∃ p, auxiliaryMatchingFace M p = q := by
  obtain ⟨⟨a, j⟩, ha, rfl⟩ := hq
  have ho : (((a, j), auxiliaryReference M a) : OrientedReferenceFace) ∈
      orientedReferenceFaces (auxiliaryReference M) := ⟨ha, rfl⟩
  have h' := (orientedReferenceFace_positive_of_monotone (auxiliaryReference M)
    (auxiliaryReference_isMonotone M) _ ho).2
  obtain ⟨p, hj, hp⟩ := matchingSurface_face M.planeMatching a j h'
  exact ⟨p, by simp [auxiliaryMatchingFace, interfaceCylinderPlaquetteProjection, hj, hp]⟩

/-- The reference faces of an auxiliary cylinder are indexed by black triangles of
the original diagonal torus, also in sectors with an inactive step. -/
def auxiliaryReferenceFaceOrbitEquiv (M : InterfaceMatchingSector) :
    (HexCoord ⧸ diagonalLattice M.n M.Θ₁ M.Θ₂) ≃
      {q : InterfaceCylinderPlaquette M // q ∈ auxiliaryInterfacePlaquettes M (auxiliaryReference M)} :=
  Equiv.ofBijective (fun p => ⟨auxiliaryMatchingFace M p.out, auxiliaryMatchingFace_mem M p.out⟩) (by
    constructor
    · intro p q hp
      simpa only [QuotientAddGroup.out_eq'] using
        auxiliaryMatchingFace_black_eq M p.out q.out (congrArg Subtype.val hp)
    · rintro ⟨q, hq⟩
      obtain ⟨p, rfl⟩ := auxiliaryMatchingFace_surjective M q hq
      let x : HexCoord ⧸ diagonalLattice M.n M.Θ₁ M.Θ₂ := QuotientAddGroup.mk p
      have hd : p - x.out ∈ diagonalLattice M.n M.Θ₁ M.Θ₂ :=
        QuotientAddGroup.eq_iff_sub_mem.mp (QuotientAddGroup.out_eq' x).symm
      refine ⟨x, Subtype.ext ?_⟩
      simpa using (auxiliaryMatchingFace_periodic M x.out ⟨p - x.out, hd⟩).symm)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "ref" => auxiliaryReference S₀
local notation "Fref" => interfacePerturbedContactFaces U s ref

/-- The expanded window of any actual history lies in the matching's reference tiling. -/
theorem auxiliaryHistoryExpandedFaces_contact_subset (X : AuxiliaryInterfaceHistory S₀) :
    auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces X) ⊆ Fref := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨B, _, hqB⟩ := Finset.mem_biUnion.mp hq
  rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hqB
  obtain ⟨r, hr, rfl⟩ := hqB
  apply (auxiliaryContactFace_equiv_mem U s ref (auxiliaryReference_plaquettes_finite S₀) _).mpr
  rw [Equiv.apply_symm_apply]
  exact ⟨r.1, hr.1.1, rfl⟩

/-- All marks of the normalized gas carry reference faces on the same matching cylinder. -/
theorem auxiliaryNormalizedMarkFootprint_subset (x : AuxiliaryNormalizedMarkLabel U s) :
    auxiliaryNormalizedMarkFootprint U s x ⊆ Fref := by
  cases x with
  | inl a =>
    intro p hp
    change p ∈ auxiliaryReferenceMarkFootprint U s a at hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2
  | inr a =>
    intro p hp
    change p ∈ (interfaceContactClosurePattern U (some s) Fref a).image Subtype.val at hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.2

/-- Every actual normalized configuration has partial matching support within the reference faces. -/
theorem auxiliaryNormalizedGas_pattern_subset (t : ℝ)
    (c : (auxiliaryNormalizedGasData U s t).Config) :
    (auxiliaryNormalizedGasData U s t).pattern c ⊆ Fref := by
  intro p hp
  obtain ⟨o, _, hpO⟩ := Finset.mem_biUnion.mp hp
  rcases o with B | m
  · exact auxiliaryHistoryExpandedFaces_contact_subset U s B.val hpO
  · exact auxiliaryNormalizedMarkFootprint_subset U s m.1 hpO

end
end TiltedIsing.Impl.Interface

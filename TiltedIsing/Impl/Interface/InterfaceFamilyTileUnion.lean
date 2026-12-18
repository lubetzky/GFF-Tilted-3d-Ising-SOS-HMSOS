-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyCover

/-! # Expanded family tile unions

The tile carrier of an expanded family is the union of the tile carriers of
its individual atoms (§4 [`sec:model-grassmann`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Passing from expanded reference faces to periodic tiles commutes with
forming a finite family union. -/
theorem familyTiles_eq_biUnion_singleton
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) :
    familyTiles B = B.biUnion (fun a => familyTiles {a}) := by
  classical
  ext t
  simp only [familyTiles, familyTileFaces, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, familyPattern,
    mixedFamilyPattern, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨s, ⟨a, ha, hs⟩, rfl⟩
    exact ⟨a, ha, s, hs, rfl⟩
  · rintro ⟨a, ha, s, hs, rfl⟩
    exact ⟨s, ⟨a, ha, hs⟩, rfl⟩

/-- A row in the family cover comes from an atom: the extra pieces are
singletons and contribute no rows. -/
theorem familyPieces_row_mem_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (J : StraightRow) :
    Sum.inr J ∈ familyPieces B ↔ ∃ a ∈ B, Sum.inr J ∈ atomPieces a := by
  classical
  simp [familyPieces, extraPieces]

/-- Every retained family row is an atom row. This isolates the rows whose
tubes must be transported when comparing two embedded charts. -/
theorem familyPieces_retainedRow_mem_atom
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (L : ℝ)
    (i : ↥(retainedRows (fun p : ↥(familyPieces B) => p.1) L)) :
    ∃ a ∈ B, Sum.inr (retainedRow (fun p : ↥(familyPieces B) => p.1) L i) ∈
      atomPieces a := by
  apply (familyPieces_row_mem_iff B _).mp
  rw [← retainedRow_piece (fun p : ↥(familyPieces B) => p.1) L i]
  exact i.1.2

/-- The retained rows of the whole family are exactly the sufficiently
long rows occurring in at least one atom cover. -/
theorem familyPieces_retainedRow_iff
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) (L : ℝ)
    (J : StraightRow) :
    (∃ i : ↥(retainedRows (fun p : ↥(familyPieces B) => p.1) L),
      retainedRow (fun p : ↥(familyPieces B) => p.1) L i = J) ↔
      (∃ a ∈ B, Sum.inr J ∈ atomPieces a) ∧ L ≤ (J.length : ℝ) := by
  classical
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨familyPieces_retainedRow_mem_atom B L i, retainedRow_length _ _ i⟩
  · rintro ⟨hJ, hL⟩
    let p : ↥(familyPieces B) := ⟨Sum.inr J, (familyPieces_row_mem_iff B J).mpr hJ⟩
    have hp : p ∈ retainedRows (fun q : ↥(familyPieces B) => q.1) L := by
      simp [retainedRows, p, hL]
    let i : ↥(retainedRows (fun q : ↥(familyPieces B) => q.1) L) := ⟨p, hp⟩
    refine ⟨i, ?_⟩
    have he := retainedRow_piece (fun q : ↥(familyPieces B) => q.1) L i
    exact Sum.inr.inj he.symm

end
end TiltedIsing.Impl.Interface

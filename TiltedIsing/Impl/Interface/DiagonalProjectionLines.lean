-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.QuotientCrossingCarrier

/-! # Actual cube paths over diagonal triangles

The generic diagonal line of the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`] visits three cubes per
diagonal unit. Integer indexing retains the intermediate cubes, which
are needed for the projection of changed cubes, not just the diagonal
endpoints. All faces and triangles use the honeycomb projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- The position within a diagonal unit, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. -/
def diagonalLinePosition (j : ℤ) : Fin 3 :=
  ⟨(j % 3).toNat, by omega⟩

/-- Every cube met by the generic line above `q`, in traversal order. -/
def diagonalLineCube (q : HexVertex) (j : ℤ) : Cube :=
  diagonalFiberCube q.1 (j / 3) + diagonalFiberOffset q (diagonalLinePosition j)

/-- The next actual face crossed by the generic line. -/
def diagonalLineBond (q : HexVertex) (j : ℤ) : Bond :=
  diagonalFiberBond q (j / 3) (diagonalLinePosition j)

/-- The source cube of a crossed face is the cube at that index. -/
theorem diagonalLineBond_source (q : HexVertex) (j : ℤ) :
    (diagonalLineBond q j).1 = diagonalLineCube q j := rfl

/-- Consecutive indexed cubes share exactly the next crossed face. -/
theorem diagonalLineBond_target (q : HexVertex) (j : ℤ) :
    (diagonalLineBond q j).1 + TiltedIsing.unitVec (diagonalLineBond q j).2 =
      diagonalLineCube q (j + 1) := by
  have hj : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases q with ⟨p, color⟩
  cases color <;> rcases hj with hj | hj | hj
  all_goals
    have hnext : (j + 1) % 3 = (j % 3 + 1) % 3 := by omega
    simp [diagonalLineBond, diagonalLineCube, diagonalLinePosition,
      diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset,
      diagonalFiberAxis, TiltedIsing.unitVec, hj, hnext, Prod.mk_add_mk]
    omega

/-- The block coordinates recover the integer line index. -/
theorem diagonalLineBond_block (q : HexVertex) (k : ℤ) (r : Fin 3) :
    diagonalLineBond q (3 * k + r) = diagonalFiberBond q k r := by
  have hdiv : (3 * k + (r : ℤ)) / 3 = k := by omega
  have hmod : (3 * k + (r : ℤ)) % 3 = r := by omega
  have hpos : diagonalLinePosition (3 * k + r) = r := by
    apply Fin.ext
    simp [diagonalLinePosition, hmod]
  simp [diagonalLineBond, hdiv, hpos]

/-- A triangle in a face projection specifies an occurrence of that
face on its actual generic diagonal line (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem projectedPlaquette_mem_iff_lineBond (q : HexVertex) (b : Bond) :
    q ∈ projectedPlaquetteTriangles b ↔ ∃ j, diagonalLineBond q j = b := by
  classical
  constructor
  · intro h
    have he : q = (plaquetteEdge b.1 b.2).1 ∨ q = (plaquetteEdge b.1 b.2).2 := by
      simpa [projectedPlaquetteTriangles] using h
    rcases he with rfl | rfl
    · obtain ⟨⟨k, r⟩, hr, _⟩ := diagonalFiberBond_unique_black_incidence b
      exact ⟨3 * k + r, (diagonalLineBond_block _ _ _).trans hr⟩
    · obtain ⟨⟨k, r⟩, hr, _⟩ := diagonalFiberBond_unique_white_incidence b
      exact ⟨3 * k + r, (diagonalLineBond_block _ _ _).trans hr⟩
  · rintro ⟨j, rfl⟩
    have h := diagonalFiberBond_projects_to_triangle q (j / 3) (diagonalLinePosition j)
    simpa [projectedPlaquetteTriangles, diagonalLineBond] using h

/-- A cube projects onto a triangle precisely when the generic diagonal
line over that triangle meets that cube. This includes the intermediate
cubes in every block, and imposes no height cutoff. -/
theorem cubeProjection_mem_iff_lineCube (q : HexVertex) (c : Cube) :
    q ∈ cubeProjectionTriangles c ↔ ∃ j, diagonalLineCube q j = c := by
  classical
  constructor
  · intro h
    obtain ⟨⟨i, side⟩, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, hj⟩ := (projectedPlaquette_mem_iff_lineBond q _).mp hi
    cases side
    · refine ⟨j + 1, ?_⟩
      rw [← diagonalLineBond_target, hj]
      simp [cubeBoundaryBond]
    · exact ⟨j, (diagonalLineBond_source q j).symm.trans (congrArg Prod.fst hj)⟩
  · rintro ⟨j, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨((diagonalLineBond q j).2, true), Finset.mem_univ _, ?_⟩
    apply (projectedPlaquette_mem_iff_lineBond q _).mpr
    exact ⟨j, by simp only [cubeBoundaryBond, ite_true]; exact Prod.ext rfl rfl⟩

/-- Projection of a cube set is exactly existence of a cube on the
corresponding actual line (Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem projectCubeSet_mem_iff_line (q : HexVertex) (C : Set Cube) :
    q ∈ projectCubeSet C ↔ ∃ j, diagonalLineCube q j ∈ C := by
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨j, rfl⟩ := (cubeProjection_mem_iff_lineCube q c).mp hq
    exact ⟨j, hc⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, hj, (cubeProjection_mem_iff_lineCube q _).mpr ⟨j, rfl⟩⟩

/-- A monotone reference is antitone along the full indexed cube path. -/
theorem diagonalLine_reference_antitone (reference : Cube → Bool)
    (hreference : Monotone3 reference) (q : HexVertex) :
    Antitone (fun j : ℤ => reference (diagonalLineCube q j) = true) := by
  apply antitone_int_of_succ_le
  intro j h
  rw [← diagonalLineBond_target] at h
  have hs := hreference _ (diagonalLineBond q j).2 h
  simpa [diagonalLineBond_source] using hs

end TiltedIsing.Impl.Interface

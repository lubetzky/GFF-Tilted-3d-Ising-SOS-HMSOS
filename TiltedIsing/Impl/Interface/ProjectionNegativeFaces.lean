-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.DiagonalProjectionLines
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport

/-! # Negative faces pay for projected changes

This is the geometric local implication in the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. The
removed-reference-face condition is imposed on actual oriented lattice
faces; the conclusion produces an actual negative face on the same
triangle, with no counting or incidence premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge

/-- Actual negative faces, oriented from vacant lower cube to occupied
upper cube (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
def interfaceNegativeFaces (σ : Cube → Bool) : Set Bond :=
  {b | σ b.1 = false ∧ σ (b.1 + TiltedIsing.unitVec b.2) = true}

private theorem antitone_bool_threshold (f : ℤ → Bool)
    (hf : Antitone (fun j => f j = true)) (k : ℤ)
    (h₀ : f k = true) (h₁ : f (k + 1) = false) (j : ℤ) :
    f j = true ↔ j ≤ k := by
  constructor
  · intro hj
    by_contra h
    have he : f (k + 1) = true := hf (by omega) hj
    rw [h₁] at he
    cases he
  · intro hj
    exact hf hj h₀

/-- A shared positive reference face and a changed spin on the same
actual line force an actual negative face on that line. The reference
is monotone in all three coordinates; its global shape and transition
height are unrestricted. -/
theorem diagonalLine_negativeFace_of_sharedFace
    (σ reference : Cube → Bool) (href : Monotone3 reference)
    (q : HexVertex) (b : Bond) (hqb : q ∈ projectedPlaquetteTriangles b)
    (hb : IsSurfacePlaquette reference b.1 b.2)
    (hσ₀ : σ b.1 = true) (hσ₁ : σ (b.1 + TiltedIsing.unitVec b.2) = false)
    (hchange : q ∈ projectCubeSet {c | σ c ≠ reference c}) :
    ∃ e ∈ interfaceNegativeFaces σ, q ∈ projectedPlaquetteTriangles e := by
  classical
  obtain ⟨k, hk⟩ := (projectedPlaquette_mem_iff_lineBond q b).mp hqb
  obtain ⟨j, hj⟩ := (projectCubeSet_mem_iff_line q _).mp hchange
  by_contra h
  have hanti : Antitone (fun j : ℤ => σ (diagonalLineCube q j) = true) := by
    apply antitone_int_of_succ_le
    intro l hl
    cases hs : σ (diagonalLineCube q l) with
    | true => rfl
    | false =>
      apply False.elim
      apply h
      refine ⟨diagonalLineBond q l, ⟨?_, ?_⟩, ?_⟩
      · simpa [diagonalLineBond_source] using hs
      · simpa [diagonalLineBond_target] using hl
      · exact (projectedPlaquette_mem_iff_lineBond _ _).mpr ⟨l, rfl⟩
  have hsource : diagonalLineCube q k = b.1 :=
    (diagonalLineBond_source q k).symm.trans (congrArg Prod.fst hk)
  have htarget : diagonalLineCube q (k + 1) = b.1 + TiltedIsing.unitVec b.2 := by
    rw [← diagonalLineBond_target, hk]
  have hr := antitone_bool_threshold (fun l => reference (diagonalLineCube q l))
    (diagonalLine_reference_antitone reference href q) k
    (hsource.symm ▸ hb.1) (htarget.symm ▸ hb.2) j
  have hs := antitone_bool_threshold (fun l => σ (diagonalLineCube q l)) hanti k
    (hsource.symm ▸ hσ₀) (htarget.symm ▸ hσ₁) j
  have he : σ (diagonalLineCube q j) = reference (diagonalLineCube q j) := by
    cases hσ : σ (diagonalLineCube q j) <;>
      cases hr' : reference (diagonalLineCube q j) <;> simp_all <;> omega
  exact hj he

/-- The local projected-excess assertion, the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`], on the
whole plane carrier. Every projected changed triangle outside the old
footprint belongs to an actual negative-face projection. The source
periodic case is obtained by taking physical orbit images. -/
theorem interfaceProjectedChanges_subset_negativeFaces
    (σ reference : Cube → Bool) (href : Monotone3 reference)
    (hends : ∀ i : Fin 3, HasFiberEnds i reference)
    (P : Set OrientedReferenceFace)
    (hremoved : orientedReferenceFaces reference \ orientedReferenceFaces σ ⊆ P) :
    projectCubeSet {c | σ c ≠ reference c} \ projectedFootprintTriangleSupport P ⊆
      {q | ∃ e ∈ interfaceNegativeFaces σ, q ∈ projectedPlaquetteTriangles e} := by
  classical
  intro q hq
  obtain ⟨e, ⟨⟨b, rfl⟩, heq⟩, _⟩ :=
    (monotoneSurface_isPerfectMatching reference href hends).2.2 q
  have hbq : q ∈ projectedPlaquetteTriangles b.1 := by
    simpa [projectedPlaquetteTriangles, surfacePlaquetteEdge] using heq
  have hbr : (b.1, true) ∈ orientedReferenceFaces reference := by
    refine ⟨?_, b.2.1⟩
    change reference b.1.1 ≠ reference (b.1.1 + TiltedIsing.unitVec b.1.2)
    rw [b.2.1, b.2.2]
    decide
  have hbp : (b.1, true) ∉ P := by
    intro hp
    apply hq.2
    exact ⟨(b.1, true), hp, heq⟩
  have hbs : (b.1, true) ∈ orientedReferenceFaces σ := by
    by_contra hs
    exact hbp (hremoved ⟨hbr, hs⟩)
  have hσ₁ : σ (b.1.1 + TiltedIsing.unitVec b.1.2) = false := by
    have hne := hbs.1
    change σ b.1.1 ≠ σ (b.1.1 + TiltedIsing.unitVec b.1.2) at hne
    rw [hbs.2] at hne
    cases hs : σ (b.1.1 + TiltedIsing.unitVec b.1.2) <;> simp_all
  exact diagonalLine_negativeFace_of_sharedFace σ reference href q b.1 hbq b.2
    hbs.2 hσ₁ hq.1

end TiltedIsing.Impl.Interface

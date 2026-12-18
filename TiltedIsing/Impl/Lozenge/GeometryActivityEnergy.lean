-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityLocality

/-!
# Locality of the one-step excess and transverse constraints

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: only the columns over a support and its immediate
neighbors enter the excess and the HMSOS nearest-neighbor constraints.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem nbhd1_of_eq_or_star (D : Finset Square) {x y : Square}
    (hx : x ∈ D) (hxy : y = x ∨ SqStarAdj y x) :
    y ∈ nbhd1 (D : Set Square) := by
  change sInf ((fun v => (sqStarDist y v : WithTop ℕ)) '' (D : Set Square)) ≤ 1
  apply (sInf_le (Set.mem_image_of_mem _ hx)).trans
  have hd : sqStarDist y x ≤ 1 := by
    rw [sqStarDist_eq_supDist]
    rcases hxy with rfl | hxy
    · simp
    · rw [hxy.2]
  exact_mod_cast hd

theorem squareNeighbor_mem_nbhd1 (D : Finset Square) {x y : Square}
    (hx : x ∈ D) (hy : y ∈ squareNeighbors x) : y ∈ nbhd1 (D : Set Square) := by
  apply nbhd1_of_eq_or_star D hx
  right
  simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp [SqStarAdj, Prod.ext_iff]

/-- Both endpoint columns of every edge incident to D lie in D†. -/
theorem incidentEdges_endpoints_nbhd1 (D : Finset Square) {e : Square × Square}
    (he : e ∈ incidentEdges (D : Set Square) (by simp)) :
    e.1 ∈ nbhd1 (D : Set Square) ∧ e.2 ∈ nbhd1 (D : Set Square) := by
  have he' := (Finset.mem_filter.mp he).1
  obtain ⟨x, hx, he'⟩ := Finset.mem_biUnion.mp he'
  have hxD : x ∈ D := by simpa using hx
  rcases Finset.mem_union.mp he' with he' | he'
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he'
    exact ⟨support_mem_nbhd1 D hxD, squareNeighbor_mem_nbhd1 D hxD hy⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he'
    exact ⟨squareNeighbor_mem_nbhd1 D hxD hy, support_mem_nbhd1 D hxD⟩

/-- The excess is a function only of columns in D† (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem preimageExcessOn_eq_of_columns (σ τ : Cube → Bool) (D : Finset Square)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), column σ x = column τ x) :
    preimageExcessOn σ D = preimageExcessOn τ D := by
  have hdots (x : Square) (hx : x ∈ D) : dots σ x = dots τ x := by
    simp only [dots, dotLevels, heq x (support_mem_nbhd1 D hx)]
  have harr (x y : Square) (hx : x ∈ nbhd1 (D : Set Square))
      (hy : y ∈ nbhd1 (D : Set Square)) : arrows σ x y = arrows τ x y := by
    simp only [arrows, arrowLevels, heq x hx, heq y hy]
  unfold preimageExcessOn
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    rw [hdots x hx]
  · congr 1
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hx, hy⟩ := incidentEdges_endpoints_nbhd1 D he
    simp only [arrMin, harr e.1 e.2 hx hy, harr e.2 e.1 hy hx]

/-- Local exterior replacement preserves the excess exactly. -/
theorem replaceDefectExterior_excess_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x) :
    preimageExcessOn (replaceDefectExterior g D σ) D = E := by
  rw [← preimageExcessOn_eq_of_columns σ (replaceDefectExterior g D σ) D]
  · exact hσ.2.2
  · intro x hx
    funext z
    exact replaceDefectExterior_agrees_of_local_eq h g D E σ hσ heq (x.1, x.2, z) hx

/-- Every direction step projects to the same square or to a star neighbor. -/
theorem squareOfCube_step (c : Cube) (i : Fin 3) :
    squareOfCube (stepCube c i) = squareOfCube c ∨
      SqStarAdj (squareOfCube (stepCube c i)) (squareOfCube c) := by
  fin_cases i <;>
    simp [squareOfCube, stepCube, setCubeCoord, cubeCoord, SqStarAdj, Prod.ext_iff]

/-- The transverse HMSOS constraints survive the same replacement,
provided the new exterior satisfies them (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem replaceDefectExterior_antitone_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x)
    (i : Fin 3) (hmono : AntitoneIn i σ) (hbase : AntitoneIn i (sosSpin g)) :
    AntitoneIn i (replaceDefectExterior g D σ) := by
  intro c
  have hp := squareOfCube_step c i
  have hpr : squareOfCube c = squareOfCube (stepCube c i) ∨
      SqStarAdj (squareOfCube c) (squareOfCube (stepCube c i)) := by
    rcases hp with hp | hp
    · exact Or.inl hp.symm
    · exact Or.inr ((show sqStarGraph.Adj _ _ from hp).symm)
  have hl := replaceDefectExterior_agrees_of_local_eq h g D E σ hσ heq
  by_cases hc : squareOfCube c ∈ D
  · rw [← hl c (support_mem_nbhd1 D hc),
      ← hl (stepCube c i) (nbhd1_of_eq_or_star D hc hp)]
    exact hmono c
  · by_cases hd : squareOfCube (stepCube c i) ∈ D
    · rw [← hl c (nbhd1_of_eq_or_star D hd hpr),
        ← hl (stepCube c i) (support_mem_nbhd1 D hd)]
      exact hmono c
    · simpa [replaceDefectExterior, hc, hd] using hbase c

/-- An energy-preserving map of actual HMSOS one-step preimages. -/
theorem replaceDefectExterior_mem_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ HMSOSOneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x)
    (hg : HMSOSLocalMonotonicity (sosSpin g)) :
    replaceDefectExterior g D σ ∈ HMSOSOneStepPreimages g D E := by
  refine ⟨⟨replaceDefectExterior_admissible_of_local_eq h g D E σ hσ.1 heq,
    replaceDefectExterior_support h g D E σ hσ.1,
    replaceDefectExterior_excess_of_local_eq h g D E σ hσ.1 heq⟩, ?_⟩
  exact ⟨replaceDefectExterior_antitone_of_local_eq h g D E σ hσ.1 heq 0 hσ.2.1 hg.1,
    replaceDefectExterior_antitone_of_local_eq h g D E σ hσ.1 heq 1 hσ.2.2 hg.2⟩

end
end TiltedIsing.Impl.Lozenge

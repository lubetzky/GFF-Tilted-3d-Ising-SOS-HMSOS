-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityTransport
public import TiltedIsing.Impl.Tetris.Polymer

/-!
# Local replacement of the exterior reference

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: the reference outside the neighborhood of a defect
can be replaced without changing its local columns. These transport
helpers keep the global no-bubble and surface-connectivity requirements.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Replace the exterior of a defect by another reference graph
(Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). Every supported column is retained in full. -/
def replaceDefectExterior (g : Square → ℤ) (D : Finset Square)
    (σ : Cube → Bool) (c : Cube) : Bool :=
  if squareOfCube c ∈ D then σ c else sosSpin g c

theorem support_mem_nbhd1 (D : Finset Square) {x : Square} (hx : x ∈ D) :
    x ∈ nbhd1 (D : Set Square) := by
  rw [← defectNeighborhood_coe]
  apply Finset.mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  simp [Prod.le_def]

theorem replaceDefectExterior_column (g : Square → ℤ) (D : Finset Square)
    (σ : Cube → Bool) (x : Square) :
    column (replaceDefectExterior g D σ) x =
      if x ∈ D then column σ x else column (sosSpin g) x := by
  split_ifs with hx <;> funext z <;>
    simp [column, fiber, setCubeCoord, replaceDefectExterior, squareOfCube, hx]

theorem oneStepPreimage_column_outside {h : Square → ℤ} {D : Finset Square} {E : ℕ}
    {σ : Cube → Bool} (hσ : σ ∈ OneStepPreimages h D E) {x : Square} (hx : x ∉ D) :
    column σ x = column (sosSpin h) x := by
  have he := defectSupport_eq_columns_differ σ hσ.1.1 h
    (by
      intro x z
      exact congrFun ((admissiblePreimage_iff_tetris_eq σ h).mp hσ.1).2 (x.1, x.2, z))
  have hn : x ∉ defectSupport σ := by rw [hσ.2.1]; exact hx
  rw [he] at hn
  exact Classical.not_not.mp hn

theorem replaceDefectExterior_agrees_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x) :
    ∀ c, squareOfCube c ∈ nbhd1 (D : Set Square) →
      σ c = replaceDefectExterior g D σ c := by
  intro c hc
  by_cases hd : squareOfCube c ∈ D
  · simp [replaceDefectExterior, hd]
  · rw [replaceDefectExterior, if_neg hd]
    have ho := congrFun (oneStepPreimage_column_outside hσ hd) c.2.2
    change σ c = sosSpin h c at ho
    rw [ho]
    change decide (c.2.2 < h (squareOfCube c)) = decide (c.2.2 < g (squareOfCube c))
    rw [heq _ hc]

theorem replaceDefectExterior_ends (g : Square → ℤ) (D : Finset Square)
    (σ : Cube → Bool) (hσ : HasVerticalEnds σ) :
    HasVerticalEnds (replaceDefectExterior g D σ) := by
  intro x
  rw [replaceDefectExterior_column]
  split
  · exact hσ x
  · exact sosSpin_hasVerticalEnds g x

/-- The global no-bubble predicate survives a change of exterior
reference agreeing near the defect (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem replaceDefectExterior_noBubble_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x) :
    PlaneNoBubble (replaceDefectExterior g D σ) := by
  let τ := replaceDefectExterior g D σ
  have hlocal := replaceDefectExterior_agrees_of_local_eq h g D E σ hσ heq
  have hout : ∀ c, squareOfCube c ∉ D → τ c = sosSpin g c := by
    intro c hc
    exact if_neg hc
  refine ⟨replaceDefectExterior_ends g D σ hσ.1.1.1, ?_, ?_⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ D
    · have hsc : σ c = true := (hlocal c (support_mem_nbhd1 D hd)).trans hc
      exact footprintPhasePath_firstExit_transport σ τ g D hlocal hout true c hd
        (hσ.1.1.2.1 c hsc)
    · exact ⟨c, .refl, sosTail true c hc hd⟩
  · intro c hc
    by_cases hd : squareOfCube c ∈ D
    · have hsc : σ c = false := (hlocal c (support_mem_nbhd1 D hd)).trans hc
      exact footprintPhasePath_firstExit_transport σ τ g D hlocal hout false c hd
        (hσ.1.1.2.2.1 c hsc)
    · exact ⟨c, .refl, sosTail false c hc hd⟩
where
  sosTail (b : Bool) (c : Cube) (hc : replaceDefectExterior g D σ c = b)
      (hd : squareOfCube c ∉ D) :
      footprintPhaseTail (replaceDefectExterior g D σ) b c := by
    have hs : sosSpin g c = b := by simpa [replaceDefectExterior, hd] using hc
    have ht : footprintPhaseTail (sosSpin g) b c := by
      cases b
      · exact sosSpin_vacantTail g hs
      · exact sosSpin_occupiedTail g hs
    cases b <;> simp only [footprintPhaseTail, Bool.false_eq_true, ite_false, ite_true] at ht ⊢
    · obtain ⟨x, R, hx, hy, hz, htail⟩ := ht
      refine ⟨x, R, hx, hy, hz, ?_⟩
      intro z hR
      have hxd : squareOfCube (x.1, x.2, z) ∉ D := by
        simpa [squareOfCube, hx, hy] using hd
      simpa [replaceDefectExterior, hxd] using htail z hR
    · obtain ⟨x, L, hx, hy, hz, htail⟩ := ht
      refine ⟨x, L, hx, hy, hz, ?_⟩
      intro z hL
      have hxd : squareOfCube (x.1, x.2, z) ∉ D := by
        simpa [squareOfCube, hx, hy] using hd
      simpa [replaceDefectExterior, hxd] using htail z hL


/-- Finite supported columns remain a finite perturbation of the new
reference after replacing the exterior (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem replaceDefectExterior_finite (g : Square → ℤ) (D : Finset Square)
    (σ : Cube → Bool) (hends : HasVerticalEnds σ) :
    FiniteSOSPerturbation (replaceDefectExterior g D σ) g := by
  apply finiteSOSPerturbation_of_finite_column_support _ g
    (replaceDefectExterior_ends g D σ hends)
  apply D.finite_toSet.subset
  intro x hx
  by_contra hn
  exact hx (by simpa only [replaceDefectExterior_column, if_neg (show x ∉ D from hn)])

/-- Global plane admissibility, including the full edge-connected
surface, is retained by local exterior replacement (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem replaceDefectExterior_admissible_of_local_eq
    (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x) :
    IsAdmissiblePreimage (replaceDefectExterior g D σ) g := by
  have hNB := replaceDefectExterior_noBubble_of_local_eq h g D E σ hσ heq
  have hpert := replaceDefectExterior_finite g D σ hσ.1.1.1
  have hconn : DisagreementSurfaceConnected (replaceDefectExterior g D σ) := by
    intro b b' hb hb'
    exact planeNoBubble_samePlaquetteComponent g _ hpert hNB hb hb'
  refine ⟨(admissibleOneStep_iff_planeNoBubble _).mpr ⟨hNB, hconn⟩, ?_⟩
  intro x
  change charge (column (replaceDefectExterior g D σ) x) = g x
  rw [replaceDefectExterior_column]
  split_ifs with hx
  · exact (hσ.1.2 x).trans (heq x (support_mem_nbhd1 D hx))
  · exact charge_graphColumn (g x)

/-- The exact defect support is retained (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem replaceDefectExterior_support (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E) :
    defectSupport (replaceDefectExterior g D σ) = (D : Set Square) := by
  ext x
  change (1 < dots (replaceDefectExterior g D σ) x) ↔ x ∈ D
  by_cases hx : x ∈ D
  · have hcol : column (replaceDefectExterior g D σ) x = column σ x := by
      rw [replaceDefectExterior_column, if_pos hx]
    have hdots : dots (replaceDefectExterior g D σ) x = dots σ x := by
      simp only [dots, dotLevels, hcol]
    rw [hdots]
    have hmem : x ∈ defectSupport σ := by rw [hσ.2.1]; exact hx
    exact ⟨fun _ => hx, fun _ => hmem⟩
  · have hcol : column (replaceDefectExterior g D σ) x = column (sosSpin g) x := by
      rw [replaceDefectExterior_column, if_neg hx]
    have hdots : dots (replaceDefectExterior g D σ) x = 1 := by
      calc
        dots (replaceDefectExterior g D σ) x = dots (sosSpin g) x := by
          simp only [dots, dotLevels, hcol]
        _ = 1 := dots_sosSpin g x
    simp [hdots, hx]

end
end TiltedIsing.Impl.Lozenge

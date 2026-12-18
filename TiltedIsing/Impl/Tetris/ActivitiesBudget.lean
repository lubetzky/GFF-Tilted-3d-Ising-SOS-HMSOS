-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Activities
public import TiltedIsing.Impl.Tetris.SupportCount

import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped Classical

/-- The two transverse endpoints of a reference bond (the proof of Proposition 2.14 [`prop:positive-budget`]).
For a vertical reference dot these endpoints coincide. -/
def referenceBondSquares (q : Bond) : Square × Square :=
  ((q.1.1, q.1.2.1),
   ((q.1 + TiltedIsing.unitVec q.2).1, (q.1 + TiltedIsing.unitVec q.2).2.1))

/-- Reference dots above, and reference arrows incident to, a set of squares
(Proposition 2.14 [`prop:positive-budget`]). -/
def ReferenceIncident (S : Finset Square) (q : Bond) : Prop :=
  (referenceBondSquares q).1 ∈ S ∨ (referenceBondSquares q).2 ∈ S

/-- A connected nonempty defect support is allowed by W when every reference plaquette
incident to its one-square neighborhood belongs to W (Proposition 2.14 [`prop:positive-budget`]).
The reference plaquette carrier includes each physical face exactly once. -/
def IsBudgetSupport (h : Square → ℤ) (W : Finset (ReferencePlaquette (sosSpin h)))
    (D : Finset Square) : Prop :=
  D.Nonempty ∧ SqStarConnected (D : Set Square) ∧
    ∀ q : ReferencePlaquette (sosSpin h),
      ReferenceIncident (defectNeighborhood D) q.1 → q ∈ W

/-- Supports of a compatible one-step family neither overlap nor touch at a corner
(the proof of Proposition 2.14 [`prop:positive-budget`]). -/
def BudgetCompatible (F : Finset (Finset Square)) : Prop :=
  (F : Set (Finset Square)).Pairwise fun D E => ∀ x ∈ D, ∀ y ∈ E, x ≠ y ∧ ¬ SqStarAdj x y

/-- All allowed supports form a finite collection: each support square has its unique
reference dot in W (the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem budgetSupports_finite (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) :
    {D | IsBudgetSupport h W D}.Finite := by
  classical
  apply (W.image referencePlaquetteSquare).powerset.finite_toSet.subset
  intro D hD
  apply Finset.mem_powerset.mpr
  intro x hx
  apply Finset.mem_image.mpr
  refine ⟨sosReferenceDot h x, hD.2.2 _ ?_, rfl⟩
  left
  change x ∈ defectNeighborhood D
  exact subset_defectNeighborhood D hx

/-- The genuine finite set of allowed supports for the positive one-step gas. -/
noncomputable def budgetSupports (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) : Finset (Finset Square) :=
  (budgetSupports_finite h W).toFinset

@[simp] theorem mem_budgetSupports (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (D : Finset Square) :
    D ∈ budgetSupports h W ↔ IsBudgetSupport h W D := by
  classical
  simp [budgetSupports]

/-- The positive-budget sum includes the empty family and retains the original support
compatibility, even when enlarged neighborhoods overlap (Proposition 2.14 [`prop:positive-budget`]).
The activity is extended-valued until its proved bound establishes finiteness. -/
noncomputable def positiveBudgetSum (β : ℝ) (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) : ENNReal := by
  classical
  exact ∑ F ∈ (budgetSupports h W).powerset.filter BudgetCompatible,
    ∏ D ∈ F, defectActivity β h D

/-- Every support selected by W has its reference dot in W at each square. -/
theorem budgetSupport_dot_mem (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (D : Finset Square)
    (hD : IsBudgetSupport h W D) (x : Square) (hx : x ∈ D) :
    sosReferenceDot h x ∈ W := by
  apply hD.2.2
  left
  exact subset_defectNeighborhood D hx

/-- The one-square ball has nine squares. -/
theorem squareBall_card (x : Square) :
    (Finset.Icc (x.1 - 1, x.2 - 1) (x.1 + 1, x.2 + 1)).card = 9 := by
  rw [Finset.card_Icc_prod]
  simp [Int.card_Icc, show x.1 + 1 + 1 - (x.1 - 1) = 3 by omega,
    show x.2 + 1 + 1 - (x.2 - 1) = 3 by omega]

/-- The at most eighteen squares that can witness the incidence of a reference edge with
one-square neighborhoods (the proof of Proposition 2.14 [`prop:positive-budget`]). -/
def referenceIncidenceSquares (q : Bond) : Finset Square :=
  let e := referenceBondSquares q
  Finset.Icc (e.1.1 - 1, e.1.2 - 1) (e.1.1 + 1, e.1.2 + 1) ∪
    Finset.Icc (e.2.1 - 1, e.2.2 - 1) (e.2.1 + 1, e.2.2 + 1)

/-- Each reference bond has at most eighteen possible incidence witnesses. -/
theorem referenceIncidenceSquares_card_le (q : Bond) :
    (referenceIncidenceSquares q).card ≤ 18 := by
  unfold referenceIncidenceSquares
  exact (Finset.card_union_le _ _).trans (by rw [squareBall_card, squareBall_card])

/-- An incidence has a witness in the original support, within one square-star step of a
reference-edge endpoint. -/
theorem referenceIncident_iff (D : Finset Square) (q : Bond) :
    ReferenceIncident (defectNeighborhood D) q ↔
      ∃ x ∈ D, x ∈ referenceIncidenceSquares q := by
  classical
  simp only [ReferenceIncident, defectNeighborhood, Finset.mem_biUnion,
    referenceIncidenceSquares, Finset.mem_union, Finset.mem_Icc, Prod.le_def]
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx, Or.inl (by rcases h with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩; omega)⟩
    · exact ⟨x, hx, Or.inr (by rcases h with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩; omega)⟩
  · rintro ⟨x, hx, h | h⟩
    · exact Or.inl ⟨x, hx, by rcases h with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩; omega⟩
    · exact Or.inr ⟨x, hx, by rcases h with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩; omega⟩

/-- Distinct compatible supports cannot use the same incidence witness. Consequently each
reference edge is incident to at most eighteen neighborhoods, including overlapping ones
(the proof of Proposition 2.14 [`prop:positive-budget`]). -/
theorem compatible_referenceIncidence_le (F : Finset (Finset Square))
    (hF : BudgetCompatible F) (q : Bond) :
    (F.filter fun D => ReferenceIncident (defectNeighborhood D) q).card ≤ 18 := by
  classical
  let A := F.filter fun D => ReferenceIncident (defectNeighborhood D) q
  have hex (D : Finset Square) (hD : D ∈ A) :
      ∃ x ∈ D, x ∈ referenceIncidenceSquares q :=
    (referenceIncident_iff D q).mp (Finset.mem_filter.mp hD).2
  let f : Finset Square → Square := fun D =>
    if hD : D ∈ A then Classical.choose (hex D hD) else (0, 0)
  have hf (D : Finset Square) (hD : D ∈ A) :
      f D ∈ D ∧ f D ∈ referenceIncidenceSquares q := by
    simp only [f, dif_pos hD]
    exact Classical.choose_spec (hex D hD)
  apply (Finset.card_le_card_of_injOn f (fun D hD => (hf D hD).2) ?_).trans
    (referenceIncidenceSquares_card_le q)
  intro D hD E hE heq
  by_contra hne
  have h := hF (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hE).1 hne
    (f D) (hf D hD).1 (f E) (hf E hE).1
  exact h.1 heq

end TiltedIsing.Impl.Tetris

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientActivity
public import TiltedIsing.Impl.Tetris.CorrectCount

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Quotient-fiber states with one fixed defect support and excess, as in
the proof of Lemma 2.15 [`lem:quotient-one-step`]. -/
abbrev QuotientDefectPreimages (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q))
    (E : ℕ) :=
  {σ : QuotientOneStepFiber Q h //
    quotientFiberDefectSupport Q h σ = D ∧ quotientFiberExcess Q h σ = E}

/-- Quotient vertices incident to a supported defect square. The image retains the four corner
directions before identifying vertices in the quotient (the proof of Lemma 2.15 [`lem:quotient-one-step`]).
-/
noncomputable def quotientAffectedVertices (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) :
    Finset (TransverseQuotientSites Q) := by
  classical
  exact (D.product Finset.univ).image fun p =>
    QuotientAddGroup.mk (squareCornerVertex (quotientSiteRepresentative Q p.1) p.2)

/-- At most four quotient vertex classes are affected per defect square, including when some
directions are identified by short periods. -/
theorem quotientAffectedVertices_card_le (Q : FiniteTransverseQuotient)
    (D : Finset (TransverseQuotientSites Q)) :
    (quotientAffectedVertices Q D).card ≤ 4 * D.card := by
  classical
  unfold quotientAffectedVertices
  calc
    _ ≤ (D.product Finset.univ).card := Finset.card_image_le
    _ = D.card * 4 := by simp
    _ = 4 * D.card := by omega

/-- Local dot and arrow counts at a quotient vertex, read at its chosen plane lift. -/
noncomputable def quotientLocalDotCount (σ : Cube → Bool)
    (Q : FiniteTransverseQuotient) (v : TransverseQuotientSites Q) : ℕ :=
  localDotCount σ (quotientSiteRepresentative Q v)

noncomputable def quotientLocalArrowCount (σ : Cube → Bool)
    (Q : FiniteTransverseQuotient) (v : TransverseQuotientSites Q) : ℕ :=
  localArrowCount σ (quotientSiteRepresentative Q v)

/-- The plane one-step admissibility of a quotient-fiber state. The quotient no-bubble
condition yields edge-connectedness on its covering plane. -/
theorem quotientFiber_admissibleOneStep (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h) :
    AdmissibleOneStep σ.1 := by
  apply (admissibleOneStep_iff_planeNoBubble σ.1).2
  exact ⟨σ.2.2.1, quotientPlaneNoBubble_surfaceConnected σ.1 σ.2.2.1⟩

/-- Corner orders observed at one quotient vertex among states with a fixed quotient diagram
multiplicity. Each order is the ordinary plane corner order at a lift of that vertex; this is the
local lift used in the quotient diagram count (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
def quotientLocalCornerOrders (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (v : TransverseQuotientSites Q) (μ : DecoratedLetter → ℕ) :
    Set (List (Finset DecoratedLetter)) :=
  {l | ∃ s : QuotientDefectPreimages Q h D E,
    (∀ a, decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
      (quotientSiteRepresentative Q v) a = μ a) ∧
    decoratedCornerOrder s.1.1 (quotientFiber_admissibleOneStep Q h s.1)
      (quotientSiteRepresentative Q v) = l}

theorem quotientLocalCornerOrders_subset_realizable (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (v : TransverseQuotientSites Q) (μ : DecoratedLetter → ℕ) :
    quotientLocalCornerOrders Q h D E v μ ⊆
      RealizableCornerOrders (quotientSiteRepresentative Q v) μ := by
  rintro l ⟨s, hmult, rfl⟩
  exact ⟨s.1.1, quotientFiber_admissibleOneStep Q h s.1, hmult, rfl⟩

/-- Explicit lift injection from a fixed-multiplicity quotient corner-order fiber into the
corresponding plane corner-order fiber. -/
noncomputable def quotientLocalCornerOrderLift (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (v : TransverseQuotientSites Q) (μ : DecoratedLetter → ℕ) :
    {l // l ∈ quotientLocalCornerOrders Q h D E v μ} ↪
      {l // l ∈ RealizableCornerOrders (quotientSiteRepresentative Q v) μ} where
  toFun l := ⟨l.1, quotientLocalCornerOrders_subset_realizable Q h D E v μ l.2⟩
  inj' := by
    intro l₁ l₂ heq
    apply Subtype.ext
    exact congrArg
      (fun z : {l // l ∈ RealizableCornerOrders (quotientSiteRepresentative Q v) μ} => z.1)
      heq

/-- Lifting a quotient vertex to the plane embeds its possible corner orders into the plane
realizable orders with the same fixed dot and arrow multiplicities. Consequently the sharp local
bound eq. (2.7) [`eq:dot-first`] applies unchanged, regardless of wrapping or short periods
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientLocalCornerOrders_le_dotFirst (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (v : TransverseQuotientSites Q) (μ : DecoratedLetter → ℕ) :
    (quotientLocalCornerOrders Q h D E v μ).ncard ≤
      8 ^ cornerMultiplicityDots μ * Nat.choose
        (cornerMultiplicityArrows μ + cornerMultiplicityDots μ)
        (cornerMultiplicityDots μ) := by
  have hfinite := realizableCornerOrders_finite (quotientSiteRepresentative Q v) μ
  exact (Set.ncard_le_ncard
    (quotientLocalCornerOrders_subset_realizable Q h D E v μ) hfinite).trans
      (dotFirst (quotientSiteRepresentative Q v) μ)

/-- The same local-order injection in the finite form used to multiply corner counts. -/
theorem quotientLocalCornerOrders_card_le_dotFirst (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (v : TransverseQuotientSites Q) (μ : DecoratedLetter → ℕ) :
    (quotientLocalCornerOrders Q h D E v μ).Finite ∧
      (quotientLocalCornerOrders Q h D E v μ).ncard ≤
        8 ^ cornerMultiplicityDots μ * Nat.choose
          (cornerMultiplicityArrows μ + cornerMultiplicityDots μ)
          (cornerMultiplicityDots μ) := by
  have hsub := quotientLocalCornerOrders_subset_realizable Q h D E v μ
  have hfinite := realizableCornerOrders_finite (quotientSiteRepresentative Q v) μ
  exact ⟨hfinite.subset hsub, quotientLocalCornerOrders_le_dotFirst Q h D E v μ⟩

/-- For the fixed multiplicity at a lifted quotient vertex, the exponents in `dotFirst` are
exactly the quotient local dot and arrow counts. -/
theorem quotientLocalMultiplicity_eq_counts (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) (E : ℕ)
    (s : QuotientDefectPreimages Q h D E) (v : TransverseQuotientSites Q) :
    cornerMultiplicityDots
        (decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
          (quotientSiteRepresentative Q v)) = quotientLocalDotCount s.1.1 Q v ∧
    cornerMultiplicityArrows
        (decoratedMultiplicity (dots s.1.1) (interfaceArrowMultiplicity s.1.1)
          (quotientSiteRepresentative Q v)) = quotientLocalArrowCount s.1.1 Q v := by
  constructor
  · rfl
  · unfold cornerMultiplicityArrows quotientLocalArrowCount localArrowCount
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [decoratedMultiplicity, decoratedCornerEdge, interfaceArrowMultiplicity]
    have hadj : SqAdj (cornerEdge (quotientSiteRepresentative Q v) i).1
        (cornerEdge (quotientSiteRepresentative Q v) i).2 := by
      fin_cases i <;> norm_num [cornerEdge, SqAdj]
    have hrev : SqAdj (cornerEdge (quotientSiteRepresentative Q v) i).2
        (cornerEdge (quotientSiteRepresentative Q v) i).1 := by
      fin_cases i <;> norm_num [cornerEdge, SqAdj]
    simp [hadj, hrev]

end TiltedIsing.Impl.Tetris

end

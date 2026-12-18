-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds
public import TiltedIsing.Impl.RG.MarkedLabelExtraction

/-!
# Thin and fat label allocations of the absolute insertion sum on the RG carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`] (proof of `lem:marked-union-envelopes`). A summand of the absolute insertion sum
`rgMarkedOverlapSum` (eq. (4.2) [`eq:rg-absolute-insertion`]) is a witness `W`, a collection `C` of patterns with
pairwise disjoint supports meeting `S(W)` whose union with `W` is `U`, and, after expanding
`q = qᵗ + qᶠ` in every factor, a choice `T' ⊆ C` of the thin-labelled factors. The thin mass of the
summand is `∑_{P ∈ T'} |P|`. The thin part of the insertion collects the summands of thin mass at
least `δ |U|`, the fat part the others (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). These definitions live on the carrier
`RGTorusPattern T` itself (no periodic reference), so that patterns of the canonical coefficients
lying in no periodic reference are included.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Label carrier: a witness, a collection of patterns, and the thin-labelled subcollection. -/
abbrev RGMarkedLabel (T : RGTorusShape) :=
  (_ : RGTorusPattern T) × (_ : Finset (RGTorusPattern T)) × Finset (RGTorusPattern T)

/-- The witnesses admitted at root `x`, threshold `s` and output `U` (outer sum of
`rgMarkedOverlapSum`, eq. (4.2) [`eq:rg-absolute-insertion`]). -/
def rgOuterWitnesses {T : RGTorusShape} (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : Finset (RGTorusPattern T) :=
  marked.filter (fun W => x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)

/-- The collections above a witness (inner sum of `rgMarkedOverlapSum`, eq. (4.2) [`eq:rg-absolute-insertion`]). -/
def rgInnerCollections {T : RGTorusShape} (W : RGTorusPattern T)
    (U : Finset (RGTorusEdgeOrbit T)) : Finset (Finset (RGTorusPattern T)) :=
  (Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsRGMarkedOverlapFamily W.1 U)

/-- The labelled summands of the insertion sum at root `x`, threshold `s` and output `U`
(eq. (4.2) [`eq:rg-absolute-insertion`] with `q = qᵗ + qᶠ` expanded, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def rgMarkedLabels {T : RGTorusShape} (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : Finset (RGMarkedLabel T) :=
  (rgOuterWitnesses marked x s U).sigma
    (fun W => (rgInnerCollections W U).sigma (fun C => C.powerset))

/-- `rgMarkedOverlapSum` is the nested sum over `rgOuterWitnesses` and `rgInnerCollections`. -/
theorem rgMarkedOverlapSum_eq_nested {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori) (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) :
    rgMarkedOverlapSum D β ξ T hT marked x s U =
      ∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U,
        ∏ P ∈ C, (D.torusThinEnvelope β ξ T hT P + D.torusFatEnvelope β ξ T hT P) := by
  unfold rgMarkedOverlapSum rgOuterWitnesses rgInnerCollections
  congr

/-- The weight of a labelled summand: thin factors for the thin-labelled patterns, fat factors for
the others. -/
def rgLabelWeight {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ) (j : RGMarkedLabel T) : ℝ :=
  (∏ p ∈ j.2.2, ct p) * ∏ p ∈ j.2.1 \ j.2.2, cf p

/-- The thin mass of a labelled summand. -/
def rgLabelMass {T : RGTorusShape} (j : RGMarkedLabel T) : ℝ :=
  ∑ p ∈ j.2.2, (rgTorusPatternSize p : ℝ)

/-- The thin allocation: summands of thin mass at least `δ |U|` (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
def rgMarkedThinPart {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  ∑ j ∈ (rgMarkedLabels marked x s U).filter (fun j => δ * (U.card : ℝ) ≤ rgLabelMass j),
    rgLabelWeight ct cf j

/-- The fat allocation: the complementary summands. -/
def rgMarkedFatPart {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  ∑ j ∈ (rgMarkedLabels marked x s U).filter (fun j => ¬ δ * (U.card : ℝ) ≤ rgLabelMass j),
    rgLabelWeight ct cf j

/-- The enhanced insertion sum equals the label sum with the exponential enhancement of the thin
mass (eq. (4.11) [`eq:marked-collection-budget`]). -/
theorem rgMarkedEnhanced_eq_labels {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) (A : ℝ) :
    (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U,
        ∏ P ∈ C, (ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P)) =
      ∑ j ∈ rgMarkedLabels marked x s U,
        Real.exp (A / 2 * rgLabelMass j) * rgLabelWeight ct cf j :=
  markedSigmaExpansion (rgOuterWitnesses marked x s U) (fun W => rgInnerCollections W U) ct cf
    rgTorusPatternSize A

/-- Without enhancement the insertion sum is the sum of its two allocations; both are
nonnegative; a bound on the enhanced sum yields the thin decay and the fat growth bound
(the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). -/
theorem rgMarkedParts_of_enhancedBound {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (hct : ∀ P, 0 ≤ ct P) (hcf : ∀ P, 0 ≤ cf P)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ)
    (U : Finset (RGTorusEdgeOrbit T)) (A e : ℝ) (hA : 0 ≤ A)
    (hb : (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U,
        ∏ P ∈ C, (ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P)) ≤
      Real.exp (e * (U.card : ℝ))) :
    (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U, ∏ P ∈ C, (ct P + cf P)) =
      rgMarkedThinPart ct cf marked x s δ U + rgMarkedFatPart ct cf marked x s δ U ∧
    0 ≤ rgMarkedThinPart ct cf marked x s δ U ∧
    0 ≤ rgMarkedFatPart ct cf marked x s δ U ∧
    rgMarkedThinPart ct cf marked x s δ U ≤ Real.exp ((e - A * δ / 2) * (U.card : ℝ)) ∧
    rgMarkedFatPart ct cf marked x s δ U ≤ Real.exp (e * (U.card : ℝ)) := by
  rw [rgMarkedEnhanced_eq_labels] at hb
  have hw : ∀ j ∈ rgMarkedLabels marked x s U, 0 ≤ rgLabelWeight ct cf j := by
    intro j _
    unfold rgLabelWeight
    exact mul_nonneg (Finset.prod_nonneg fun p _ => hct p) (Finset.prod_nonneg fun p _ => hcf p)
  have hq : ∀ j ∈ rgMarkedLabels marked x s U, 0 ≤ rgLabelMass j := by
    intro j _
    exact Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  have hx := markedLabelExtraction (rgMarkedLabels marked x s U) (rgLabelWeight ct cf)
    rgLabelMass A δ (U.card : ℝ) e hA hw hq hb
  have h0 := rgMarkedEnhanced_eq_labels ct cf marked x s U 0
  simp only [zero_mul, zero_div, Real.exp_zero, one_mul] at h0
  have h1 : (∑ W ∈ rgOuterWitnesses marked x s U, ∑ C ∈ rgInnerCollections W U, ∏ P ∈ C, (ct P + cf P)) =
      ∑ j ∈ rgMarkedLabels marked x s U, rgLabelWeight ct cf j := by
    rw [← h0]
    simp
  refine ⟨h1.trans hx.1, ?_⟩
  exact hx.2

end

end TiltedIsing.Impl.RG

end

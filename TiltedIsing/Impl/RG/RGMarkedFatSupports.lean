-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedCollectionCount

/-!
# The supports of the fat allocation: extraction of a decomposition and the count

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] (proof of `lem:marked-union-envelopes`, the count of the `fat` supports) and
Definition 4.4 [`def:rg-witness`] (condition `it:rg-marked`). A support `U` of the fat allocation carries a
labelled summand: a witness `W` through `x`, a collection `F` of fat-labelled patterns, and a
collection `G` of thin-labelled patterns of total size less than `δ|U|`, all meeting `S(W)`, with
`U = W ∪ ⋃F ∪ ⋃G`. Such a `U` is determined by `(W, F, G)`, and the number of pairs `(F, G)` is
controlled by the rooted counts of the constituents through
`card_attachedCollections_le` (every constituent meets `S(W)`, and constituents have pairwise
disjoint supports so that their total size is at most `|U|`). The argument uses the rooted
counts of the constituents and the size of `S(W)`; it does not use a six-class presentation of the
constituents.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A finite family of quotient edge orbits has at most two supporting triangles per edge. -/
theorem rgTorusEdgeFamilySupport_card_le {T : RGTorusShape} (E : Finset (RGTorusEdgeOrbit T)) :
    (rgTorusEdgeFamilySupport E).card ≤ 2 * E.card := by
  unfold rgTorusEdgeFamilySupport
  refine Finset.card_biUnion_le.trans ?_
  calc (∑ e ∈ E, (rgTorusEdgeOrbitSupport e).card) ≤ ∑ _e ∈ E, 2 :=
        Finset.sum_le_sum fun e _ => by
          unfold rgTorusEdgeOrbitSupport
          exact Finset.card_le_two
    _ = 2 * E.card := by simp [mul_comm]

/-- The members of an overlap family of `W` inside `U` have total size at most `|U|`. -/
theorem rgMarkedOverlapFamily_size_le {T : RGTorusShape} {W U : Finset (RGTorusEdgeOrbit T)}
    {C : Finset (RGTorusPattern T)} (hC : IsRGMarkedOverlapFamily W U C) :
    (∑ P ∈ C, (rgTorusPatternSize P : ℝ)) ≤ (U.card : ℝ) := by
  obtain ⟨hsub, hdisj, -, -⟩ := hC
  have hpair : ∀ P ∈ C, ∀ Q ∈ C, P ≠ Q → Disjoint P.1 Q.1 := by
    intro P hP Q hQ hne
    rw [Finset.disjoint_left]
    intro e heP heQ
    have h1 : e.1.1 ∈ rgTorusPatternSupport P := by
      unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
      exact Finset.mem_biUnion.mpr ⟨e, heP, by simp [rgTorusEdgeOrbitSupport]⟩
    have h2 : e.1.1 ∈ rgTorusPatternSupport Q := by
      unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
      exact Finset.mem_biUnion.mpr ⟨e, heQ, by simp [rgTorusEdgeOrbitSupport]⟩
    exact Finset.disjoint_left.mp (hdisj P hP Q hQ hne) h1 h2
  have hcard : (C.biUnion fun P => P.1).card = ∑ P ∈ C, P.1.card :=
    Finset.card_biUnion (fun P hP Q hQ hne => hpair P hP Q hQ hne)
  have hle : (C.biUnion fun P => P.1).card ≤ U.card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he
    exact hsub P hP heP
  have : (∑ P ∈ C, P.1.card) ≤ U.card := hcard ▸ hle
  exact_mod_cast this

/-- A nonzero fat allocation carries a labelled summand with all nonzero factors and thin mass
below `δ |U|`. -/
theorem rgMarkedFatPart_ne_zero {T : RGTorusShape} (ct cf : RGTorusPattern T → ℝ)
    (marked : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (δ : ℝ)
    (U : Finset (RGTorusEdgeOrbit T))
    (h : rgMarkedFatPart ct cf marked x s δ U ≠ 0) :
    ∃ (W : RGTorusPattern T) (C G : Finset (RGTorusPattern T)),
      W ∈ marked ∧ x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U ∧
      IsRGMarkedOverlapFamily W.1 U C ∧ G ⊆ C ∧
      (∑ P ∈ G, (rgTorusPatternSize P : ℝ)) < δ * (U.card : ℝ) ∧
      (∀ P ∈ G, ct P ≠ 0) ∧ (∀ P ∈ C \ G, cf P ≠ 0) := by
  obtain ⟨j, hj, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hjl, hmass⟩ := Finset.mem_filter.mp hj
  unfold rgMarkedLabels rgOuterWitnesses rgInnerCollections at hjl
  obtain ⟨hW, hrest⟩ := Finset.mem_sigma.mp hjl
  obtain ⟨hC, hG⟩ := Finset.mem_sigma.mp hrest
  obtain ⟨hWm, hWprops⟩ := Finset.mem_filter.mp hW
  obtain ⟨hx, hs, hWU⟩ := hWprops
  have hCfam : IsRGMarkedOverlapFamily j.1.1 U j.2.1 := (Finset.mem_filter.mp hC).2
  have hGsub : j.2.2 ⊆ j.2.1 := Finset.mem_powerset.mp hG
  unfold rgLabelWeight at hw
  obtain ⟨ht, hf⟩ := mul_ne_zero_iff.mp hw
  refine ⟨j.1, j.2.1, j.2.2, hWm, hx, hs, hWU, hCfam, hGsub, ?_, ?_, ?_⟩
  · exact lt_of_not_ge hmass
  · intro P hP hz
    exact ht (Finset.prod_eq_zero hP hz)
  · intro P hP hz
    exact hf (Finset.prod_eq_zero hP hz)

end

end TiltedIsing.Impl.RG

end

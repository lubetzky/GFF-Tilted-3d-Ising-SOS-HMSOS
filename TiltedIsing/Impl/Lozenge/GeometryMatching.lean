-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.SparseEntropy

import Mathlib.Tactic

/-!
# Matching budgets for the six-union enumeration

§3.1.2 [`sec:fattening`] uses a single exceptional-edge budget across the six classes,
rather than multiplying six separate sparse-entropy bounds. The entropy term
`κ log(e/κ)` has its continuous value zero at `κ = 0`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- The entropy term of §3.1.2 [`sec:fattening`], including its stated zero convention. -/
noncomputable def sixUnionEntropy (κ : ℝ) : ℝ :=
  κ * Real.log (Real.exp 1 / κ)

@[simp] theorem sixUnionEntropy_zero : sixUnionEntropy 0 = 0 := by
  simp [sixUnionEntropy]

/-- The total exceptional-edge binomial sum of §3.1.2 [`sec:fattening`], including the
endpoint `κ = 0`, has an absolute entropy constant. -/
theorem sixUnion_binomial_bound (s : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    TiltedIsing.Impl.binomialSum (κ / 6) (6 * s) ≤
      Real.exp (10 * sixUnionEntropy κ * (s : ℝ)) := by
  by_cases hzero : κ = 0
  · subst κ
    simp [TiltedIsing.Impl.binomialSum]
  · have hκpos : 0 < κ := lt_of_le_of_ne hκ (Ne.symm hzero)
    have hδpos : 0 < κ / 6 := by positivity
    have hδhalf : κ / 6 ≤ 1 / 2 := by linarith
    have hb := TiltedIsing.Impl.binomialEntropyBound (κ / 6) (6 * s) hδpos hδhalf
    have hlogκ : Real.log κ ≤ 0 := Real.log_nonpos hκ hκone
    have hlog6 : Real.log (6 : ℝ) ≤ 5 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
      linarith
    have hlog : Real.log ((κ / 6)⁻¹) = Real.log 6 - Real.log κ := by
      rw [inv_div, Real.log_div (by norm_num) hzero]
    have hlogE : Real.log (Real.exp 1 / κ) = 1 - Real.log κ := by
      rw [Real.log_div (Real.exp_ne_zero _) hzero, Real.log_exp]
    apply hb.trans
    apply Real.exp_le_exp.mpr
    have hcoeff : 2 * κ * (Real.log 6 - Real.log κ) ≤
        10 * κ * (1 - Real.log κ) := by
      have hinner : 2 * (Real.log 6 - Real.log κ) ≤
          10 * (1 - Real.log κ) := by linarith
      nlinarith
    rw [hlog]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    dsimp [sixUnionEntropy]
    rw [hlogE]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg s)]

/-- Including all remainder matching choices gives the estimate of §3.1.2 [`sec:fattening`].
Here `r` is the number of remainder tiles, so `r ≤ δs` is the source size budget. -/
theorem sixUnion_matchingBudget_bound (s r : ℕ) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (hκone : κ ≤ 1)
    (hr : (r : ℝ) ≤ δ * s) :
    (3 : ℝ) ^ r * TiltedIsing.Impl.binomialSum (κ / 6) (6 * s) ≤
      Real.exp (10 * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
  have h3 : (3 : ℝ) ≤ Real.exp 3 := by
    have h := Real.add_one_le_exp (3 : ℝ)
    linarith
  have hpow : (3 : ℝ) ^ r ≤ Real.exp (3 * δ * s) := by
    calc
      _ ≤ (Real.exp 3) ^ r := pow_le_pow_left₀ (by norm_num) h3 r
      _ = Real.exp ((r : ℝ) * 3) := (Real.exp_nat_mul 3 r).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hb := sixUnion_binomial_bound s hκ hκone
  calc
    _ ≤ Real.exp (3 * δ * s) * Real.exp (10 * sixUnionEntropy κ * s) :=
      mul_le_mul hpow hb (by unfold TiltedIsing.Impl.binomialSum; positivity) (Real.exp_nonneg _)
    _ = Real.exp (3 * δ * s + 10 * sixUnionEntropy κ * s) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ (Nat.cast_nonneg s)])

/-- Selected black triangles determine the exceptional edges, §3.1.2 [`sec:fattening`]. -/
theorem sixUnion_matchingOrientationEdges_subset_of_blackVertices_subset {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hBlack : matchingOrientationBlackVertices M o ⊆ matchingOrientationBlackVertices N o) :
    matchingOrientationEdges M o ⊆ matchingOrientationEdges N o := by
  classical
  rintro e ⟨he, v, w, rfl, hor⟩
  have hMAdj : M.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp he
  have hAdj : honeycomb.Adj v.1 w.1 := by
    simpa [inducedHoneycomb] using M.adj_sub hMAdj
  by_cases hvBlack : v.1.2 = true
  · have hvEq : v.1 = blackVertex v.1.1 := by
      cases h : v.1 with
      | mk p b => cases b <;> simp_all [blackVertex]
    have hvSel : v ∈ matchingOrientationBlackVertices M o := by
      apply Finset.mem_filter.mpr
      constructor
      · simp [blackSupportVertices, hvBlack]
      · exact ⟨w, hMAdj, hor⟩
    have hvSelN : v ∈ matchingOrientationBlackVertices N o := by
      exact hBlack hvSel
    obtain ⟨w', hNAdj, hNOrient⟩ := (Finset.mem_filter.mp hvSelN).2
    have hNAdjGraph : honeycomb.Adj v.1 w'.1 := by
      simpa [inducedHoneycomb] using N.adj_sub hNAdj
    obtain ⟨w₀, hw₀, hwUnique⟩ := black_has_unique_neighbor_of_orientation v.1.1 o
    have hOriginal : honeycomb.Adj (blackVertex v.1.1) w.1 ∧
        edgeOrientation (blackVertex v.1.1) w.1 = o := by
      rw [← hvEq]
      exact ⟨hAdj, hor⟩
    have hNew : honeycomb.Adj (blackVertex v.1.1) w'.1 ∧
        edgeOrientation (blackVertex v.1.1) w'.1 = o := by
      rw [← hvEq]
      exact ⟨hNAdjGraph, hNOrient⟩
    have hwEq : w'.1 = w.1 :=
      (hwUnique w'.1 hNew).trans (hwUnique w.1 hOriginal).symm
    have hwSubEq : w' = w := Subtype.ext hwEq
    have hNAdj' : N.Adj v w := by
      rw [hwSubEq] at hNAdj
      exact hNAdj
    exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hNAdj', v, w, rfl, hor⟩
  · have hvEq : v.1 = whiteVertex v.1.1 := by
      cases h : v.1 with
      | mk p b => cases b <;> simp_all [whiteVertex]
    have hWhiteAdj : honeycomb.Adj (whiteVertex v.1.1) w.1 := by
      rw [← hvEq]
      exact hAdj
    obtain ⟨i, hwEqCoord⟩ := (honeycomb_adj_white_iff v.1.1 w.1).1 hWhiteAdj
    have hwBlack : w.1.2 = true := by rw [hwEqCoord]; rfl
    have hwEq : w.1 = blackVertex w.1.1 := by
      rw [hwEqCoord]
      rfl
    have hMAdjRev : M.Adj w v := hMAdj.symm
    have hOrientRev : edgeOrientation w.1 v.1 = o := by
      simpa [edgeOrientation_symm hAdj] using hor
    have hwSel : w ∈ matchingOrientationBlackVertices M o := by
      apply Finset.mem_filter.mpr
      constructor
      · simp [blackSupportVertices, hwBlack]
      · exact ⟨v, hMAdjRev, hOrientRev⟩
    have hwSelN : w ∈ matchingOrientationBlackVertices N o := by
      exact hBlack hwSel
    obtain ⟨w', hNAdj, hNOrient⟩ := (Finset.mem_filter.mp hwSelN).2
    have hNAdjGraph : honeycomb.Adj w.1 w'.1 := by
      simpa [inducedHoneycomb] using N.adj_sub hNAdj
    obtain ⟨w₀, hw₀, hwUnique⟩ := black_has_unique_neighbor_of_orientation w.1.1 o
    have hOriginal : honeycomb.Adj (blackVertex w.1.1) v.1 ∧
        edgeOrientation (blackVertex w.1.1) v.1 = o := by
      rw [← hwEq]
      exact ⟨hAdj.symm, hOrientRev⟩
    have hNew : honeycomb.Adj (blackVertex w.1.1) w'.1 ∧
        edgeOrientation (blackVertex w.1.1) w'.1 = o := by
      rw [← hwEq]
      exact ⟨hNAdjGraph, hNOrient⟩
    have hvEq' : w'.1 = v.1 :=
      (hwUnique w'.1 hNew).trans (hwUnique v.1 hOriginal).symm
    have hvSubEq : w' = v := Subtype.ext hvEq'
    have hNAdj' : N.Adj v w := by
      have hNAdjRev : N.Adj w v := by
        rw [hvSubEq] at hNAdj
        exact hNAdj
      exact hNAdjRev.symm
    exact ⟨SimpleGraph.Subgraph.mem_edgeSet.mpr hNAdj', v, w, rfl, hor⟩

theorem sixUnion_matchingOrientationEdges_eq_of_blackVertices_eq {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hBlack : matchingOrientationBlackVertices M o = matchingOrientationBlackVertices N o) :
    matchingOrientationEdges M o = matchingOrientationEdges N o := by
  apply Set.Subset.antisymm
  · exact sixUnion_matchingOrientationEdges_subset_of_blackVertices_subset (by
      intro b hb
      rw [← hBlack]
      exact hb)
  · exact sixUnion_matchingOrientationEdges_subset_of_blackVertices_subset (by
      intro b hb
      rw [hBlack]
      exact hb)

theorem sixUnion_matching_eq_of_orientationBlackVertices_eq {V : Finset HexVertex}
    {o : Fin 3} {M N : (inducedHoneycomb V).Subgraph}
    (hM : M.IsPerfectMatching) (hN : N.IsPerfectMatching)
    (hBlack : matchingOrientationBlackVertices M o = matchingOrientationBlackVertices N o) :
    M = N := by
  have hEdges := sixUnion_matchingOrientationEdges_eq_of_blackVertices_eq hBlack
  have hEdgeSet := matching_determined_by_orientation V o M N hM hN hEdges
  apply SimpleGraph.Subgraph.ext
  · rw [hM.2.verts_eq_univ, hN.2.verts_eq_univ]
  · funext v w
    apply propext
    rw [← SimpleGraph.Subgraph.mem_edgeSet, hEdgeSet,
      SimpleGraph.Subgraph.mem_edgeSet]

/-- Perfect matchings of one fixed triangle support, §3.1.2 [`sec:fattening`]. -/
def SixUnionSupportMatching (V : Finset HexVertex) :=
  {M : (inducedHoneycomb V).Subgraph // M.IsPerfectMatching}

noncomputable instance sixUnionSupportVertexFintype (V : Finset HexVertex) :
    Fintype (SupportVertex V) := Fintype.ofFinset V (by intro v; rfl)

noncomputable instance sixUnionSupportMatchingFintype (V : Finset HexVertex) :
    Fintype (SixUnionSupportMatching V) := by
  classical
  unfold SixUnionSupportMatching
  infer_instance

/-- The matched neighbor of a supported triangle, on the existing matching carrier. -/
noncomputable def sixUnionMatchingMate {V : Finset HexVertex}
    (M : SixUnionSupportMatching V) (v : SupportVertex V) : SupportVertex V :=
  ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property) v).choose

/-- The selected neighbor is joined by a matching edge. -/
theorem sixUnionMatchingMate_adj {V : Finset HexVertex}
    (M : SixUnionSupportMatching V) (v : SupportVertex V) :
    M.val.Adj v (sixUnionMatchingMate M v) :=
  ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property) v).choose_spec.1

/-- Record one of three edge orientations at each black triangle of the remainder,
§3.1.2 [`sec:fattening`]. -/
noncomputable def sixUnionRemainderMatchingCode {V : Finset HexVertex}
    (M : SixUnionSupportMatching V) : ↥(blackSupportVertices V) → Fin 3 :=
  fun b => edgeOrientation b.val.val (sixUnionMatchingMate M b.val).val

/-- The black-vertex orientation code records precisely each exceptional set. -/
theorem sixUnionRemainderMatchingCode_mem {V : Finset HexVertex}
    (M : SixUnionSupportMatching V) (o : Fin 3) (b : ↥(blackSupportVertices V)) :
    b.val ∈ matchingOrientationBlackVertices M.val o ↔
      sixUnionRemainderMatchingCode M b = o := by
  classical
  constructor
  · intro hb
    obtain ⟨w, hw, ho⟩ := (Finset.mem_filter.mp hb).2
    have heq := M.property.1.eq_of_adj_left hw (sixUnionMatchingMate_adj M b.val)
    simpa only [sixUnionRemainderMatchingCode, ← heq] using ho
  · intro ho
    exact Finset.mem_filter.mpr ⟨b.property,
      sixUnionMatchingMate M b.val, sixUnionMatchingMate_adj M b.val, ho⟩

/-- The remainder's three-valued black-vertex code determines its matching. -/
theorem sixUnionRemainderMatchingCode_injective (V : Finset HexVertex) :
    Function.Injective (sixUnionRemainderMatchingCode (V := V)) := by
  classical
  intro M N h
  apply Subtype.ext
  apply sixUnion_matching_eq_of_orientationBlackVertices_eq M.property N.property (o := 0)
  ext b
  by_cases hb : b ∈ blackSupportVertices V
  · have hc := congrFun h ⟨b, hb⟩
    rw [sixUnionRemainderMatchingCode_mem M 0 ⟨b, hb⟩,
      sixUnionRemainderMatchingCode_mem N 0 ⟨b, hb⟩, hc]
  · have hM : b ∉ matchingOrientationBlackVertices M.val 0 := by
      intro hm
      exact hb (Finset.mem_filter.mp hm).1
    have hN : b ∉ matchingOrientationBlackVertices N.val 0 := by
      intro hn
      exact hb (Finset.mem_filter.mp hn).1
    simp only [hM, hN]

/-- There are at most three choices at each black vertex of the remainder,
§3.1.2 [`sec:fattening`]. -/
theorem sixUnion_remainderMatching_card_le (V : Finset HexVertex) :
    Nat.card (SixUnionSupportMatching V) ≤ 3 ^ blackVertexCount V := by
  have h := Nat.card_le_card_of_injective _ (sixUnionRemainderMatchingCode_injective V)
  simpa [Nat.card_fun, blackVertexCount] using h

/-- Candidates for exceptional edges, distinguished by class even on overlaps,
§3.1.2 [`sec:fattening`]. -/
abbrev SixUnionExceptionalCandidate (V : Fin 6 → Finset HexVertex) :=
  Σ i : Fin 6, ↥(blackSupportVertices (V i))

/-- The class-tagged exceptional subset of a tuple of six matchings, §3.1.2 [`sec:fattening`]. -/
noncomputable def sixUnionExceptionalSelection (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) (M : ∀ i, SixUnionSupportMatching (V i)) :
    Finset (SixUnionExceptionalCandidate V) :=
  Finset.univ.filter (fun b => b.2.val ∈ matchingOrientationBlackVertices (M b.1).val (o b.1))

/-- One global subset, tagged by class, determines all six matchings. Arbitrary
class overlaps do not change this injection, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionExceptionalSelection_injective (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) : Function.Injective (sixUnionExceptionalSelection V o) := by
  classical
  intro M N h
  funext i
  apply Subtype.ext
  apply sixUnion_matching_eq_of_orientationBlackVertices_eq (M i).property (N i).property
    (o := o i)
  ext b
  by_cases hb : b ∈ blackSupportVertices (V i)
  · have heq := Finset.ext_iff.mp h (⟨i, ⟨b, hb⟩⟩ : SixUnionExceptionalCandidate V)
    simpa [sixUnionExceptionalSelection] using heq
  · have hM : b ∉ matchingOrientationBlackVertices (M i).val (o i) := by
      intro hm
      exact hb (Finset.mem_filter.mp hm).1
    have hN : b ∉ matchingOrientationBlackVertices (N i).val (o i) := by
      intro hn
      exact hb (Finset.mem_filter.mp hn).1
    simp only [hM, hN]

/-- There is exactly one candidate per black triangle per class, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionExceptionalCandidate_card (V : Fin 6 → Finset HexVertex) :
    Fintype.card (SixUnionExceptionalCandidate V) = ∑ i, blackVertexCount (V i) := by
  simp [SixUnionExceptionalCandidate, Fintype.card_sigma, blackVertexCount]

/-- The single class-tagged subset has exactly the sum of the exceptional counts,
§3.1.2 [`sec:fattening`]. -/
theorem sixUnionExceptionalSelection_card (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) (M : ∀ i, SixUnionSupportMatching (V i)) :
    (sixUnionExceptionalSelection V o M).card =
      ∑ i, (matchingOrientationBlackVertices (M i).val (o i)).card := by
  classical
  unfold sixUnionExceptionalSelection
  rw [← Finset.univ_sigma_univ, Finset.filter_sigma]
  simp only [Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun b _ => b.val)
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · intro b hb c hc h
    exact Subtype.ext h
  · intro b hb
    refine ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩

/-- Subsets of bounded cardinality in a finite candidate set, §3.1.2 [`sec:fattening`]. -/
def SixUnionSmallSubsets (α : Type*) [Fintype α] (m : ℕ) :=
  {E : Finset α // E.card ≤ m}

noncomputable instance sixUnionSmallSubsetsFintype (α : Type*) [Fintype α] (m : ℕ) :
    Fintype (SixUnionSmallSubsets α m) := by
  classical
  unfold SixUnionSmallSubsets
  infer_instance

/-- The elementary binomial-sum formula for the exceptional-subset code. -/
theorem sixUnionSmallSubsets_card (α : Type*) [Fintype α] (m : ℕ) :
    Nat.card (SixUnionSmallSubsets α m) =
      ∑ j ∈ Finset.range (m + 1), (Fintype.card α).choose j := by
  classical
  let S : Finset (Finset α) := Finset.univ.powerset.filter (fun E => E.card ≤ m)
  let e : SixUnionSmallSubsets α m ≃ ↥S :=
    { toFun := fun E => ⟨E.val, by simp [S, E.property]⟩
      invFun := fun E => ⟨E.val, (Finset.mem_filter.mp E.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfilter : S = (Finset.range (m + 1)).disjiUnion
      (fun j => (Finset.univ : Finset α).powersetCard j)
      ((Finset.univ : Finset α).pairwise_disjoint_powersetCard.pairwiseDisjoint _) := by
    ext E
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_disjiUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨E.card, by omega, rfl⟩
    · rintro ⟨j, hj, hjE⟩
      omega
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hfilter,
    Finset.card_disjiUnion]
  simp

/-- Six class matchings satisfying the one common exceptional budget of
§3.1.2 [`sec:fattening`]. -/
def SixUnionClassMatchings (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) (m : ℕ) :=
  {M : ∀ i, SixUnionSupportMatching (V i) //
    (∑ i, (matchingOrientationBlackVertices (M i).val (o i)).card) ≤ m}

noncomputable instance sixUnionClassMatchingsFintype (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) (m : ℕ) : Fintype (SixUnionClassMatchings V o m) := by
  classical
  unfold SixUnionClassMatchings
  infer_instance

/-- The global exceptional-subset injection proves the joint binomial count,
§3.1.2 [`sec:fattening`]. No separate budget is assumed for any one class. -/
theorem sixUnionClassMatchings_card_le (V : Fin 6 → Finset HexVertex)
    (o : Fin 6 → Fin 3) (m : ℕ) :
    Nat.card (SixUnionClassMatchings V o m) ≤
      ∑ j ∈ Finset.range (m + 1), (∑ i, blackVertexCount (V i)).choose j := by
  let f : SixUnionClassMatchings V o m →
      SixUnionSmallSubsets (SixUnionExceptionalCandidate V) m := fun M =>
    ⟨sixUnionExceptionalSelection V o M.val, by
      rw [sixUnionExceptionalSelection_card]
      exact M.property⟩
  have hf : Function.Injective f := by
    intro M N h
    apply Subtype.ext
    apply sixUnionExceptionalSelection_injective V o
    exact congrArg Subtype.val h
  have hc := Nat.card_le_card_of_injective f hf
  rw [sixUnionSmallSubsets_card, sixUnionExceptionalCandidate_card] at hc
  exact hc

/-- Joint matching choices for six fixed class supports and the fixed remainder
support, §3.1.2 [`sec:fattening`]. -/
def SixUnionFixedSupportMatchings (V : Fin 6 → Finset HexVertex)
    (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3) (m : ℕ) :=
  SixUnionClassMatchings V o m × SixUnionSupportMatching V₀

noncomputable instance sixUnionFixedSupportMatchingsFintype
    (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3) (m : ℕ) :
    Fintype (SixUnionFixedSupportMatchings V V₀ o m) := by
  unfold SixUnionFixedSupportMatchings
  infer_instance

/-- The fixed-support matching bound in §3.1.2 [`sec:fattening`], with one common cutoff
and the exact binomial factor of the source. -/
theorem sixUnionFixedSupportMatchings_card_le (V : Fin 6 → Finset HexVertex)
    (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3) (s m : ℕ)
    (hN : (∑ i, blackVertexCount (V i)) ≤ 6 * s) :
    Nat.card (SixUnionFixedSupportMatchings V V₀ o m) ≤
      3 ^ blackVertexCount V₀ *
        (∑ j ∈ Finset.range (m + 1), (6 * s).choose j) := by
  have hclasses := sixUnionClassMatchings_card_le V o m
  have hrem := sixUnion_remainderMatching_card_le V₀
  have hsum : (∑ j ∈ Finset.range (m + 1), (∑ i, blackVertexCount (V i)).choose j) ≤
      ∑ j ∈ Finset.range (m + 1), (6 * s).choose j := by
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hN
  rw [SixUnionFixedSupportMatchings, Nat.card_prod, Nat.mul_comm]
  exact Nat.mul_le_mul hrem (hclasses.trans hsum)

/-- All matching choices on fixed supports obey the source entropy estimate,
including `κ = 0`. All constants precede the support data, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionFixedSupportMatchings_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ κ : ℝ), 0 ≤ δ → 0 ≤ κ → κ ≤ 1 →
      ∀ (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3),
        (∑ i, blackVertexCount (V i)) ≤ 6 * s →
        (blackVertexCount V₀ : ℝ) ≤ δ * s →
        (Nat.card (SixUnionFixedSupportMatchings V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
          Real.exp (C * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
  refine ⟨10, by norm_num, ?_⟩
  intro s δ κ hδ hκ hκone V V₀ o hN hr
  have hc := sixUnionFixedSupportMatchings_card_le V V₀ o s ⌊κ * s⌋₊ hN
  have hcut : κ / 6 * ((6 * s : ℕ) : ℝ) = κ * s := by push_cast; ring
  have hc' : (Nat.card (SixUnionFixedSupportMatchings V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
      (3 : ℝ) ^ blackVertexCount V₀ * TiltedIsing.Impl.binomialSum (κ / 6) (6 * s) := by
    unfold TiltedIsing.Impl.binomialSum
    rw [hcut]
    exact_mod_cast hc
  exact hc'.trans (sixUnion_matchingBudget_bound s (blackVertexCount V₀) hδ hκ hκone hr)

/-- Fixed-support matching-count clause of `lem:class-unions#matching-count`, §3.1.2 [`sec:fattening`]. The supports have at most `6s` black-vertex edge candidates in total;
the remainder and exceptional budgets are the source hypotheses. The source's
final support-count assembly at §3.1.2 [`sec:fattening`] is a separate obligation. -/
theorem sixUnions_matchingCount_fixedSupports :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ κ : ℝ), 0 ≤ δ → 0 ≤ κ → κ ≤ 1 →
      ∀ (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3),
        (∑ i, blackVertexCount (V i)) ≤ 6 * s →
        (blackVertexCount V₀ : ℝ) ≤ δ * s →
        Nat.card (SixUnionFixedSupportMatchings V V₀ o ⌊κ * s⌋₊) ≤
          3 ^ blackVertexCount V₀ *
            (∑ j ∈ Finset.range (⌊κ * s⌋₊ + 1), (6 * s).choose j) ∧
        (Nat.card (SixUnionFixedSupportMatchings V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
          Real.exp (C * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := sixUnionFixedSupportMatchings_exp_bound
  refine ⟨C, hC, ?_⟩
  intro s δ κ hδ hκ hκone V V₀ o hN hr
  exact ⟨sixUnionFixedSupportMatchings_card_le V V₀ o s _ hN,
    hb s δ κ hδ hκ hκone V V₀ o hN hr⟩

end TiltedIsing.Impl.Lozenge

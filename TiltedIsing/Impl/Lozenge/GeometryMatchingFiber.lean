-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMatching
public import TiltedIsing.Impl.Lozenge.PatternCount
public import TiltedIsing.Impl.Lozenge.GeometrySupport

/-!
# Actual patterns in the fixed-support matching fibers

The lozenges of §3.1.2 [`sec:fattening`] are the unordered honeycomb edges from
`PatternCount`. Passing to a matching of the induced support forgets no lozenge.
Classes may overlap: the counted object is their union with the remainder.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- A lozenge pattern on an exactly prescribed elementary-triangle support,
§3.1.2 [`sec:fattening`]. Connectivity of each separate class is not required. -/
def SixUnionPatternOnSupport (V : Finset HexVertex) :=
  {P : Finset (Sym2 HexVertex) // IsLozengeMatching P ∧ lozengePatternSupport P = V}

/-- A finite lozenge pattern as a spanning subgraph of its triangle support,
§3.1.2 [`sec:fattening`]. -/
def sixUnionPatternGraph {V : Finset HexVertex} (P : SixUnionPatternOnSupport V) :
    (inducedHoneycomb V).Subgraph where
  verts := Set.univ
  Adj v w := s(v.val, w.val) ∈ P.val
  adj_sub := fun h => P.property.1.1 _ h
  symm := ⟨by intro v w h; simpa only [Sym2.eq_swap] using h⟩
  edge_vert := fun _ => Set.mem_univ _

/-- Every supported triangle has precisely its original lozenge mate. -/
theorem sixUnionPatternGraph_perfect {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) : (sixUnionPatternGraph P).IsPerfectMatching := by
  classical
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro v
  have hv : v.val ∈ lozengePatternSupport P.val := by rw [P.property.2]; exact v.property
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
  have he' : s(v.val, w) ∈ P.val := by simpa [heq] using he
  have hw : w ∈ V := by
    rw [← P.property.2]
    exact Finset.mem_biUnion.mpr ⟨s(v.val, w), he', by simp⟩
  refine ⟨⟨w, hw⟩, he', ?_⟩
  intro u hu
  apply Subtype.ext
  have hs : s(v.val, u.val) = s(v.val, w) := by
    by_contra hn
    have hd := P.property.1.2 _ hu _ he' hn
    have h₁ : v.val ∈ s(v.val, u.val).toFinset := by simp
    have h₂ : v.val ∈ s(v.val, w).toFinset := by simp
    exact Finset.disjoint_left.mp hd h₁ h₂
  rcases Sym2.eq_iff.mp hs with h | h
  · exact h.2
  · exact h.2.trans h.1

/-- The concrete pattern-to-matching map used in §3.1.2 [`sec:fattening`]. -/
def sixUnionPatternMatching {V : Finset HexVertex} (P : SixUnionPatternOnSupport V) :
    SixUnionSupportMatching V :=
  ⟨sixUnionPatternGraph P, sixUnionPatternGraph_perfect P⟩

/-- Recovering the actual honeycomb lozenges from a supported matching,
§3.1.2 [`sec:fattening`]. The finite pair enumeration only implements the existing edge carrier. -/
noncomputable def sixUnionMatchingPattern {V : Finset HexVertex}
    (M : SixUnionSupportMatching V) : Finset (Sym2 HexVertex) := by
  classical
  exact ((Finset.univ : Finset (SupportVertex V × SupportVertex V)).filter
    (fun e => M.val.Adj e.1 e.2)).image (fun e => s(e.1.val, e.2.val))

/-- The matching fiber retains the whole lozenge pattern, not just its support. -/
@[simp] theorem sixUnionMatchingPattern_patternMatching {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) :
    sixUnionMatchingPattern (sixUnionPatternMatching P) = P.val := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨v, w⟩, h, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp h).2
  · intro he
    induction e using Sym2.ind with
    | _ v w =>
      have hv : v ∈ V := by
        rw [← P.property.2]
        exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
      have hw : w ∈ V := by
        rw [← P.property.2]
        exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
      exact Finset.mem_image.mpr ⟨(⟨v, hv⟩, ⟨w, hw⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- Fixed-support patterns inject into the previously counted matching carrier. -/
theorem sixUnionPatternMatching_injective (V : Finset HexVertex) :
    Function.Injective (sixUnionPatternMatching (V := V)) := by
  intro P Q h
  apply Subtype.ext
  simpa using congrArg sixUnionMatchingPattern h

/-- The number of orientation-`o` lozenges, recorded at their black triangles,
§3.1.2 [`sec:fattening`]. Every honeycomb lozenge has exactly one black triangle. -/
noncomputable def sixUnionPatternExceptions {V : Finset HexVertex}
    (P : SixUnionPatternOnSupport V) (o : Fin 3) : ℕ :=
  (matchingOrientationBlackVertices (sixUnionPatternMatching P).val o).card

/-- The actual unions on seven fixed supports satisfying the common exceptional
budget in §3.1.2 [`sec:fattening`]. Overlap agreement is imposed by requiring the union to
be a lozenge matching; it introduces no additional choices. -/
def SixUnionPatternFiber (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex)
    (o : Fin 6 → Fin 3) (m : ℕ) :=
  {W : Finset (Sym2 HexVertex) // IsLozengeMatching W ∧
    ∃ (P : ∀ i, SixUnionPatternOnSupport (V i)) (P₀ : SixUnionPatternOnSupport V₀),
      W = (Finset.univ.biUnion fun i => (P i).val) ∪ P₀.val ∧
      (∑ i, sixUnionPatternExceptions (P i) (o i)) ≤ m}

/-- All lozenges in a tuple of class and remainder matching choices, §3.1.2 [`sec:fattening`]. -/
noncomputable def sixUnionMatchingUnion {V : Fin 6 → Finset HexVertex}
    {V₀ : Finset HexVertex} {o : Fin 6 → Fin 3} {m : ℕ}
    (M : SixUnionFixedSupportMatchings V V₀ o m) : Finset (Sym2 HexVertex) :=
  (Finset.univ.biUnion fun i => sixUnionMatchingPattern (M.1.val i)) ∪
    sixUnionMatchingPattern M.2

/-- Choose a decomposition of a union only to count it. The choice does not assert
uniqueness of a class decomposition, §3.1.2 [`sec:fattening`]. -/
noncomputable def sixUnionPatternFiberCode {V : Fin 6 → Finset HexVertex}
    {V₀ : Finset HexVertex} {o : Fin 6 → Fin 3} {m : ℕ}
    (W : SixUnionPatternFiber V V₀ o m) : SixUnionFixedSupportMatchings V V₀ o m :=
  let P := W.property.2.choose
  let P₀ := W.property.2.choose_spec.choose
  (⟨fun i => sixUnionPatternMatching (P i), W.property.2.choose_spec.choose_spec.2⟩,
    sixUnionPatternMatching P₀)

/-- The fixed-support matching code reconstructs the actual union, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionPatternFiberCode_reconstruct {V : Fin 6 → Finset HexVertex}
    {V₀ : Finset HexVertex} {o : Fin 6 → Fin 3} {m : ℕ}
    (W : SixUnionPatternFiber V V₀ o m) :
    sixUnionMatchingUnion (sixUnionPatternFiberCode W) = W.val := by
  classical
  simp only [sixUnionPatternFiberCode, sixUnionMatchingUnion,
    sixUnionMatchingPattern_patternMatching]
  exact W.property.2.choose_spec.choose_spec.1.symm

/-- Distinct actual unions have distinct matching codes, even if classes overlap
or one union has more than one class decomposition, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionPatternFiberCode_injective (V : Fin 6 → Finset HexVertex)
    (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3) (m : ℕ) :
    Function.Injective (sixUnionPatternFiberCode (V := V) (V₀ := V₀) (o := o) (m := m)) := by
  intro W Z h
  apply Subtype.ext
  have hh := congrArg sixUnionMatchingUnion h
  simpa only [sixUnionPatternFiberCode_reconstruct] using hh

/-- The actual union fiber is finite, since its matching code is finite. -/
noncomputable instance sixUnionPatternFiberFintype (V : Fin 6 → Finset HexVertex)
    (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3) (m : ℕ) :
    Fintype (SixUnionPatternFiber V V₀ o m) :=
  Fintype.ofInjective _ (sixUnionPatternFiberCode_injective V V₀ o m)

/-- Forget the order of the two triangle endpoints, retaining the lozenge
carrier of `PatternCount` (§3.1.2 [`sec:fattening`]). -/
def sixUnionUnorderedPattern (T : Finset (HexVertex × HexVertex)) :
    Finset (Sym2 HexVertex) := T.image (fun e => s(e.1, e.2))

/-- The ordered geometric carrier and the unordered matching carrier have exactly
the same elementary-triangle support, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionUnorderedPattern_support (T : Finset (HexVertex × HexVertex)) :
    lozengePatternSupport (sixUnionUnorderedPattern T) = triangleSupport T := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨f, hf, by simpa only [Sym2.toFinset_mk_eq] using hv⟩
  · intro hv
    obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨s(e.1, e.2), Finset.mem_image.mpr ⟨e, he, rfl⟩,
      by simpa only [Sym2.toFinset_mk_eq] using hv⟩

/-- A patch of the full-plane tiling is a lozenge matching after forgetting endpoint
order. This transfer imposes no orientation convention on the full-plane carrier. -/
theorem sixUnionUnorderedPattern_isMatching
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ) :
    IsLozengeMatching (sixUnionUnorderedPattern T) := by
  classical
  constructor
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact hφ.1 f (hT hf)
  · intro e he f hf hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have hva : v = a.1 ∨ v = a.2 := by simpa using hv
    have hvb : v = b.1 ∨ v = b.2 := by simpa using hw
    obtain ⟨g, _, hu⟩ := hφ.2 v
    have hab := (hu a ⟨hT ha, hva⟩).trans (hu b ⟨hT hb, hvb⟩).symm
    exact hne (congrArg (fun e : HexVertex × HexVertex => s(e.1, e.2)) hab)

/-- Forgetting endpoint order is injective within a tiling, so tile counts agree,
§3.1.2 [`sec:fattening`]. -/
theorem sixUnionUnorderedPattern_card
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ) :
    (sixUnionUnorderedPattern T).card = T.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro e he f hf h
  obtain ⟨g, _, hu⟩ := hφ.2 e.1
  apply (hu e ⟨hT he, Or.inl rfl⟩).trans
  apply (hu f ?_).symm
  refine ⟨hT hf, ?_⟩
  rcases Sym2.eq_iff.mp h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- A finite geometric class patch enters precisely the matching fiber counted
above, §3.1.2 [`sec:fattening`]. -/
def sixUnionGeometricPatternMatching
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ) :
    SixUnionSupportMatching (triangleSupport T) :=
  sixUnionPatternMatching ⟨sixUnionUnorderedPattern T,
    sixUnionUnorderedPattern_isMatching φ hφ T hT, sixUnionUnorderedPattern_support T⟩

/-- The geometric pattern is recovered exactly, as an unordered lozenge set,
from its matching fiber. This closes the carrier-transfer gap of §3.1.2 [`sec:fattening`]. -/
theorem sixUnionGeometricPatternMatching_reconstruct
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ) :
    sixUnionMatchingPattern (sixUnionGeometricPatternMatching φ hφ T hT) =
      sixUnionUnorderedPattern T :=
  sixUnionMatchingPattern_patternMatching _

/-- Counting black support vertices agrees with filtering the actual elementary
triangles, §3.1.2 [`sec:fattening`]. -/
theorem blackVertexCount_eq_filter (V : Finset HexVertex) :
    blackVertexCount V = (V.filter fun v => v.2 = true).card := by
  classical
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv
    exact Finset.mem_filter.mpr ⟨v.property, (Finset.mem_filter.mp hv).2⟩
  · intro v hv w hw h
    exact Subtype.ext h
  · intro v hv
    refine ⟨⟨v, (Finset.mem_filter.mp hv).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hv).2⟩

/-- A support of `s` geometric lozenges has at most `s` black edge candidates,
§3.1.2 [`sec:fattening`]. This bound does not assume disjointness. -/
theorem blackVertexCount_triangleSupport_le (T : Finset (HexVertex × HexVertex))
    (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2) :
    blackVertexCount (triangleSupport T) ≤ T.card := by
  classical
  rw [blackVertexCount_eq_filter, triangleSupport, Finset.filter_biUnion]
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _e ∈ T, 1 := by
      apply Finset.sum_le_sum
      intro e he
      rcases honeycomb_edge_canonical (hT e he) with h | h <;>
        rw [h] <;> simp [blackVertex, whiteVertex, Finset.filter_insert, Finset.filter_singleton]
    _ = T.card := by simp

/-- The six candidate budgets and the remainder budget follow from the actual
source union, §3.1.2 [`sec:fattening`], with no candidate-count premise on that union. -/
theorem sixUnion_geometricCandidateBudgets
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (W T₀ : Finset (HexVertex × HexVertex)) (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hWφ : (W : Set _) ⊆ φ) (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    {δ : ℝ} (hr : (T₀.card : ℝ) ≤ δ * W.card) :
    (∑ i, blackVertexCount (triangleSupport (U i))) ≤ 6 * W.card ∧
      (blackVertexCount (triangleSupport T₀) : ℝ) ≤ δ * W.card := by
  classical
  have hUW : ∀ i, U i ⊆ W := by
    intro i e he
    rw [hW]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  have h₀W : T₀ ⊆ W := by rw [hW]; exact Finset.subset_union_right
  constructor
  · calc
      _ ≤ ∑ _i : Fin 6, W.card := by
        apply Finset.sum_le_sum
        intro i _
        exact (blackVertexCount_triangleSupport_le (U i)
          (fun e he => hφ.1 e (hWφ (hUW i he)))).trans (Finset.card_le_card (hUW i))
      _ = _ := by simp
  · have hb := blackVertexCount_triangleSupport_le T₀
      (fun e he => hφ.1 e (hWφ (h₀W he)))
    exact (by exact_mod_cast hb : (blackVertexCount (triangleSupport T₀) : ℝ) ≤ T₀.card).trans hr

/-- Exceptional black triangles inject into the actual orientation-`o` tiles of
any geometric class patch, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionGeometricPatternMatching_exceptions_le
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ) (o : Fin 3) :
    (matchingOrientationBlackVertices (sixUnionGeometricPatternMatching φ hφ T hT).val o).card ≤
      (T.filter fun e => edgeOrientation e.1 e.2 = o).card := by
  classical
  let S := matchingOrientationBlackVertices (sixUnionGeometricPatternMatching φ hφ T hT).val o
  have hsub : S.image (fun b => b.val) ⊆
      (T.filter fun e => edgeOrientation e.1 e.2 = o).image
        (fun e => blackVertex (tileBlackAnchor e)) := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hbblack : b.val.2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    obtain ⟨w, hw, ho⟩ := (Finset.mem_filter.mp hb).2
    change s(b.val, w.val) ∈ sixUnionUnorderedPattern T at hw
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hw
    have hadj := hφ.1 e (hT he)
    have hinc : b.val = e.1 ∨ b.val = e.2 := by
      rcases Sym2.eq_iff.mp heq with h | h
      · exact Or.inl h.1.symm
      · exact Or.inr h.2.symm
    have hblack : blackVertex (tileBlackAnchor e) = b.val := by
      rcases honeycomb_edge_canonical hadj with h | h <;> rw [h] at hinc ⊢ <;>
        simp only [tileBlackAnchor, blackVertex, whiteVertex, Prod.fst, Prod.snd, ↓reduceIte] at hinc ⊢
      · rcases hinc with hinc | hinc
        · exact hinc.symm
        · exact Bool.noConfusion (hbblack.symm.trans (congrArg Prod.snd hinc))
      · rcases hinc with hinc | hinc
        · exact Bool.noConfusion (hbblack.symm.trans (congrArg Prod.snd hinc))
        · exact hinc.symm
    have heo : edgeOrientation e.1 e.2 = o := by
      rcases Sym2.eq_iff.mp heq with h | h
      · simpa only [h.1, h.2] using ho
      · rw [edgeOrientation_symm hadj]
        simpa only [h.1, h.2] using ho
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heo⟩, hblack⟩
  calc
    S.card = (S.image (fun b => b.val)).card :=
      (Finset.card_image_of_injective S Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le

/-- The full-plane geometric class decomposition actually enters the counted
union fiber. Both matching determination and agreement on every overlap are
proved from the original common tiling, §3.1.2 [`sec:fattening`]. -/
theorem sixUnionGeometricUnion_mem_fiber
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (W T₀ : Finset (HexVertex × HexVertex)) (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hWφ : (W : Set _) ⊆ φ) (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    (o : Fin 6 → Fin 3) (m : ℕ)
    (hm : (∑ i, ((U i).filter fun e => edgeOrientation e.1 e.2 = o i).card) ≤ m) :
    ∃ Z : SixUnionPatternFiber (fun i => triangleSupport (U i)) (triangleSupport T₀) o m,
      Z.val = sixUnionUnorderedPattern W := by
  classical
  have hUW : ∀ i, (U i : Set _) ⊆ φ := by
    intro i e he
    apply hWφ
    rw [hW]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  have h₀φ : (T₀ : Set _) ⊆ φ := by
    intro e he
    apply hWφ
    rw [hW]
    exact Finset.mem_union_right _ he
  let P : ∀ i, SixUnionPatternOnSupport (triangleSupport (U i)) := fun i =>
    ⟨sixUnionUnorderedPattern (U i), sixUnionUnorderedPattern_isMatching φ hφ (U i) (hUW i),
      sixUnionUnorderedPattern_support (U i)⟩
  let P₀ : SixUnionPatternOnSupport (triangleSupport T₀) :=
    ⟨sixUnionUnorderedPattern T₀, sixUnionUnorderedPattern_isMatching φ hφ T₀ h₀φ,
      sixUnionUnorderedPattern_support T₀⟩
  refine ⟨⟨sixUnionUnorderedPattern W,
    sixUnionUnorderedPattern_isMatching φ hφ W hWφ, P, P₀, ?_, ?_⟩, rfl⟩
  · change sixUnionUnorderedPattern W =
      (Finset.univ.biUnion fun i => sixUnionUnorderedPattern (U i)) ∪ sixUnionUnorderedPattern T₀
    simp only [hW, sixUnionUnorderedPattern, Finset.image_union, Finset.biUnion_image]
  · apply (Finset.sum_le_sum (fun i _ =>
      sixUnionGeometricPatternMatching_exceptions_le φ hφ (U i) (hUW i) (o i))).trans hm

/-- `lem:class-unions#matching-count`, §3.1.2 [`sec:fattening`]: the counted objects are
actual lozenge unions on the fixed supports. The common exceptional budget is
encoded in `SixUnionPatternFiber`; no agreement or injectivity premise is added.
The support-count assembly of §3.1.2 [`sec:fattening`] is the subsequent six-unions node. -/
theorem sixUnions_matchingCount :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ κ : ℝ), 0 ≤ δ → 0 ≤ κ → κ ≤ 1 →
      ∀ (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3),
        (∑ i, blackVertexCount (V i)) ≤ 6 * s →
        (blackVertexCount V₀ : ℝ) ≤ δ * s →
        Nat.card (SixUnionPatternFiber V V₀ o ⌊κ * s⌋₊) ≤
          3 ^ blackVertexCount V₀ *
            (∑ j ∈ Finset.range (⌊κ * s⌋₊ + 1), (6 * s).choose j) ∧
        (Nat.card (SixUnionPatternFiber V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
          Real.exp (C * (δ + sixUnionEntropy κ) * (s : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := sixUnions_matchingCount_fixedSupports
  refine ⟨C, hC, ?_⟩
  intro s δ κ hδ hκ hκone V V₀ o hN hr
  have hc := Nat.card_le_card_of_injective _
    (sixUnionPatternFiberCode_injective V V₀ o ⌊κ * s⌋₊)
  obtain ⟨hbin, hexp⟩ := hb s δ κ hδ hκ hκone V V₀ o hN hr
  have hcR : (Nat.card (SixUnionPatternFiber V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
      Nat.card (SixUnionFixedSupportMatchings V V₀ o ⌊κ * s⌋₊) := by exact_mod_cast hc
  exact ⟨hc.trans hbin, hcR.trans hexp⟩

end TiltedIsing.Impl.Lozenge

/-!
## `lem:class-unions#matching-count` (fixed-support fiber)

Lean statement verbatim:

```lean
theorem sixUnions_matchingCount :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (δ κ : ℝ), 0 ≤ δ → 0 ≤ κ → κ ≤ 1 →
      ∀ (V : Fin 6 → Finset HexVertex) (V₀ : Finset HexVertex) (o : Fin 6 → Fin 3),
        (∑ i, blackVertexCount (V i)) ≤ 6 * s →
        (blackVertexCount V₀ : ℝ) ≤ δ * s →
        Nat.card (SixUnionPatternFiber V V₀ o ⌊κ * s⌋₊) ≤
          3 ^ blackVertexCount V₀ *
            (∑ j ∈ Finset.range (⌊κ * s⌋₊ + 1), (6 * s).choose j) ∧
        (Nat.card (SixUnionPatternFiber V V₀ o ⌊κ * s⌋₊) : ℝ) ≤
          Real.exp (C * (δ + sixUnionEntropy κ) * (s : ℝ))
```

- Absolute constant: `∃ C : ℝ, 0 < C` precedes all size and support data; proof uses C = 10.
- Size and parameters: `s : ℕ`, `δ κ : ℝ`; `0 ≤ δ`, `0 ≤ κ`, `κ ≤ 1`.
- Fixed six class supports: `V : Fin 6 → Finset HexVertex`; remainder: `V₀`.
- Fixed class orientations: `o : Fin 6 → Fin 3`.
- At most 6s candidate edges: `∑ i, blackVertexCount (V i) ≤ 6*s`.
- At most δs remainder tiles: `blackVertexCount V₀ ≤ δ*s`, one per black triangle.
- Common exceptional budget: `SixUnionPatternFiber ... ⌊κ*s⌋₊` requires the sum
  of orientation-edge counts across all six class matchings to be at most the cutoff.
- Actual objects: this fiber consists of finite unions of the unordered
  honeycomb lozenges, with prescribed class and remainder supports. The union is
  a partial matching; this imposes agreement on overlaps, as in §3.1.2 [`sec:fattening`].
- Determination: `sixUnionPatternFiberCode_reconstruct` recovers that actual union
  from the class and remainder matching code. `sixUnionPatternFiberCode_injective`
  makes the count valid even when a union has multiple class decompositions.
- Transfer from geometric patches: `sixUnionGeometricPatternMatching_reconstruct`
  recovers every geometric patch in a full-plane tiling as its unordered lozenges;
  `sixUnionUnorderedPattern_support` and `sixUnionUnorderedPattern_card` preserve
  elementary-triangle supports and tile counts, including reversed endpoint pairs.
- Exact binomial bound: first conclusion, with remainder exponent `blackVertexCount V₀`.
- Entropy bound: second conclusion, using `sixUnionEntropy κ = κ*log(exp 1/κ)`;
  `sixUnionEntropy_zero` implements the zero convention.
- The combination with the translation-orbit support count in §3.1.2 [`sec:fattening`]
  belongs to Lemma 3.5 [`lem:class-unions`]; this declaration alone does not claim that final bound.

```text
'TiltedIsing.Impl.Lozenge.sixUnions_matchingCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.sixUnionPatternFiberCode_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'TiltedIsing.Impl.Lozenge.sixUnionPatternFiberCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In particular,
the full graph node also mentions the final support-count assembly; that clause
is not claimed by this fixed-support theorem.
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesOrderedSupport
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Counting ordered presentations of a support

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An n-element occurrence support has
exactly n! injective ordered presentations. The statement is an identity
of extended nonnegative sums and hence needs no summability assumption.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable {X : Type*}

/-- The occurrence support of an injective ordered tuple. -/
@[expose] noncomputable def initialEndpoint_embeddingSupport {n : ℕ}
    (v : Fin n ↪ X) : Finset X := Finset.univ.image v

/-- The fiber of the support map is exactly the space of enumerations
of that support. This retains all ordering multiplicities. -/
@[expose] noncomputable def initialEndpoint_supportFiberEquiv (n : ℕ) (S : Finset X) :
    {v : Fin n ↪ X // initialEndpoint_embeddingSupport v = S} ≃ (Fin n ≃ S) where
  toFun v := Equiv.ofBijective
    (fun i => (⟨v.val i, by
      have hi : v.val i ∈ initialEndpoint_embeddingSupport v.val :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa only [v.property] using hi⟩ : S))
    ⟨fun _ _ h => v.val.injective (congrArg Subtype.val h), by
      intro x
      have hx : x.val ∈ initialEndpoint_embeddingSupport v.val := by rw [v.property]; exact x.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, by
    ext x
    simp only [initialEndpoint_embeddingSupport, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩⟩
  left_inv v := by apply Subtype.ext; ext i; rfl
  right_inv e := by ext i; rfl

/-- Exact all-ordering multiplicity in the positive support sum. In
particular no additional sum over supports is introduced by ordering. -/
theorem initialEndpoint_embedding_tsum (n : ℕ) (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin n ↪ X, B (initialEndpoint_embeddingSupport v)) =
      (Nat.factorial n : ℝ≥0∞) * ∑' S : Finset X, if S.card = n then B S else 0 := by
  rw [← ENNReal.tsum_fiberwise (fun v : Fin n ↪ X => B (initialEndpoint_embeddingSupport v))
    initialEndpoint_embeddingSupport, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro S
  change (∑' v : {v : Fin n ↪ X // initialEndpoint_embeddingSupport v = S},
    B (initialEndpoint_embeddingSupport v.val)) = _
  have hB (v : {v : Fin n ↪ X // initialEndpoint_embeddingSupport v = S}) :
      B (initialEndpoint_embeddingSupport v.val) = B S := congrArg B v.property
  simp_rw [hB]
  rw [← (initialEndpoint_supportFiberEquiv n S).symm.tsum_eq (fun _ => B S)]
  by_cases hS : S.card = n
  · have e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
    simp only [if_pos hS]
    have hc : Fintype.card (Fin n ≃ S) = Nat.factorial n := by
      simpa using Fintype.card_equiv e
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  · have hi : IsEmpty (Fin n ≃ S) := ⟨fun e => hS (by simpa using (Fintype.card_congr e).symm)⟩
    simp [hS]

/-- A fixed-root ordered sum is bounded by the support sum with its
ordering multiplicity. The possible extra factor n after division by
`(n-1)!` is polynomial and can be paid by the fixed degree reserve. -/
theorem initialEndpoint_rootedEmbedding_tsum_le (k : ℕ) (root : X)
    (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin (k + 1) ↪ X,
      if v 0 = root then B (initialEndpoint_embeddingSupport v) else 0) ≤
      (Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset X, if S.card = k + 1 ∧ root ∈ S then B S else 0 := by
  calc
    _ ≤ ∑' v : Fin (k + 1) ↪ X,
        if root ∈ initialEndpoint_embeddingSupport v then
          B (initialEndpoint_embeddingSupport v) else 0 := by
      apply ENNReal.tsum_le_tsum
      intro v
      by_cases hv : v 0 = root
      · have hr : root ∈ initialEndpoint_embeddingSupport v := by
          exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hv⟩
        simp only [hv, hr, ite_true, le_refl]
      · simp only [hv, ite_false, zero_le]
    _ = _ := by
      rw [initialEndpoint_embedding_tsum (k + 1) (fun S => if root ∈ S then B S else 0)]
      congr 1
      apply tsum_congr
      intro S
      split_ifs <;> simp_all

/-- Injective tuples as embeddings; this conversion preserves every
actual ordered coordinate and does not quotient its permutations. -/
@[expose] def initialEndpoint_injectiveTupleEquiv (n : ℕ) (X : Type*) :
    {v : Fin n → X // Function.Injective v} ≃ (Fin n ↪ X) where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v, v.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The all-function sum with the actual exterior repetition test is
exactly the support sum with n! orderings. -/
theorem initialEndpoint_injectiveTuple_tsum (n : ℕ) (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin n → X, if Function.Injective v then B (Finset.univ.image v) else 0) =
      (Nat.factorial n : ℝ≥0∞) * ∑' S : Finset X, if S.card = n then B S else 0 := by
  calc
    _ = ∑' v : ↑{v : Fin n → X | Function.Injective v}, B (Finset.univ.image v.val) := by
      have h := (tsum_subtype {v : Fin n → X | Function.Injective v}
        (fun v => B (Finset.univ.image v))).symm
      calc
        _ = ∑' v : Fin n → X, ({v : Fin n → X | Function.Injective v}).indicator
            (fun v => B (Finset.univ.image v)) v := by
          apply tsum_congr
          intro v
          by_cases hv : Function.Injective v <;> simp [Set.indicator_apply, hv]
        _ = _ := h
    _ = ∑' v : {v : Fin n → X // Function.Injective v}, B (Finset.univ.image v.val) := by
      apply tsum_congr
      intro v
      congr 1
    _ = ∑' v : Fin n ↪ X, B (initialEndpoint_embeddingSupport v) := by
      exact (initialEndpoint_injectiveTupleEquiv n X).tsum_eq
        (fun v : Fin n ↪ X => B (initialEndpoint_embeddingSupport v))
    _ = _ := initialEndpoint_embedding_tsum n B

end TiltedIsing.Impl.RG

/-!
## Statement — internal SupportCounting helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_embedding_tsum (n : ℕ) (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin n ↪ X, B (initialEndpoint_embeddingSupport v)) =
      (Nat.factorial n : ℝ≥0∞) * ∑' S : Finset X, if S.card = n then B S else 0

theorem initialEndpoint_rootedEmbedding_tsum_le (k : ℕ) (root : X)
    (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin (k + 1) ↪ X,
      if v 0 = root then B (initialEndpoint_embeddingSupport v) else 0) ≤
      (Nat.factorial (k + 1) : ℝ≥0∞) *
        ∑' S : Finset X, if S.card = k + 1 ∧ root ∈ S then B S else 0

theorem initialEndpoint_injectiveTuple_tsum (n : ℕ) (B : Finset X → ℝ≥0∞) :
    (∑' v : Fin n → X, if Function.Injective v then B (Finset.univ.image v) else 0) =
      (Nat.factorial n : ℝ≥0∞) * ∑' S : Finset X, if S.card = n then B S else 0
```

- Ambient `X : Type*` is arbitrary.
- B is any extended nonnegative support weight; no convergence premise is imposed.
- All injective ordered presentations and their n! multiplicity are retained.
- Root conditions are kept explicitly; no range-dependent multiplicity is introduced.
-/

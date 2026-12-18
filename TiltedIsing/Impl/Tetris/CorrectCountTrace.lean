-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountWords

/-! # Realizable corner orders are counter traces

The increasing rank list records the preceding dots. Their parities determine the entire
arrow block (§2.2 [`sec:enumeration`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The dot counters after reading a list of weak-order blocks. -/
noncomputable def prefixDots (p : List (Finset DecoratedLetter)) (i : Fin 4) : ℕ :=
  p.countP (fun b => .dot i ∈ b)

/-- A strictly increasing rank prefix consists exactly of ranks below its next element. -/
theorem mem_rankPrefix_iff (R : Finset ℤ) (P Q : List ℤ) (r t : ℤ)
    (h : R.sort (· ≤ ·) = P ++ r :: Q) :
    t ∈ P ↔ t ∈ R ∧ t < r := by
  have hlt := R.sortedLT_sort.pairwise
  rw [h, List.pairwise_append, List.pairwise_cons] at hlt
  constructor
  · intro ht
    exact ⟨by rw [← Finset.mem_sort (· ≤ ·), h]; simp [ht],
      hlt.2.2 t ht r (by simp)⟩
  · rintro ⟨ht, htr⟩
    have hmem : t ∈ P ++ r :: Q := by rw [← h]; simpa using ht
    rcases List.mem_append.mp hmem with ht | ht
    · exact ht
    · rcases List.mem_cons.mp ht with he | ht
      · omega
      · have := hlt.2.1.1 t ht
        omega

/-- The preceding dot ranks at an arrow level are exactly the column's dot-prefix set. -/
theorem prefixDots_at_arrow (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (P Q : List ℤ) (z : ℤ)
    (h : (decoratedCornerRanks σ hσ v).sort (· ≤ ·) = P ++ (2 * z + 1) :: Q)
    (i : Fin 4) :
    prefixDots (P.map (decoratedBlockAt σ hσ v)) i =
      dotPrefixCount σ (cornerSquare v i) z := by
  classical
  let S := ((dotLevels_finite (hσ.1 (cornerSquare v i))).toFinset).filter (· < z)
  have hP : P.Nodup := by
    have hn := Finset.sort_nodup (decoratedCornerRanks σ hσ v) (· ≤ ·)
    rw [h, List.nodup_append] at hn
    exact hn.1
  have hset : P.toFinset.filter (fun r => .dot i ∈ decoratedBlockAt σ hσ v r) =
      S.image (fun t => 2 * (t + 1)) := by
    ext r
    simp only [Finset.mem_filter, List.mem_toFinset,
      mem_rankPrefix_iff _ _ _ _ _ h, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hr⟩, hd⟩
      obtain ⟨t, ht, htr⟩ := (mem_decoratedBlockAt_iff σ hσ v (.dot i) r).mp hd
      refine ⟨t, ?_, htr⟩
      have ht' : t ∈ dotLevels σ (cornerSquare v i) := ht
      have he : 2 * (t + 1) = r := htr
      simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨ht', by omega⟩
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ dotLevels σ (cornerSquare v i) ∧ t < z := by
        simpa only [S, Finset.mem_filter, Set.Finite.mem_toFinset] using ht
      have hd : .dot i ∈ decoratedBlockAt σ hσ v (2 * (t + 1)) :=
        (mem_decoratedBlockAt_iff σ hσ v (.dot i) _).mpr ⟨t, ht'.1, rfl⟩
      refine ⟨⟨?_, by omega⟩, hd⟩
      exact (mem_decoratedCornerRanks_iff σ hσ v _).mpr ⟨.dot i, t, ht'.1, rfl⟩
  have hcard := hP.card_eq_countP (P := fun r => .dot i ∈ decoratedBlockAt σ hσ v r)
  unfold prefixDots
  rw [List.countP_map]
  change P.countP (fun r => decide (.dot i ∈ decoratedBlockAt σ hσ v r)) = _
  have hinj : Function.Injective (fun t : ℤ => 2 * (t + 1)) := by
    intro a b he
    change 2 * (a + 1) = 2 * (b + 1) at he
    omega
  rw [← hcard, hset, Finset.card_image_of_injective S hinj]
  have hS : (S : Set ℤ) = {t ∈ dotLevels σ (cornerSquare v i) | t < z} := by
    ext t
    simp [S]
  rw [dotPrefixCount, ← hS, Set.ncard_coe_finset]

/-- Every arrow block of a realizable order is prescribed by the preceding dots. -/
theorem arrowBlock_of_order_prefix (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) (p s : List (Finset DecoratedLetter)) (b : Finset DecoratedLetter)
    (hl : decoratedCornerOrder σ hσ v = p ++ b :: s) (hd : blockDots b = ∅) :
    b = arrowBlockFromDotPrefix (prefixDots p) := by
  classical
  obtain ⟨P, R, hranks, hP, hR⟩ := List.map_eq_append_iff.mp hl
  obtain ⟨r, Q, hrQ, hb, _⟩ := List.map_eq_cons_iff.mp hR
  subst R
  have hr : r ∈ decoratedCornerRanks σ hσ v := by
    rw [← Finset.mem_sort (· ≤ ·), hranks]
    simp
  obtain ⟨a, z, hz, haz⟩ := (mem_decoratedCornerRanks_iff σ hσ v r).mp hr
  cases a with
  | dot i =>
      have hmem : .dot i ∈ b := by
        rw [← hb]
        exact (mem_decoratedBlockAt_iff σ hσ v (.dot i) r).mpr ⟨z, hz, haz⟩
      have : i ∈ blockDots b := by simp [blockDots, hmem]
      simpa [hd] using this
  | arrow i backward =>
      have hrz : r = 2 * z + 1 := haz.symm
      subst r
      simp only [decoratedRank] at hb hranks
      rw [← hb, decoratedArrowBlock_eq_from_dotPrefix]
      congr 1
      funext j
      rw [← prefixDots_at_arrow σ hσ v P Q z hranks, hP]

/-- A homogeneous valid block containing dots is exactly its dot subset. -/
theorem block_eq_image_blockDots {b : Finset DecoratedLetter}
    (hb : DecoratedBlockValid b) (hd : (blockDots b).Nonempty) :
    b = (blockDots b).image DecoratedLetter.dot := by
  classical
  obtain ⟨i, hi⟩ := hd
  have hi' : .dot i ∈ b := (Finset.mem_filter.mp hi).2
  ext a
  constructor
  · intro ha
    have ht := hb.2 (.dot i) hi' a ha
    cases a with
    | dot j => exact Finset.mem_image.mpr ⟨j, by simp [blockDots, ha], rfl⟩
    | arrow j d => exact ht.elim
  · intro ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hj).2

/-- Prefix conditions give a counter trace. This separates list bookkeeping from geometry. -/
theorem cornerTrace_of_prefix (l : List (Finset DecoratedLetter)) (c : Fin 4 → ℕ)
    (hvalid : ∀ b ∈ l, DecoratedBlockValid b)
    (hfinal : arrowBlockFromDotPrefix (fun i => c i + prefixDots l i) = ∅)
    (harrow : ∀ p b s, l = p ++ b :: s → blockDots b = ∅ →
      b = arrowBlockFromDotPrefix (fun i => c i + prefixDots p i)) :
    CornerTrace c l := by
  classical
  induction l generalizing c with
  | nil => simpa [CornerTrace, prefixDots] using hfinal
  | cons b l ih =>
      have hb := hvalid b (by simp)
      have hvl : ∀ a ∈ l, DecoratedBlockValid a := fun a ha => hvalid a (by simp [ha])
      by_cases hd : (blockDots b).Nonempty
      · have he := block_eq_image_blockDots hb hd
        have hcounter (p : List (Finset DecoratedLetter)) :
            (fun i => crossBlock c (blockDots b) i + prefixDots p i) =
              (fun i => c i + prefixDots (b :: p) i) := by
          funext i
          simp [crossBlock, prefixDots, blockDots, List.countP_cons, Nat.add_assoc, Nat.add_comm]
        left
        refine ⟨blockDots b, hd, he, ih _ hvl ?_ ?_⟩
        · rw [hcounter]
          exact hfinal
        · intro p a s hs hda
          rw [hcounter]
          exact harrow (b :: p) a s (by simp [hs]) hda
      · have hd' : blockDots b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hd
        have hcounter (p : List (Finset DecoratedLetter)) :
            (fun i => c i + prefixDots (b :: p) i) =
              (fun i => c i + prefixDots p i) := by
          have hn (i : Fin 4) : .dot i ∉ b := by
            intro hi
            have : i ∈ blockDots b := by simp [blockDots, hi]
            simpa [hd'] using this
          funext i
          simp [prefixDots, hn]
        right
        refine ⟨?_, hb.1, ih c hvl ?_ ?_⟩
        · simpa [prefixDots] using harrow [] b l rfl hd'
        · rw [hcounter] at hfinal
          exact hfinal
        · intro p a s hs hda
          have hh := harrow (b :: p) a s (by simp [hs]) hda
          rwa [hcounter] at hh

/-- All realizable corner orders are traces of the four column-spin counters. -/
theorem decoratedCornerOrder_trace (σ : Cube → Bool) (hσ : AdmissibleOneStep σ)
    (v : Square) : CornerTrace (fun _ => 0) (decoratedCornerOrder σ hσ v) := by
  classical
  have hv := decoratedCornerOrder_valid σ hσ v
  apply cornerTrace_of_prefix _ _ hv.1
  · have hp (i : Fin 4) :
        Nat.bodd (prefixDots (decoratedCornerOrder σ hσ v) i) = true := by
      have hc := hv.2 (.dot i)
      change prefixDots (decoratedCornerOrder σ hσ v) i = dots σ (cornerSquare v i) at hc
      rw [hc]
      obtain ⟨k, hk⟩ := dots_odd σ hσ (cornerSquare v i)
      rw [hk]
      simp [Nat.bodd_add, Nat.bodd_mul, Nat.bodd_two]
    ext a
    cases a with
    | dot i => simp [arrowBlockFromDotPrefix]
    | arrow i d => cases d <;> simp [arrowBlockFromDotPrefix, hp]
  · intro p b s hl hd
    simpa only [Nat.zero_add] using arrowBlock_of_order_prefix σ hσ v p s b hl hd

end TiltedIsing.Impl.Tetris
end

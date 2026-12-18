-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountCorner

/-! # Finite words for the corner count

An arrow block is represented by `none`; a dot is represented by its column label and
one bit indicating the end of its tied block (§2.2 [`sec:enumeration`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A dot label with its end-of-tie bit, or one arrow block. -/
abbrev CornerWordToken := Option (Fin 4 × Bool)

/-- All words of length `n` with precisely `d` dot tokens. -/
def cornerWords : ℕ → ℕ → Finset (List CornerWordToken)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (cornerWords n 0).image (none :: ·)
  | n + 1, d + 1 =>
      (cornerWords n (d + 1)).image (none :: ·) ∪
        ((Finset.univ : Finset (Fin 4 × Bool)).product (cornerWords n d)).image
          (fun p => some p.1 :: p.2)

/-- Membership in the finite word carrier has the intended length and dot count. -/
theorem mem_cornerWords (n d : ℕ) (w : List CornerWordToken) :
    w ∈ cornerWords n d ↔ w.length = n ∧ w.countP Option.isSome = d := by
  induction n generalizing d w with
  | zero =>
      cases d <;> cases w <;> simp [cornerWords]
  | succ n ih =>
      cases w with
      | nil => cases d <;> simp [cornerWords]
      | cons t w =>
          cases t with
          | none => cases d <;> simp [cornerWords, ih] <;> omega
          | some x =>
              cases d <;> simp [cornerWords, ih] <;> omega

/-- Choosing the dot positions and their eight labels bounds the word carrier. -/
theorem cornerWords_card_le (n d : ℕ) :
    (cornerWords n d).card ≤ 8 ^ d * Nat.choose n d := by
  induction n generalizing d with
  | zero => cases d <;> simp [cornerWords]
  | succ n ih =>
      cases d with
      | zero =>
          simpa [cornerWords] using
            (Finset.card_image_le (s := cornerWords n 0) (f := (none :: ·))).trans (ih 0)
      | succ d =>
          calc
            _ ≤ (cornerWords n (d + 1)).card +
                ((Finset.univ : Finset (Fin 4 × Bool)).product (cornerWords n d)).card :=
              (Finset.card_union_le _ _).trans
                (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
            _ ≤ 8 ^ (d + 1) * Nat.choose n (d + 1) +
                8 * (8 ^ d * Nat.choose n d) := by
              have hc : ((Finset.univ : Finset (Fin 4 × Bool)).product
                  (cornerWords n d)).card = 8 * (cornerWords n d).card := by
                rw [Finset.product_eq_sprod, Finset.card_product]
                rfl
              rw [hc]
              exact Nat.add_le_add (ih _) (Nat.mul_le_mul_left 8 (ih _))
            _ = _ := by rw [Nat.choose_succ_succ, Nat.pow_succ]; ring

/-- A word of dots forming one tied block. Only its last token closes the block. -/
def tiedDotTokens : List (Fin 4) → List CornerWordToken
  | [] => []
  | [i] => [some (i, true)]
  | i :: j :: is => some (i, false) :: tiedDotTokens (j :: is)

/-- A tied block uses one token per dot. -/
theorem tiedDotTokens_length (is : List (Fin 4)) :
    (tiedDotTokens is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => cases is <;> simp_all [tiedDotTokens]

/-- All tokens in a tied dot block are dot tokens. -/
theorem tiedDotTokens_count (is : List (Fin 4)) :
    (tiedDotTokens is).countP Option.isSome = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => cases is <;> simp_all [tiedDotTokens]

/-- Counts after crossing a dot on square `i`. -/
def crossDot (c : Fin 4 → ℕ) (i : Fin 4) : Fin 4 → ℕ :=
  fun j => c j + if j = i then 1 else 0

/-- Recover blocks from a dot/arrow word. The current spins determine every arrow block;
the tie bit determines when to emit the accumulated dots. Empty arrow blocks are ignored. -/
noncomputable def decodeCornerWord (c : Fin 4 → ℕ) (pending : Finset DecoratedLetter) :
    List CornerWordToken → List (Finset DecoratedLetter)
  | [] => []
  | none :: w =>
      let b := arrowBlockFromDotPrefix c
      if b = ∅ then decodeCornerWord c pending w
      else b :: decodeCornerWord c pending w
  | some (i, close) :: w =>
      let p := insert (.dot i) pending
      if close then p :: decodeCornerWord (crossDot c i) ∅ w
      else decodeCornerWord (crossDot c i) p w

/-- Cross all dots of a tied block. -/
def crossDots (c : Fin 4 → ℕ) (is : List (Fin 4)) : Fin 4 → ℕ :=
  is.foldl crossDot c

/-- Decoding a complete tied dot block emits exactly that block. -/
theorem decodeCornerWord_tied (is : List (Fin 4)) (hne : is ≠ [])
    (c : Fin 4 → ℕ) (p : Finset DecoratedLetter) (w : List CornerWordToken) :
    decodeCornerWord c p (tiedDotTokens is ++ w) =
      (p ∪ is.toFinset.image DecoratedLetter.dot) ::
        decodeCornerWord (crossDots c is) ∅ w := by
  induction is generalizing c p with
  | nil => exact (hne rfl).elim
  | cons i is ih =>
      cases is with
      | nil => simp [tiedDotTokens, decodeCornerWord, crossDots, Finset.union_comm]
      | cons j js =>
          simp only [tiedDotTokens, List.cons_append, decodeCornerWord, Bool.false_eq_true,
            ↓reduceIte]
          rw [ih (by simp)]
          congr 1
          ext a
          simp [Finset.mem_union, or_assoc, or_left_comm, or_comm]

/-- Dot counters increase by the occurrences of each label. -/
theorem crossDots_apply (c : Fin 4 → ℕ) (is : List (Fin 4)) (i : Fin 4) :
    crossDots c is i = c i + is.count i := by
  induction is generalizing c with
  | nil => simp [crossDots]
  | cons j js ih =>
      change crossDots (crossDot c j) js i = _
      rw [ih]
      by_cases h : i = j
      · subst j; simp [crossDot, List.count_cons, Nat.add_assoc, Nat.add_comm]
      · simp [crossDot, List.count_cons, h, Ne.symm h, Nat.add_assoc]

/-- The dot subset of a weak-order block. -/
def blockDots (b : Finset DecoratedLetter) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => .dot i ∈ b)

/-- The counter update associated with a tied dot block. -/
def crossBlock (c : Fin 4 → ℕ) (s : Finset (Fin 4)) : Fin 4 → ℕ :=
  fun i => c i + if i ∈ s then 1 else 0

/-- Sorting a dot block and crossing its dots gives the block counter update. -/
theorem crossDots_sort (c : Fin 4 → ℕ) (s : Finset (Fin 4)) :
    crossDots c (s.sort (· ≤ ·)) = crossBlock c s := by
  funext i
  rw [crossDots_apply]
  simp [crossBlock, (Finset.sort_nodup s (· ≤ ·)).count]

/-- A block's token representation. -/
noncomputable def cornerBlockTokens (b : Finset DecoratedLetter) : List CornerWordToken :=
  if blockDots b = ∅ then [none]
  else tiedDotTokens ((blockDots b).sort (· ≤ ·))

/-- Concatenate the encodings of all weak-order blocks. -/
noncomputable def cornerTokens (l : List (Finset DecoratedLetter)) : List CornerWordToken :=
  l.flatMap cornerBlockTokens

/-- A local trace follows the spin counters: dots update them; arrows are forced by them.
The terminal counters carry no arrow. -/
def CornerTrace (c : Fin 4 → ℕ) : List (Finset DecoratedLetter) → Prop
  | [] => arrowBlockFromDotPrefix c = ∅
  | b :: l =>
      (∃ s : Finset (Fin 4), s.Nonempty ∧ b = s.image DecoratedLetter.dot ∧
        CornerTrace (crossBlock c s) l) ∨
      (b = arrowBlockFromDotPrefix c ∧ b.Nonempty ∧ CornerTrace c l)

/-- Padding by empty terminal arrow slots changes no decoded order. -/
theorem decodeCornerWord_padding (c : Fin 4 → ℕ)
    (hc : arrowBlockFromDotPrefix c = ∅) (k : ℕ) :
    decodeCornerWord c ∅ (List.replicate k none) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, decodeCornerWord, hc, ih]

/-- The word encoding recovers every trace, even after adding unused terminal arrow slots. -/
theorem decodeCornerWord_cornerTokens (l : List (Finset DecoratedLetter))
    (c : Fin 4 → ℕ) (hl : CornerTrace c l) (k : ℕ) :
    decodeCornerWord c ∅ (cornerTokens l ++ List.replicate k none) = l := by
  induction l generalizing c with
  | nil => exact decodeCornerWord_padding c hl k
  | cons b l ih =>
      rcases hl with ⟨s, hs, rfl, hl⟩ | ⟨rfl, hb, hl⟩
      · have hdot : blockDots (s.image DecoratedLetter.dot) = s := by
          ext i
          simp [blockDots]
        have hsort : s.sort (· ≤ ·) ≠ [] := by
          intro he
          have := congrArg List.length he
          simp only [Finset.length_sort, List.length_nil] at this
          exact hs.ne_empty (Finset.card_eq_zero.mp this)
        simp only [cornerTokens, List.flatMap_cons, List.append_assoc,
          cornerBlockTokens, hdot, hs.ne_empty, ↓reduceIte]
        rw [decodeCornerWord_tied _ hsort, crossDots_sort]
        have hi := ih _ hl
        simp only [cornerTokens] at hi
        rw [hi]
        simp
      · have hdot : blockDots (arrowBlockFromDotPrefix c) = ∅ := by
          ext i
          simp [blockDots, arrowBlockFromDotPrefix]
        simp only [cornerTokens, List.flatMap_cons, List.append_assoc,
          cornerBlockTokens, hdot, ↓reduceIte, List.singleton_append, decodeCornerWord,
          hb.ne_empty, ↓reduceIte]
        have hi := ih _ hl
        simp only [cornerTokens] at hi
        simpa only [List.cons_append, decodeCornerWord, hb.ne_empty, ↓reduceIte] using
          congrArg (List.cons (arrowBlockFromDotPrefix c)) hi

/-- Total occurrences of one local letter in a list of tied blocks. -/
noncomputable def cornerLetterCount (l : List (Finset DecoratedLetter))
    (a : DecoratedLetter) : ℕ := l.countP (fun b => a ∈ b)

/-- The token representation uses exactly the local dot total. -/
theorem cornerTokens_count (l : List (Finset DecoratedLetter)) :
    (cornerTokens l).countP Option.isSome =
      ∑ i : Fin 4, cornerLetterCount l (.dot i) := by
  classical
  induction l with
  | nil => simp [cornerTokens, cornerLetterCount]
  | cons b l ih =>
      have hb : (cornerBlockTokens b).countP Option.isSome = (blockDots b).card := by
        by_cases h : blockDots b = ∅
        · simp [cornerBlockTokens, h]
        · simp [cornerBlockTokens, h, tiedDotTokens_count]
      simp only [cornerTokens, List.flatMap_cons, List.countP_append] at ih ⊢
      rw [hb, ih]
      have hcard : (blockDots b).card =
          ∑ i : Fin 4, if .dot i ∈ b then 1 else 0 := by
        simp only [blockDots, Finset.card_filter]
      rw [hcard]
      simp [cornerLetterCount, List.countP_cons, Finset.sum_add_distrib, Nat.add_comm]

/-- A block's token length never exceeds its number of letters. -/
theorem cornerBlockTokens_length_le (b : Finset DecoratedLetter) (hb : b.Nonempty) :
    (cornerBlockTokens b).length ≤ b.card := by
  classical
  by_cases h : blockDots b = ∅
  · simpa [cornerBlockTokens, h] using hb.card_pos
  · simp only [cornerBlockTokens, h, ↓reduceIte, tiedDotTokens_length, Finset.length_sort]
    have hs : (blockDots b).image DecoratedLetter.dot ⊆ b := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
    have hinj : Function.Injective DecoratedLetter.dot := by intro i j h; cases h; rfl
    have hc := Finset.card_le_card hs
    rwa [Finset.card_image_of_injective _ hinj] at hc

/-- The length of the full token representation is bounded by the total letter count. -/
theorem cornerTokens_length_le (l : List (Finset DecoratedLetter))
    (hl : ∀ b ∈ l, b.Nonempty) :
    (cornerTokens l).length ≤ ∑ a : DecoratedLetter, cornerLetterCount l a := by
  classical
  induction l with
  | nil => simp [cornerTokens, cornerLetterCount]
  | cons b l ih =>
      have hbl : b.card = ∑ a : DecoratedLetter, if a ∈ b then 1 else 0 := by
        simp [← Finset.card_filter]
      calc
        _ = (cornerBlockTokens b).length + (cornerTokens l).length := by
          simp [cornerTokens]
        _ ≤ b.card + ∑ a : DecoratedLetter, cornerLetterCount l a :=
          Nat.add_le_add (cornerBlockTokens_length_le b (hl b (by simp)))
            (ih (fun a ha => hl a (by simp [ha])))
        _ = _ := by
          rw [hbl]
          simp [cornerLetterCount, List.countP_cons, Finset.sum_add_distrib, Nat.add_comm]

/-- Sum the twelve local multiplicities by dot and directed-arrow kind. -/
theorem sum_decoratedLetters (f : DecoratedLetter → ℕ) :
    (∑ a : DecoratedLetter, f a) =
      (∑ i : Fin 4, f (.dot i)) +
      ∑ i : Fin 4, (f (.arrow i false) + f (.arrow i true)) := by
  classical
  have hu : (Finset.univ : Finset DecoratedLetter) =
      {.dot 0, .dot 1, .dot 2, .dot 3,
       .arrow 0 false, .arrow 0 true, .arrow 1 false, .arrow 1 true,
       .arrow 2 false, .arrow 2 true, .arrow 3 false, .arrow 3 true} := by decide
  rw [hu]
  simp [Fin.sum_univ_succ]
  omega

/-- Add unused arrow tokens to reach a common finite length. -/
noncomputable def paddedCornerTokens (n : ℕ) (l : List (Finset DecoratedLetter)) :
    List CornerWordToken :=
  cornerTokens l ++ List.replicate (n - (cornerTokens l).length) none

/-- Padding retains the dot count and gives the prescribed length. -/
theorem paddedCornerTokens_mem (n d : ℕ) (l : List (Finset DecoratedLetter))
    (hlen : (cornerTokens l).length ≤ n)
    (hd : ∑ i : Fin 4, cornerLetterCount l (.dot i) = d) :
    paddedCornerTokens n l ∈ cornerWords n d := by
  rw [mem_cornerWords]
  constructor
  · simp [paddedCornerTokens, Nat.add_sub_of_le hlen]
  · simp [paddedCornerTokens, cornerTokens_count, hd]

/-- Padding is harmless for every counter trace. -/
theorem decodeCornerWord_padded (n : ℕ) (l : List (Finset DecoratedLetter))
    (hl : CornerTrace (fun _ => 0) l) :
    decodeCornerWord (fun _ => 0) ∅ (paddedCornerTokens n l) = l :=
  decodeCornerWord_cornerTokens l _ hl _

/-- The dot-word and gap-token encoding is injective on counter traces. -/
theorem paddedCornerTokens_injective (n : ℕ) :
    Set.InjOn (paddedCornerTokens n) {l | CornerTrace (fun _ => 0) l} := by
  intro l hl m hm he
  have h := congrArg (decodeCornerWord (fun _ => 0) ∅) he
  rwa [decodeCornerWord_padded n l hl, decodeCornerWord_padded n m hm] at h

end TiltedIsing.Impl.Tetris
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.CorrectCountTrace

/-! # Counting realizable corner orders

The finite dot-word/tie-bit encoding and forced arrow blocks prove the source corner
estimate (§2.2 [`sec:enumeration`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A realizable order with fixed multiplicities fits the common word carrier. -/
theorem realizableCornerOrder_word_mem (v : Square) (μ : DecoratedLetter → ℕ)
    (l : List (Finset DecoratedLetter)) (hl : l ∈ RealizableCornerOrders v μ) :
    paddedCornerTokens (cornerMultiplicityArrows μ + cornerMultiplicityDots μ) l ∈
      cornerWords (cornerMultiplicityArrows μ + cornerMultiplicityDots μ)
        (cornerMultiplicityDots μ) := by
  classical
  obtain ⟨σ, hσ, hμ, rfl⟩ := hl
  have hv := decoratedCornerOrder_valid σ hσ v
  have hc : cornerLetterCount (decoratedCornerOrder σ hσ v) = μ := by
    funext a
    exact (hv.2 a).trans (hμ a)
  apply paddedCornerTokens_mem
  · have hlen := cornerTokens_length_le (decoratedCornerOrder σ hσ v)
      (fun b hb => (hv.1 b hb).1)
    rw [hc, sum_decoratedLetters] at hlen
    simpa only [cornerMultiplicityDots, cornerMultiplicityArrows, Nat.add_comm] using hlen
  · rw [hc]
    rfl

/-- The padded dot-word encoding is injective on realizable corner orders. -/
theorem realizableCornerOrder_word_injective (v : Square) (μ : DecoratedLetter → ℕ) :
    Set.InjOn (paddedCornerTokens (cornerMultiplicityArrows μ + cornerMultiplicityDots μ))
      (RealizableCornerOrders v μ) := by
  intro l hl m hm he
  obtain ⟨σ, hσ, _, rfl⟩ := hl
  obtain ⟨τ, hτ, _, rfl⟩ := hm
  exact paddedCornerTokens_injective _ (decoratedCornerOrder_trace σ hσ v)
    (decoratedCornerOrder_trace τ hτ v) he

/-- Reindex finite dot-word codes in the stars-and-bars carrier. Runs of `none` are
arrow-gap lengths; the padded terminal run is unused-arrow slack. This finite reindexing
uses the already proved word count and does not assume the corner estimate. -/
noncomputable def cornerWordsToOrderCode (d a : ℕ) :
    ↥(cornerWords (a + d) d) ↪ CornerOrderCode d a := by
  classical
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe, cornerOrderCode_card]
  exact cornerWords_card_le _ _

/-- An injection of realizable weak orders into `CornerOrderCode`: first read the dot word,
tie bits, and arrow-gap runs, then reindex that finite carrier. -/
noncomputable def realizableCornerOrderCode (v : Square) (μ : DecoratedLetter → ℕ) :
    RealizableCornerOrders v μ ↪
      CornerOrderCode (cornerMultiplicityDots μ) (cornerMultiplicityArrows μ) := by
  classical
  let word : RealizableCornerOrders v μ →
      ↥(cornerWords (cornerMultiplicityArrows μ + cornerMultiplicityDots μ)
        (cornerMultiplicityDots μ)) := fun l =>
    ⟨paddedCornerTokens (cornerMultiplicityArrows μ + cornerMultiplicityDots μ) l.1,
      realizableCornerOrder_word_mem v μ l.1 l.2⟩
  have hi : Function.Injective word := by
    intro l m he
    apply Subtype.ext
    exact realizableCornerOrder_word_injective v μ l.2 m.2 (congrArg Subtype.val he)
  exact (⟨word, hi⟩ : RealizableCornerOrders v μ ↪ _).trans
    (cornerWordsToOrderCode (cornerMultiplicityDots μ) (cornerMultiplicityArrows μ))

/-- eq. (2.7) [`eq:dot-first`]: for fixed dot-and-arrow multiplicities, at most
`8^d * choose (a+d) d` weak orders at the corner are realizable by admissible interfaces
(§2.2 [`sec:enumeration`]). -/
theorem dotFirst (v : Square) (multiplicity : DecoratedLetter → ℕ) :
    (RealizableCornerOrders v multiplicity).ncard ≤
      8 ^ cornerMultiplicityDots multiplicity * Nat.choose
        (cornerMultiplicityArrows multiplicity + cornerMultiplicityDots multiplicity)
        (cornerMultiplicityDots multiplicity) :=
  dotFirst_of_encoding v multiplicity (realizableCornerOrderCode v multiplicity)
    (realizableCornerOrderCode v multiplicity).injective

end TiltedIsing.Impl.Tetris
end

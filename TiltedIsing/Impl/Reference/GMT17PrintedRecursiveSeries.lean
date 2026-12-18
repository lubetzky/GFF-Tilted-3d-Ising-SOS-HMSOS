-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Absolute summation through the child-action operations of (6.58) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Assemble the coefficients of identical ordered words in an absolutely summable series. -/
noncomputable def sumWordCoefficients {I : Type*} (u : I → WordShape) (c : I → ℂ)
    (w : WordShape) : ℂ :=
  ∑' i : {i // u i = w}, c i.val

/-- Application of a linear word formula commutes with assembling the coefficients. -/
theorem hasSum_sumWordCoefficients_apply_of_summable_norm {I : Type*}
    (u : I → WordShape) (c : I → ℂ) (f : WordShape → ℂ)
    (h : Summable fun i => ‖c i * f (u i)‖) :
    HasSum (fun w => sumWordCoefficients u c w * f w) (∑' i, c i * f (u i)) := by
  have hs := h.of_norm.hasSum.tsum_fiberwise u
  refine hs.congr_fun fun w => ?_
  rw [sumWordCoefficients, ← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [show u i.val = w from i.property]

private theorem hasSum_fin_product {n : ℕ} {I : Fin n → Type}
    (c : ∀ i, I i → ℂ) (h : ∀ i, Summable fun k => ‖c i k‖) :
    HasSum (fun k : ∀ i, I i => ∏ i, c i (k i)) (∏ i, ∑' k, c i k) := by
  induction n with
  | zero =>
    let : Fintype (∀ i : Fin 0, I i) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    simp
  | succ n ih =>
    let f : I 0 → ℂ := c 0
    let g (k : ∀ i : Fin n, I i.succ) := ∏ i, c i.succ (k i)
    have htail : HasSum g (∏ i : Fin n, ∑' k, c i.succ k) :=
      ih (fun i => c i.succ) (fun i => h i.succ)
    have hf : Summable fun k => ‖f k‖ := h 0
    have hg : Summable fun k => ‖g k‖ := htail.summable.norm
    have hm := summable_mul_of_summable_norm (f := f) (g := g) hf hg
    have hprod := hf.of_norm.hasSum.mul htail hm
    refine (Fin.consEquiv I).hasSum_iff.mp ?_
    change HasSum (fun p : I 0 × (∀ i : Fin n, I i.succ) =>
      ∏ i, c i (Fin.cons p.1 p.2 i)) _
    simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, f, g] using hprod

private def wordTupleFiberEquiv {n : ℕ} {I : Fin n → Type}
    (u : ∀ i, I i → WordShape) (w : Fin n → WordShape) :
    {k : ∀ i, I i // (fun i => u i (k i)) = w} ≃ (∀ i, {k : I i // u i k = w i}) where
  toFun k i := ⟨k.val i, congrFun k.property i⟩
  invFun k := ⟨fun i => (k i).val, funext fun i => (k i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The multilinear formula acts on the assembled child coefficients. Absolute convergence
permits expanding it into the joint series over the child occurrences. -/
theorem hasSum_sumWordCoefficients_multilinear_of_summable_norm
    {n : ℕ} {I : Fin n → Type} (u : ∀ i, I i → WordShape) (c : ∀ i, I i → ℂ)
    (f : (Fin n → WordShape) → ℂ) (hc : ∀ i, Summable fun k => ‖c i k‖)
    (h : Summable fun k : ∀ i, I i => (‖(∏ i, c i (k i)) * f (fun i => u i (k i))‖)) :
    HasSum (fun w => (∏ i, sumWordCoefficients (u i) (c i) (w i)) * f w)
      (∑' k : ∀ i, I i, (∏ i, c i (k i)) * f (fun i => u i (k i))) := by
  let shape (k : ∀ i, I i) (i : Fin n) := u i (k i)
  apply (h.of_norm.hasSum.tsum_fiberwise shape).congr_fun
  intro w
  let e := wordTupleFiberEquiv u w
  have hp := hasSum_fin_product
    (fun i (k : {k : I i // u i k = w i}) => c i k.val) (fun i => (hc i).subtype _)
  have hf := (e.hasSum_iff.mpr hp).mul_right (f w)
  exact (hf.congr_fun fun k => by
    change (∏ i, c i (k.val i)) * f (shape k.val) = (∏ i, c i (k.val i)) * f w
    rw [show shape k.val = w from k.property]).tsum_eq.symm

/-- Coefficients of an anchored signed action in the ordered-word representation. -/
abbrev WordSeries := WordShape → ℂ

/-- The occurrences include the position in the finite list, so repeated terms
contribute with their full multiplicities. -/
abbrev PlacedWordOccurrence {P : Type*} (F : P → TreeWords) :=
  Σ p : P, Fin (F p).length

def placedOccurrenceWord {P : Type*} (F : P → TreeWords) (i : PlacedWordOccurrence F) :
    WeightedWord := (F i.1).get i.2

/-- The assembled action of a family of finite word polynomials at one anchor. -/
noncomputable def placedWordSeries {P : Type*} (F : P → TreeWords) : WordSeries :=
  sumWordCoefficients (wordShape ∘ placedOccurrenceWord F) (fun i => (placedOccurrenceWord F i).2.weight)

/-- Coordinate evaluation on a single word. -/
noncomputable def wordCoordinate (w u : WordShape) : ℂ := by
  classical
  exact if u = w then 1 else 0

/-- Apply the localized preparation of (6.58) to the summed child action. The localized
quadratic is absorbed in the dressed line. The local quartic enters separately as an
endpoint, and this operation keeps the rescaled remainder of the inherited tree. -/
noncomputable def prepareWordSeries (z : ℝ) (V : WordSeries) : WordSeries :=
  fun w => ∑' u, V u * prepareWordTest z (wordCoordinate w) u

/-- Apply the actual signed parent contraction to the prepared child actions. -/
noncomputable def contractWordSeries (j : ℕ) (z : ℝ) {s : ℕ}
    (V : Fin (s + 1) → WordSeries) : WordSeries :=
  fun w => ∑' u : Fin (s + 1) → WordShape,
    (∏ i, V i (u i)) * contractWordTest j z (wordCoordinate w) u

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAtoms

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope
import Mathlib.Tactic

/-! # Child expansions at complete centered marks

At a marked child, the child difference and the old/new sibling choices
are each expanded on their own occurrence. A line or entry mark takes
the new child at every occurrence. The covariance factor always uses the
complete centered fibre.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The child factor at an occurrence of an ordered Wick mark. -/
def item5MarkedChildFactor {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {h : ChannelIx a} (mark : Item5WickMark h) (K K' : Fin (r + 1) → ℂ)
    (k : Fin (r + 1)) : ℂ :=
  match mark with
  | .inl i => if k = i then K' k - K k else if k < i then K' k else K k
  | .inr _ => K' k

/-- The factor of a Wick mark left after the child coefficients are
removed. The matrices here already sum each signed displacement fibre. -/
noncomputable def item5WickMarkCovarianceFactor {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (mark : Item5WickMark h) : ℂ :=
  let c := h.2.val
  let line (G : Matrix (Fin q) (Fin q) ℂ) (i : Fin h.1.val.toList.length) :=
    G (jetKernelOneStepHistoryBlackEmbedding c i) (jetKernelOneStepHistoryWhiteEmbedding c i)
  let B := wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C u c
  let B' := wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C' u c
  match mark with
  | .inl _ => (∏ k, line C k) * B.det
  | .inr (.inl i) => item5ProductMark (line C) (line C') i * B.det
  | .inr (.inr (i, j)) => (∏ k, line C' k) * item5IntegratedEntry B B' i j

/-- A child mark factors without division, including when the changed
child or one of its siblings has zero coefficient. -/
theorem item5_wickMarkValue_eq_children_mul {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (u : h.1.val → ℝ)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (K K' : Fin (r + 1) → ℂ) (mark : Item5WickMark h) :
    item5WickMarkValue a h u C C' K K' mark =
      (∏ k, item5MarkedChildFactor mark K K' k) *
        item5WickMarkCovarianceFactor a h u C C' mark := by
  classical
  cases mark with
  | inl i =>
    have hprod : (∏ k, item5MarkedChildFactor (.inl i : Item5WickMark h) K K' k) =
        item5ProductMark K K' i := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [item5MarkedChildFactor, ite_true, item5ProductMark]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    rw [hprod]
    simp only [item5WickMarkValue, item5WickMarkCovarianceFactor, mul_assoc]
  | inr mark =>
    rcases mark with i | ⟨i, j⟩ <;>
      simp only [item5WickMarkValue, item5MarkedChildFactor, item5WickMarkCovarianceFactor, mul_assoc]

/-- Exact factorization of the complete centered atom through the
already grouped covariance and the chosen factors of its ordered children. -/
theorem item5_centeredAtom_eq_children_mul {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (mark : Item5WickMark h) :
    let child i := item5CenteredChild a mask (U i) i z
    let child' i := item5CenteredChild a mask (U' i) i z
    let C := item5CenteredCovariance g (fun i => (child i).1) z
    let C' := item5CenteredCovariance g' (fun i => (child' i).1) z
    let wick := (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u C C' mark) *
      (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    item5CenteredAtom a h mask g g' U U' z mark =
      (∏ k, item5MarkedChildFactor mark (fun i => (child i).2) (fun i => (child' i).2) k) * wick := by
  intro child child' C C' wick
  unfold item5CenteredAtom
  dsimp only
  simp_rw [item5_wickMarkValue_eq_children_mul]
  rw [integral_const_mul]
  dsimp only [wick, child, child', C, C']
  ring

/-- Finite reassembly after expanding every selected child on its own
address space. The incoming difference belongs to one child when the
mark is inherited. Every other factor keeps its own ordered occurrence. -/
theorem item5_centeredAtom_eq_sum_children_of_expansions {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) (mark : Item5WickMark h)
    {I : Fin (r + 1) → Type*} (S : ∀ i, Finset (I i)) (f : ∀ i, I i → ℂ)
    (hf : ∀ i, (∑ k ∈ S i, f i k) = item5MarkedChildFactor mark
      (fun k => (item5CenteredChild a mask (U k) k z).2)
      (fun k => (item5CenteredChild a mask (U' k) k z).2) i) :
    let child i := item5CenteredChild a mask (U i) i z
    let child' i := item5CenteredChild a mask (U' i) i z
    let C := item5CenteredCovariance g (fun i => (child i).1) z
    let C' := item5CenteredCovariance g' (fun i => (child' i).1) z
    let wick := (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
      (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u C C' mark) *
      (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
        (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    item5CenteredAtom a h mask g g' U U' z mark =
      ∑ v ∈ Fintype.piFinset S, (∏ i, f i (v i)) * wick := by
  classical
  intro child child' C C' wick
  rw [item5_centeredAtom_eq_children_mul, ← Finset.sum_mul, ← Finset.prod_univ_sum]
  simp only [hf, wick, child, child', C, C']

end TiltedIsing.Impl.RG.Packet3

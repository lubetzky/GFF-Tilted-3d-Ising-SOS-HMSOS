-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointMass
import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import Mathlib.Tactic

/-! # Original prepared-word occurrences and their point coefficients -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Choose an original word occurrence and one supported point in each
of its ordered stencil slots. Distinct word occurrences remain distinct
when they have equal coefficients or fields. -/
abbrev TreeWordPointIndex (F : TreeWords) :=
  Σ i : Fin F.length,
    ∀ k, {v : Leg // v ∈ ((F.get i).2.field k).support}

/-- The signed coefficient of the chosen original word and points. -/
noncomputable def TreeWordPointIndex.coefficient {F : TreeWords} (v : TreeWordPointIndex F) : ℂ :=
  (F.get v.1).2.weight * ∏ k, (F.get v.1).2.field k (v.2 k).val

private theorem pointIndex_norm_sum_support {d : ℕ} (M : PlaneGroupedMonomial d) :
    (∑ v : ∀ k, {a : Leg // a ∈ (M.field k).support}, ‖M.weight * ∏ k, M.field k (v k).val‖) =
      ‖M.weight‖ * ∏ k, fieldMass (M.field k) := by
  classical
  simp only [norm_mul, norm_prod, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.prod_sum (fun k (a : {a : Leg // a ∈ (M.field k).support}) =>
    ‖M.field k a.val‖)]
  apply Finset.prod_congr rfl
  intro k _
  exact (Finset.sum_subtype (M.field k).support (fun _ => Iff.rfl)
    (fun a => ‖M.field k a‖)).symm

/-- The sum of point-coefficient norms is exactly the D4 point mass. -/
theorem TreeWords.sum_norm_pointCoefficient (F : TreeWords) :
    (∑ v : TreeWordPointIndex F, ‖v.coefficient‖) = F.pointMass := by
  classical
  rw [Fintype.sum_sigma]
  change (∑ i : Fin F.length, ∑ v : ∀ k, {a : Leg // a ∈ ((F.get i).2.field k).support},
    ‖(F.get i).2.weight * ∏ k, (F.get i).2.field k (v k).val‖) = _
  simp only [pointIndex_norm_sum_support]
  simpa only [TreeWords.sumWords, TreeWords.pointMass] using
    (F.sumWords_eq_sum_get (fun M => ‖M.2.weight‖ * ∏ k, fieldMass (M.2.field k))).symm

/-- D4 gives the absolute sum on the disjoint refinement by inherited
placement, original word occurrence, and individual supported stencil
points. The bound precedes the contraction at the next shell. -/
theorem placedPointCoefficient_summable_of_pointMass {P : Type} (F : P → TreeWords)
    (h : Summable fun p => (F p).pointMass) :
    Summable (fun v : Σ p, TreeWordPointIndex (F p) => ‖v.2.coefficient‖) := by
  classical
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
  refine ⟨fun _ => (hasSum_fintype _).summable, h.congr ?_⟩
  intro p
  rw [tsum_fintype, TreeWords.sum_norm_pointCoefficient]

/-- The actual prepared inherited child has summable coefficients on the
original placement, word, and stencil point addresses used in the parent. -/
theorem ShellTree.preparedPointCoefficient_summable (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (z : ℝ) (x : Position) :
    let F (p : τ.Positions j) := (τ.words a j s x p).flatMap (prepareWord z)
    Summable (fun v : Σ p, TreeWordPointIndex (F p) => ‖v.2.coefficient‖) :=
  placedPointCoefficient_summable_of_pointMass _ (τ.preparedPointMass_summable a j s hZ hD z x)

private theorem summable_childPointProduct {n : ℕ} {I : Fin n → Type}
    (f : ∀ i, I i → ℝ) (hn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Summable (f i)) :
    Summable (fun p : ∀ i, I i => ∏ i, f i (p i)) := by
  induction n with
  | zero =>
    letI : Fintype (∀ i : Fin 0, I i) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let G (p : ∀ i : Fin n, I i.succ) := ∏ i, f i.succ (p i)
    have hG : Summable G :=
      ih (fun i => f i.succ) (fun i => hn i.succ) (fun i => hf i.succ)
    have hGn (p : ∀ i : Fin n, I i.succ) : 0 ≤ G p :=
      Finset.prod_nonneg fun i _ => hn i.succ (p i)
    have h : Summable (fun p : I 0 × (∀ i : Fin n, I i.succ) => f 0 p.1 * G p.2) := by
      apply (summable_prod_of_nonneg (fun p => mul_nonneg (hn 0 p.1) (hGn p.2))).2
      refine ⟨fun p => hG.mul_left (f 0 p), ?_⟩
      simpa only [hG.tsum_mul_left] using (hf 0).mul_right (∑' p, G p)
    have he := h.comp_injective (Fin.consEquiv I).symm.injective
    simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_symm_mk,
      Fin.tail, G] using he

/-- On a fixed positive-shell branch, the product of the actual prepared
child point coefficients has summable absolute mass on the ordered joint
addresses. A fresh child uses its single local word and an inherited
child uses its original placements and prepared point choices. -/
theorem printedPreparedBranch_pointCoefficient_summable {n : ℕ}
    (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (children : Fin n → Unit ⊕ ShellTree j) :
    let P (t : Unit ⊕ ShellTree j) := match t with
      | .inl _ => Unit
      | .inr τ => τ.Positions j
    let F (t : Unit ⊕ ShellTree j) : P t → TreeWords := match t with
      | .inl _ => fun _ => localWord w 0
      | .inr τ => fun p => (τ.words a j s 0 p).flatMap (prepareWord z)
    let I (t : Unit ⊕ ShellTree j) := Σ p : P t, TreeWordPointIndex (F t p)
    Summable (fun v : ∀ i, I (children i) => ∏ i, ‖(v i).2.coefficient‖) := by
  classical
  intro P F I
  let g (t : Unit ⊕ ShellTree j) (v : I t) : ℝ := ‖v.2.coefficient‖
  have h (t : Unit ⊕ ShellTree j) : Summable (g t) := by
    rcases t with ⟨⟩ | τ
    · change Summable (fun v : Σ _ : Unit, TreeWordPointIndex (localWord w 0) =>
        ‖v.2.coefficient‖)
      exact (hasSum_fintype _).summable
    · change Summable (fun v : Σ p : τ.Positions j,
        TreeWordPointIndex ((τ.words a j s 0 p).flatMap (prepareWord z)) =>
          ‖v.2.coefficient‖)
      exact τ.preparedPointCoefficient_summable a j s hZ hD z 0
  let f (i : Fin n) (v : I (children i)) : ℝ := g (children i) v
  change Summable (fun v : ∀ i, I (children i) => ∏ i, f i (v i))
  exact summable_childPointProduct f
    (fun _ _ => norm_nonneg _) fun i => h (children i)

end TiltedIsing.Impl.Reference.GMT17Printed

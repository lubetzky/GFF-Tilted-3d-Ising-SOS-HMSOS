-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveInterchange
import Mathlib.Tactic

/-! # The recursive tree action of GMT17 (6.58) on summed child actions -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- At this vertex the incoming child actions are anchored at their relative
translations. Their signed expectation is taken before summing those translations. -/
noncomputable def placedChildrenSeries {s : ℕ} (j : ℕ) (z : ℝ) (x : Position)
    (V : Fin (s + 1) → Position → WordSeries) : WordSeries :=
  fun w => ∑' t : Fin s → Position,
    contractWordSeries j z (fun i => V i ((Fin.cons x (fun k => x + t k) : Fin (s + 1) → Position) i)) w

/-- The recursive action in (6.58), pp. 58–59, represented by its anchored
word coefficients before testing on admissible slow fields. At an inherited
child, preparation acts on the already summed recursive action. At a local
endpoint, (6.47), p. 53, supplies the prepared quartic directly. -/
noncomputable def ShellTree.recursiveWords (a : ℝ) :
    (j : ℕ) → ShellHistory j → ShellTree j → Position → WordSeries
  | 0, s, ⟨_, cs⟩, x =>
    placedChildrenSeries 0 (s 0).2 x fun i y =>
      placedWordSeries (fun _ : Unit => (cs i).words a y)
  | j + 1, s, .inl τ, x =>
    contractWordSeries (j + 1) (s (Fin.last _)).2 (s := 0) fun _ =>
      prepareWordSeries (s (Fin.last _)).2 (recursiveWords a j (s ∘ Fin.castSucc) τ x)
  | j + 1, s, .inr ⟨_, cs⟩, x =>
    let here := s (Fin.last _)
    placedChildrenSeries (j + 1) here.2 x fun i y =>
      match cs i with
      | .inl _ => placedWordSeries (fun _ : Unit => localWord here.1 y)
      | .inr τ => prepareWordSeries here.2 (recursiveWords a j (s ∘ Fin.castSucc) τ y)

private theorem PlacedWordControl.summable_mass_of_inverse_fourth {P : Type} {w : P → ℝ}
    {F : Position → P → TreeWords} {N : ℕ} (h : PlacedWordControl w F N)
    (hs : Summable fun p => ((w p) ^ 4)⁻¹) (x : Position) :
    Summable fun p => (F x p).weightMass := by
  obtain ⟨C, _, hC⟩ := h.moments 4
  apply (hs.mul_left C).of_nonneg_of_le (fun _ => TreeWords.weightMass_nonneg _)
  intro p
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (zero_lt_one.trans_le (h.weight_ge_one p)) _)).2 (hC x p)

private theorem placedChildren_eq_contract_at_translations {s : ℕ} {P : Fin (s + 1) → Type}
    (F : ∀ i, Position → P i → TreeWords) (j : ℕ) (z : ℝ) (x : Position)
    (t : Fin s → Position) (p : ∀ i, P i) :
    placedChildren j z x ((childPositionsEquiv P).symm (t, p)) F =
      contractChildren j z (fun i => F i ((Fin.cons x (fun k => x + t k) : Fin (s + 1) → Position) i) (p i)) := by
  unfold placedChildren
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem placedChildrenSeries_eq_placedWordSeries_of_summable_mass {s : ℕ}
    {P : Fin (s + 1) → Type} (F : ∀ i, Position → P i → TreeWords)
    (j : ℕ) (z : ℝ) (x : Position)
    (hchild : ∀ i y, Summable fun p => (F i y p).weightMass)
    (hparent : Summable fun p => (placedChildren j z x p F).weightMass) :
    placedChildrenSeries j z x (fun i y => placedWordSeries (F i y)) =
      placedWordSeries (fun p => placedChildren j z x p F) := by
  funext w
  rw [placedWordSeries_eq_tsum_read _ hparent]
  let g (p : ChildPositions P) := (placedChildren j z x p F).read (wordCoordinate w)
  change _ = ∑' p, g p
  have hg := hparent.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p =>
    norm_read_coordinate_le (placedChildren j z x p F) w)
  rw [(tsum_childPositions_of_summable_norm g hg).2, placedChildrenSeries]
  apply tsum_congr
  intro t
  let y : Fin (s + 1) → Position := Fin.cons x (fun k => x + t k)
  let e := (childPositionsEquiv P).symm
  have hinj : Function.Injective (fun p : ∀ i, P i => e (t, p)) := fun _ _ he =>
    congrArg Prod.snd (e.injective he)
  have hp : Summable (fun p : ∀ i, P i =>
      (contractChildren j z (fun i => F i (y i) (p i))).weightMass) := by
    refine (hparent.comp_injective hinj).congr fun p => ?_
    exact congrArg TreeWords.weightMass (placedChildren_eq_contract_at_translations F j z x t p)
  exact (contractWordSeries_placedWordSeries_of_summable_mass (fun i => F i (y i)) j z
    (fun i => hchild i (y i)) hp w).trans (tsum_congr fun p => by
      simp only [g, placedChildren_eq_contract_at_translations, y])

private theorem unarySeries_eq_placedWordSeries_of_summable_mass {P : Type}
    (F : P → TreeWords) (j : ℕ) (z : ℝ) (hF : Summable fun p => (F p).weightMass)
    (hC : Summable fun p => (contractChildren j z (s := 0) (fun _ => F p)).weightMass) :
    contractWordSeries j z (s := 0) (fun _ => placedWordSeries F) =
      placedWordSeries (fun p => contractChildren j z (s := 0) (fun _ => F p)) := by
  funext w
  let e := Equiv.piUnique (fun _ : Fin 1 => P)
  have he (p : Fin 1 → P) :
      (fun i => F (p i)) = fun _ => F (e p) := by
    funext i
    have hi : i = default := Subsingleton.elim _ _
    subst i
    rfl
  have hp : Summable fun p : Fin 1 → P =>
      (contractChildren j z (fun i => F (p i))).weightMass :=
    (hC.comp_injective e.injective).congr fun p => by
      change (contractChildren j z (fun _ : Fin 1 => F (e p))).weightMass = _
      rw [he p]
  have hsum := contractWordSeries_placedWordSeries_of_summable_mass
    (P := fun _ : Fin 1 => P) (fun _ => F) j z (fun _ => hF) hp w
  refine hsum.trans ?_
  rw [placedWordSeries_eq_tsum_read _ hC]
  let f (p : P) := (contractChildren j z (s := 0) (fun _ => F p)).read (wordCoordinate w)
  refine (tsum_congr fun p => ?_).trans (e.tsum_eq f)
  rw [he p]

/-- The parent acts on the prepared, summed child actions as in (6.58).
Both operations commute with the inner placement series, by the polynomial
moments of D4 and the finite signed word formulas. -/
theorem ShellTree.recursiveWords_eq_placedWordSeries (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2) (x : Position) :
    τ.recursiveWords a j s x = placedWordSeries (τ.words a j s x) := by
  induction j generalizing x with
  | zero =>
    have hparent := (τ.words_placedWordControl a 0 s hZ hD).summable_mass_of_inverse_fourth
      (τ.summable_placementWeight_inv_pow 0) x
    obtain ⟨n, cs⟩ := τ
    exact placedChildrenSeries_eq_placedWordSeries_of_summable_mass _ _ _ _
      (fun _ _ => (hasSum_fintype _).summable) hparent
  | succ j ih =>
    have hparent := (τ.words_placedWordControl a (j + 1) s hZ hD).summable_mass_of_inverse_fourth
      (τ.summable_placementWeight_inv_pow (j + 1)) x
    let pre : ShellHistory j := s ∘ Fin.castSucc
    let here := s (Fin.last (j + 1))
    have hZ' (i : Fin (j + 1)) : 1 + (pre i).2 ≠ 0 := hZ i.castSucc
    have hD' (i : Fin (j + 1)) : dressingDefined i.val (pre i).2 := hD i.castSucc
    have hprepared (tree : ShellTree j) (y : Position) :=
      ((tree.words_placedWordControl a j pre hZ' hD').prepare here.2).summable_mass_of_inverse_fourth
        (tree.summable_placementWeight_inv_pow j) y
    have heval (tree : ShellTree j) (y : Position) :
        prepareWordSeries here.2 (tree.recursiveWords a j pre y) =
          placedWordSeries (fun p => (tree.words a j pre y p).flatMap (prepareWord here.2)) := by
      rw [ih pre tree hZ' hD' y]
      exact prepareWordSeries_placedWordSeries_of_summable_mass _ _ (hprepared tree y)
    rcases τ with τ | ⟨n, cs⟩
    · let F := fun p : τ.Positions j => (τ.words a j pre x p).flatMap (prepareWord here.2)
      change contractWordSeries (j + 1) here.2 (s := 0)
          (fun _ => prepareWordSeries here.2 (τ.recursiveWords a j pre x)) =
        placedWordSeries (fun p => contractChildren (j + 1) here.2 (s := 0) (fun _ => F p))
      rw [heval τ x]
      exact unarySeries_eq_placedWordSeries_of_summable_mass F _ _ (hprepared τ x) hparent
    · let P : Unit ⊕ ShellTree j → Type
        | .inl _ => Unit
        | .inr tree => tree.Positions j
      let F : ∀ c, Position → P c → TreeWords
        | .inl _ => fun y _ => localWord here.1 y
        | .inr tree => fun y p => (tree.words a j pre y p).flatMap (prepareWord here.2)
      have hF (c : Unit ⊕ ShellTree j) (y : Position) : Summable fun p => (F c y p).weightMass := by
        cases c with
        | inl => exact (hasSum_fintype _).summable
        | inr tree => exact hprepared tree y
      simp only [ShellTree.recursiveWords]
      refine Eq.trans ?_ (placedChildrenSeries_eq_placedWordSeries_of_summable_mass
        (P := fun i => P (cs i)) (fun i => F (cs i)) (j + 1) here.2 x (fun i => hF (cs i)) hparent)
      congr 1
      funext i y
      generalize cs i = c
      cases c with
      | inl => rfl
      | inr tree => exact heval tree y

end TiltedIsing.Impl.Reference.GMT17Printed

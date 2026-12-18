-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacement
public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
import all TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
import Mathlib.Tactic

/-! # Polynomial weights on joint relative placements -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- One displacement unit in the polynomial weight on relative
placements of (6.64), p. 61. -/
noncomputable def placementWeight (x : Position) : ℝ :=
  1 + ‖realPosition x‖

theorem one_le_placementWeight (x : Position) : 1 ≤ placementWeight x :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The product of polynomial displacement units for the finitely
many relative child translations in (6.58), p. 58. -/
noncomputable def childPlacementWeight {s : ℕ} {P : Fin (s + 1) → Type}
    (w : ∀ i, P i → ℝ) (p : ChildPositions P) : ℝ :=
  w 0 p.1 * ∏ i : Fin s, (placementWeight (p.2 i).1 * w i.succ (p.2 i).2)

/-- Separate the placements internal to the children from the relative
translations among the child anchors in (6.58), p. 58. -/
def childPositionsEquiv {s : ℕ} (P : Fin (s + 1) → Type) :
    ChildPositions P ≃ (Fin s → Position) × (∀ i, P i) where
  toFun p := (fun i => (p.2 i).1, Fin.cons p.1 (fun i => (p.2 i).2))
  invFun p := (p.2 0, fun i => (p.1 i, p.2 i.succ))
  left_inv p := by
    rcases p with ⟨p₀, p⟩
    rfl
  right_inv p := by
    rcases p with ⟨x, p⟩
    change (x, Fin.cons (p 0) (Fin.tail p)) = (x, p)
    rw [Fin.cons_self_tail]

/-- Fubini at a placed vertex of (6.58), p. 58, for an absolutely
summable joint family. Each row is summable as well. -/
theorem tsum_childPositions_of_summable_norm {s : ℕ} {P : Fin (s + 1) → Type}
    (f : ChildPositions P → ℂ) (h : Summable fun p => ‖f p‖) :
    (∀ x : Fin s → Position, Summable fun p : ∀ i, P i =>
      ‖f ((childPositionsEquiv P).symm (x, p))‖) ∧
    (∑' p, f p) = ∑' x : Fin s → Position, ∑' p : ∀ i, P i,
      f ((childPositionsEquiv P).symm (x, p)) := by
  let e := childPositionsEquiv P
  have hn : Summable (fun p => ‖f (e.symm p)‖) := h.comp_injective e.symm.injective
  refine ⟨hn.prod_factor, ?_⟩
  rw [← (Summable.of_norm hn).tsum_prod]
  exact (Equiv.tsum_eq e.symm f).symm

/-- The product weight over the finitely many relative translations
at every vertex of a fixed tree in (6.64), p. 61. Its powers bound
polynomial moments of the placed tree, with a fixed bare diameter
factor for each specified endpoint. -/
noncomputable def ShellTree.placementWeight :
    (j : ℕ) → (τ : ShellTree j) → τ.Positions j → ℝ
  | 0, ⟨k, _⟩, p => childPlacementWeight (P := fun _ : Fin (k + 1) => Unit) (fun _ _ => 1) p
  | j + 1, .inl τ, p => placementWeight j τ p
  | j + 1, .inr ⟨_, children⟩, p =>
    let P := fun c : Unit ⊕ ShellTree j => match c with
      | .inl _ => Unit
      | .inr τ => τ.Positions j
    childPlacementWeight (P := fun i => P (children i)) (fun i =>
      match (motive := (c : Unit ⊕ ShellTree j) → P c → ℝ) children i with
      | .inl _ => fun _ => 1
      | .inr τ => placementWeight j τ) p

private theorem summable_fin_product {s : ℕ} {P : Fin s → Type}
    (f : ∀ i, P i → ℝ) (h₀ : ∀ i p, 0 ≤ f i p) (hf : ∀ i, Summable (f i)) :
    Summable (fun p : ∀ i, P i => ∏ i, f i (p i)) := by
  induction s with
  | zero =>
    let : Fintype (∀ i : Fin 0, P i) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    exact (hasSum_fintype _).summable
  | succ s ih =>
    have ht := ih (fun i => f i.succ) (fun i => h₀ i.succ) (fun i => hf i.succ)
    have hp := (hf 0).mul_of_nonneg ht (h₀ 0)
      (fun p => Finset.prod_nonneg fun i _ => h₀ i.succ (p i))
    let e := (Fin.consEquiv P).symm
    refine (hp.comp_injective e.injective).congr fun p => ?_
    change f 0 (p 0) * (∏ i : Fin s, f i.succ (p i.succ)) = _
    rw [Fin.prod_univ_succ]

private theorem childPlacementWeight_summable_inv_pow {s : ℕ} {P : Fin (s + 1) → Type}
    (w : ∀ i, P i → ℝ) (hw : ∀ i, Summable (fun p => ((w i p) ^ 4)⁻¹))
    (hw₀ : ∀ i p, 0 ≤ w i p) :
    Summable (fun p : ChildPositions P => ((childPlacementWeight w p) ^ 4)⁻¹) := by
  have hx : Summable (fun x : Position => ((placementWeight x) ^ 4)⁻¹) :=
    summable_inverse_fourth
  let f (i : Fin s) (x : Position × P i.succ) :=
    ((placementWeight x.1) ^ 4)⁻¹ * ((w i.succ x.2) ^ 4)⁻¹
  have h₀ (i : Fin s) (x : Position × P i.succ) : 0 ≤ f i x := by
    dsimp only [f]
    positivity
  have hf (i : Fin s) : Summable (f i) :=
    hx.mul_of_nonneg (hw i.succ) (fun x => by positivity) (fun p => by positivity)
  have hp := summable_fin_product f h₀ hf
  refine ((hw 0).mul_of_nonneg hp (fun p => by positivity)
    (fun p => Finset.prod_nonneg fun i _ => h₀ i (p i))).congr fun p => ?_
  simp only [childPlacementWeight, mul_pow, mul_inv, ← Finset.prod_pow, ← Finset.prod_inv_distrib, f]

theorem ShellTree.placementWeight_ge_one (j : ℕ) (τ : ShellTree j) (p : τ.Positions j) :
    1 ≤ τ.placementWeight j p := by
  have child {s : ℕ} {P : Fin (s + 1) → Type} (w : ∀ i, P i → ℝ) (p : ChildPositions P)
      (h : ∀ i p, 1 ≤ w i p) : 1 ≤ childPlacementWeight w p := by
    apply one_le_mul_of_one_le_of_one_le (h _ _)
    exact Finset.one_le_prod₀ fun i _ =>
      one_le_mul_of_one_le_of_one_le (one_le_placementWeight _) (h _ _)
  induction j with
  | zero =>
    obtain ⟨s, cs⟩ := τ
    rw [ShellTree.placementWeight]
    exact child (P := fun _ : Fin (s + 1) => Unit) _ p (fun _ _ => le_rfl)
  | succ j ih =>
    rcases τ with τ | ⟨s, cs⟩
    · rw [ShellTree.placementWeight]
      exact ih τ p
    · rw [ShellTree.placementWeight]
      apply child
      intro i
      generalize cs i = c
      cases c with
      | inl => exact fun _ => le_rfl
      | inr τ => exact ih τ

/-- The inverse fourth power of the joint placement weight is summable.
The exponent is on each two-dimensional relative coordinate. -/
theorem ShellTree.summable_placementWeight_inv_pow (j : ℕ) (τ : ShellTree j) :
    Summable (fun p : τ.Positions j => ((τ.placementWeight j p) ^ 4)⁻¹) := by
  induction j with
  | zero =>
    obtain ⟨s, cs⟩ := τ
    simp only [ShellTree.placementWeight]
    exact childPlacementWeight_summable_inv_pow (P := fun _ : Fin (s + 1) => Unit) _
      (fun _ => (hasSum_fintype _).summable)
      (fun _ _ => zero_le_one)
  | succ j ih =>
    rcases τ with τ | ⟨s, cs⟩
    · simpa only [ShellTree.Positions, ShellTree.placementWeight] using ih τ
    · simp only [ShellTree.Positions, ShellTree.placementWeight]
      apply childPlacementWeight_summable_inv_pow _
      · intro i
        generalize cs i = c
        cases c with
        | inl => exact (hasSum_fintype _).summable
        | inr τ => exact ih τ
      · intro i
        generalize cs i = c
        cases c with
        | inl => exact fun _ => zero_le_one
        | inr τ => exact fun p => zero_le_one.trans (τ.placementWeight_ge_one j p)

private theorem countable_childPositions {s : ℕ} {P : Fin (s + 1) → Type}
    (hP : ∀ i, Countable (P i)) : Countable (ChildPositions P) := by
  let (i : Fin (s + 1)) : Countable (P i) := hP i
  exact inferInstanceAs (Countable (P 0 × (∀ i : Fin s, Position × P i.succ)))

/-- A fixed tree has finitely many lattice placement coordinates and
therefore a countable placement family. -/
theorem ShellTree.countable_positions (j : ℕ) (τ : ShellTree j) : Countable (τ.Positions j) := by
  induction j with
  | zero =>
    obtain ⟨s, cs⟩ := τ
    exact countable_childPositions (P := fun _ : Fin (s + 1) => Unit) (fun _ => inferInstance)
  | succ j ih =>
    rcases τ with τ | ⟨s, cs⟩
    · exact ih τ
    · rw [ShellTree.Positions]
      apply countable_childPositions
      intro i
      generalize cs i = c
      cases c with
      | inl => exact inferInstanceAs (Countable Unit)
      | inr τ => exact ih τ

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourPathTransfer
import Mathlib.Tactic

/-! # Ordered contour paths as finite tuples

See the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Nested pairs encode ordered continuation tuples without
quotienting by permutations or reversal. Filtering these tuples keeps
simple paths and any additional source path restrictions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Ordered continuation tuples of length n, with no simplicity restriction. -/
def ContourContinuation (ι : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => ι × ContourContinuation ι n

instance contourContinuationFintype (ι : Type) [Fintype ι] :
    (n : ℕ) → Fintype (ContourContinuation ι n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd ι (ContourContinuation ι n) _ (contourContinuationFintype ι n)

/-- The ordered list underlying the continuation tuple. -/
def contourContinuationList {ι : Type} : (n : ℕ) → ContourContinuation ι n → List ι
  | 0, _ => []
  | n + 1, p => p.1 :: contourContinuationList n p.2

/-- Weight of the ordered continuation, including each transfer step. -/
def contourContinuationWeight {ι : Type} (T : ι → ι → ℝ) :
    (n : ℕ) → ι → ContourContinuation ι n → ℝ
  | 0, _, _ => 1
  | n + 1, i, p => T i p.1 * contourContinuationWeight T n p.1 p.2

/-- Summing tuple weights is exactly the source transfer iterate. -/
theorem contourContinuationWeight_sum {ι : Type} [Fintype ι] (T : ι → ι → ℝ) :
    ∀ n i, (∑ p : ContourContinuation ι n, contourContinuationWeight T n i p) =
      contourWalkSum T n i := by
  intro n
  induction n with
  | zero =>
    intro i
    haveI : Unique (ContourContinuation ι 0) := inferInstanceAs (Unique PUnit)
    simp [contourContinuationWeight, contourWalkSum]
  | succ n ih =>
    intro i
    change (∑ p : ι × ContourContinuation ι n,
      T i p.1 * contourContinuationWeight T n p.1 p.2) = _
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, contourWalkSum]

/-- Every tuple has nonnegative weight when transfer entries are nonnegative. -/
theorem contourContinuationWeight_nonneg {ι : Type} (T : ι → ι → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) : ∀ n i p, 0 ≤ contourContinuationWeight T n i p := by
  intro n
  induction n with
  | zero => intros; exact zero_le_one
  | succ n ih => intro i p; exact mul_nonneg (hT i p.1) (ih p.1 p.2)

/-- Sum over the two initial colors and all ordered paths satisfying P.
Simplicity, alternation-compatible occurrence constraints and a removed
terminal type can all be imposed by P (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def filteredContourPathLevel {ι : Type} [Fintype ι] (T : ι → ι → ℝ) (w : ι → ℝ)
    (P : (n : ℕ) → Fin 2 → ι → ContourContinuation ι n → Prop) (n : ℕ) : ℝ :=
  ∑ color : Fin 2, ∑ i, ∑ p : ContourContinuation ι n,
    if P n color i p then w i * contourContinuationWeight T n i p else 0

/-- Removing any path restrictions and summing over root cubes bounds the
actual filtered ordered path sum (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem filteredContourPathLevel_le {ι V : Type} [Fintype ι]
    (T : ι → ι → ℝ) (w : ι → ℝ) (hits : V → ι → Prop) (A : Finset V)
    (P : (n : ℕ) → Fin 2 → ι → ContourContinuation ι n → Prop)
    (hT : ∀ i j, 0 ≤ T i j) (hw : ∀ i, 0 ≤ w i)
    (hroot : ∀ n color i p, P n color i p → ∃ v ∈ A, hits v i) (n : ℕ) :
    0 ≤ filteredContourPathLevel T w P n ∧
      filteredContourPathLevel T w P n ≤ contourWindowPathLevel T w hits A n := by
  have hp (i : ι) (p : ContourContinuation ι n) :
      0 ≤ w i * contourContinuationWeight T n i p :=
    mul_nonneg (hw i) (contourContinuationWeight_nonneg T hT n i p)
  constructor
  · exact Finset.sum_nonneg fun color _ => Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun p _ => by split_ifs <;> simp [hp i p]
  · have hpoint (color : Fin 2) (i : ι) (p : ContourContinuation ι n) :
        (if P n color i p then w i * contourContinuationWeight T n i p else 0) ≤
          ∑ v ∈ A, if hits v i then w i * contourContinuationWeight T n i p else 0 := by
      by_cases h : P n color i p
      · obtain ⟨v, hv, hh⟩ := hroot n color i p h
        rw [if_pos h]
        simpa only [if_pos hh] using Finset.single_le_sum
          (f := fun v => if hits v i then w i * contourContinuationWeight T n i p else 0)
          (fun v _ => by split_ifs <;> simp [hp i p]) hv
      · rw [if_neg h]
        exact Finset.sum_nonneg fun v _ => by split_ifs <;> simp [hp i p]
    calc
      _ ≤ ∑ color : Fin 2, ∑ i, ∑ p : ContourContinuation ι n,
          ∑ v ∈ A, if hits v i then w i * contourContinuationWeight T n i p else 0 :=
        Finset.sum_le_sum fun color _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun p _ => hpoint color i p
      _ = ∑ _color : Fin 2, ∑ v ∈ A, ∑ i,
          ∑ p : ContourContinuation ι n, if hits v i then w i * contourContinuationWeight T n i p else 0 := by
        apply Finset.sum_congr rfl
        intro color hc
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := A)]
      _ = contourWindowPathLevel T w hits A n := by
        simp only [contourWindowPathLevel, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : hits v i
        · simp only [if_pos h, ← Finset.mul_sum, contourContinuationWeight_sum]
        · simp [h]

end
end TiltedIsing.Impl.Ising
end

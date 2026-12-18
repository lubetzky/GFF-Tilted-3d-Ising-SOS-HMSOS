-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWindowSeries
import Mathlib.Tactic

/-! # Transporting a marked input to the first label

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Marking any input in a symmetric labelled cumulant
sum costs exactly the number of inputs. This cancels the change from
the logarithmic factorial to the rooted factorial. No permutation is
summed over and no extra factorial is introduced.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Exact re-rooting of one marked input in a symmetric tuple weight.
The tuple carrier permits repetitions and arbitrary overlaps. -/
theorem firstTreeMarkedInput_relabel {P : Type*} {r : ℕ}
    (A : (Fin (r+1) → P) → ℝ≥0∞) (mark : P → ℝ≥0∞)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (r+1))) p, A (p ∘ σ) = A p)
    (i : Fin (r+1)) :
    (∑' p : Fin (r+1) → P, A p*mark (p i)) =
      ∑' p : Fin (r+1) → P, A p*mark (p 0) := by
  let σ := Equiv.swap (0 : Fin (r+1)) i
  let e : (Fin (r+1) → P) ≃ (Fin (r+1) → P) :=
    { toFun := fun p => p ∘ σ
      invFun := fun p => p ∘ σ
      left_inv := fun p => by funext j; simp [σ,Function.comp_apply]
      right_inv := fun p => by funext j; simp [σ,Function.comp_apply] }
  rw [← e.tsum_eq (fun p => A p*mark (p i))]
  apply tsum_congr
  intro p
  change A (p ∘ σ)*mark ((p ∘ σ) i) = _
  rw [hsymm σ p]
  simp [σ,Function.comp_apply]

/-- Sum all possible marked inputs before bounding the root. The
factor is exactly r+1, independently of support size or tree degrees. -/
theorem firstTreeMarkedInputSum_eq_card_mul {P : Type*} {r : ℕ}
    (A : (Fin (r+1) → P) → ℝ≥0∞) (mark : P → ℝ≥0∞)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (r+1))) p, A (p ∘ σ) = A p) :
    (∑' p : Fin (r+1) → P, A p * ∑ i : Fin (r+1), mark (p i)) =
      (r+1 : ℝ≥0∞) * ∑' p : Fin (r+1) → P, A p*mark (p 0) := by
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp_rw [firstTreeMarkedInput_relabel A mark hsymm]
  simp

/-- The exact logarithmic factorial pays the choice of the marked
input. This identity also holds for infinite nonnegative sums. -/
theorem firstTreeMarkedInput_factorial_cancel {P : Type*} {r : ℕ}
    (A : (Fin (r+1) → P) → ℝ≥0∞) (mark : P → ℝ≥0∞)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (r+1))) p, A (p ∘ σ) = A p) :
    (∑' p : Fin (r+1) → P, A p * ∑ i : Fin (r+1), mark (p i)) /
        ((r+1).factorial : ℝ≥0∞) =
      (∑' p : Fin (r+1) → P, A p*mark (p 0)) / (r.factorial : ℝ≥0∞) := by
  rw [firstTreeMarkedInputSum_eq_card_mul A mark hsymm,Nat.factorial_succ,Nat.cast_mul]
  simpa only [Nat.cast_add,Nat.cast_one] using
    (ENNReal.mul_div_mul_left
      (∑' p : Fin (r+1) → P, A p*mark (p 0)) (r.factorial : ℝ≥0∞)
      (c := ((r+1 : ℕ) : ℝ≥0∞)) (by simp) (by simp))

/-- Re-rooting and nonnegative Fubini put the marked convolution
outside the input sum. A uniform input-rooted bound thus pays it by
the same row norm, with no volume factor. -/
theorem firstTreeMarkedRootConvolution_bound {P X : Type*}
    (support : P → Finset X) (A : P → ℝ≥0∞) (leg : X → ℝ≥0∞)
    (δ : ℝ≥0∞)
    (hrooted : ∀ x, (∑' p, if x ∈ support p then A p else 0) ≤ δ) :
    (∑' p, A p * ∑ x ∈ support p, leg x) ≤ δ * ∑' x, leg x := by
  have heq (p : P) : A p * ∑ x ∈ support p, leg x =
      ∑' x, (if x ∈ support p then A p else 0) * leg x := by
    rw [Finset.mul_sum]
    rw [tsum_eq_sum (s := support p) (fun x hx => by simp [hx])]
    apply Finset.sum_congr rfl
    intro x hx
    simp [hx]
  simp_rw [heq]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right]
  calc
    _ ≤ ∑' x, δ * leg x := ENNReal.tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_right (hrooted x) bot_le)
    _ = _ := ENNReal.tsum_mul_left

end TiltedIsing.Impl.RG

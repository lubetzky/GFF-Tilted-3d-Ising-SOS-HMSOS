-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesDepthBound
public import TiltedIsing.Impl.RG.FirstTreesLabelledParents
import Mathlib.Tactic

/-! # Summing an input leaf at its actual attachment marks

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Both endpoint marks are summed on the actual supports.
The estimates use nonnegative infinite sums, so Fubini requires no
prior convergence assumption. Support-size moments are paid by the
positive exponential reserve in the rooted node criterion.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Rooted support fibres agree with the indicator form of the sum.
This explicitly identifies predicate subtypes and set membership. -/
theorem firstTreeRootedSum_indicator {X : Type*} (b : Finset X → ℝ≥0∞) (x : X) :
    (∑' S : {S : Finset X // x ∈ S}, b S.val) =
      ∑' S : Finset X, if x ∈ S then b S else 0 := by
  let e : {S : Finset X // x ∈ S} ≃ ({S : Finset X | x ∈ S} : Set (Finset X)) :=
    Equiv.subtypeEquivProp (by funext S; simp)
  calc
    _ = ∑' S : ({S : Finset X | x ∈ S} : Set (Finset X)), b S.val :=
      e.tsum_eq (fun S => b S.val)
    _ = _ := by rw [tsum_subtype]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]

/-- Independent endpoint sum for a contraction between two supports. -/
@[expose] noncomputable def firstTreeSupportEdge {X : Type*}
    (k : X → X → ℝ≥0∞) (S T : Finset X) : ℝ≥0∞ :=
  ∑ x ∈ S, ∑ y ∈ T, k x y

/-- Exact leaf-sum identity. It preserves all attachment and support
multiplicities, including different inputs sharing a support. -/
theorem firstTreeSupportEdge_leaf_sum {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞) (S : Finset X) :
    (∑' T, b T * firstTreeSupportEdge k S T) =
      ∑ x ∈ S, TiltedIsing.Impl.rootedTreeChildWeight k b x := by
  unfold firstTreeSupportEdge TiltedIsing.Impl.rootedTreeChildWeight
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_congr rfl
  intro x hx
  have hT (T : Finset X) :
      (∑ y ∈ T, b T * k x y) =
        ∑' y : X, if y ∈ T then b T * k x y else 0 := by
    simpa only [Set.indicator_apply, Finset.mem_coe] using
      (sum_eq_tsum_indicator (fun y => b T * k x y) T)
  simp_rw [hT]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro y
  rw [← ENNReal.tsum_mul_left]
  convert (tsum_subtype {T : Finset X | y ∈ T}
    (fun T => k x y * b T)).symm using 1
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    apply tsum_congr
    intro T
    by_cases h : y ∈ T <;> simp [h, mul_comm]
  · let e : {T : Finset X // y ∈ T} ≃ ({T : Finset X | y ∈ T} : Set (Finset X)) :=
      Equiv.subtypeEquivProp (by funext T; simp)
    exact e.tsum_eq (fun T => k x y * b T.val)

/-- Summing an actual leaf input costs the parent support size times
the fixed kernel row norm and the rooted input activity. -/
theorem firstTreeSupportEdge_leaf_bound {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (k : X → X → ℝ≥0∞)
    (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, k x y) ≤ G)
    (hb : ∀ y, (∑' T : {T : Finset X // y ∈ T}, b T.val) ≤ δ)
    (S : Finset X) :
    (∑' T, b T * firstTreeSupportEdge k S T) ≤ S.card * G * δ := by
  rw [firstTreeSupportEdge_leaf_sum]
  calc
    _ ≤ ∑ _x ∈ S, G*δ := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ ≤ ∑' y, k x y * δ := ENNReal.tsum_le_tsum
          (fun y => mul_le_mul_of_nonneg_left (hb y) (bot_le : 0 ≤ k x y))
        _ = (∑' y, k x y)*δ := ENNReal.tsum_mul_right
        _ ≤ G*δ := mul_le_mul_of_nonneg_right (hrow x) (bot_le : 0 ≤ δ)
    _ = _ := by simp [mul_assoc]

/-- One term of the exponential reserve pays every support-size moment,
with its exact factorial. No upper bound on the support size is needed. -/
theorem firstTreeSupportMoment_weight_le {X : Type*}
    (u : ℝ) (hu : 0 < u) (d : ℕ) (S : Finset X) :
    ENNReal.ofReal (u^d) * (S.card : ℝ≥0∞)^d ≤
      (d.factorial : ℝ≥0∞) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S := by
  rw [firstTreeExpWeight_ofReal u hu.le]
  have h := Real.pow_div_factorial_le_exp (u*S.card)
    (mul_nonneg hu.le (Nat.cast_nonneg S.card)) d
  have h' : u^d * (S.card : ℝ)^d ≤
      (d.factorial : ℝ) * Real.exp (u*S.card) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < d.factorial)).mp h
    simpa [mul_pow, mul_comm] using this
  have he := ENNReal.ofReal_le_ofReal h'
  simpa [ENNReal.ofReal_mul, ENNReal.ofReal_pow, hu.le] using he

/-- Moment estimate for the complete rooted support activity. Its
factorial is exactly the one counted globally by
`firstTreeWick_childFactorials_bound`. -/
theorem firstTreeSupportMoment_bound {X : Type*} [Countable X]
    (b : Finset X → ℝ≥0∞) (u : ℝ) (hu : 0 < u) (δ : ℝ≥0∞)
    (hb : ∀ x, (∑' S : {S : Finset X // x ∈ S},
      b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) ≤ δ)
    (x : X) (d : ℕ) :
    ENNReal.ofReal (u^d) *
        (∑' S : {S : Finset X // x ∈ S}, b S.val * (S.val.card : ℝ≥0∞)^d) ≤
      (d.factorial : ℝ≥0∞)*δ := by
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' S : {S : Finset X // x ∈ S},
        (d.factorial : ℝ≥0∞) *
          (b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) := by
      apply ENNReal.tsum_le_tsum
      intro S
      have h := mul_le_mul_of_nonneg_left (firstTreeSupportMoment_weight_le u hu d S.val)
        (bot_le : 0 ≤ b S.val)
      simpa [mul_left_comm, mul_assoc] using h
    _ = (d.factorial : ℝ≥0∞)*
        (∑' S : {S : Finset X // x ∈ S},
          b S.val * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) S.val) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb x) (bot_le : 0 ≤ (d.factorial : ℝ≥0∞))

end TiltedIsing.Impl.RG

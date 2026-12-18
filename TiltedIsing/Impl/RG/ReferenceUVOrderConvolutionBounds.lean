-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! # Coupling-order convolution with finite-order bounds -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The terms through total order (R-1) use a subset of the
Cartesian product of the two input coefficient lists. -/
theorem referenceUV_truncated_convolution_le
    (R : ℕ) (a b : ℕ → ℝ≥0∞) :
    (∑ r ∈ Finset.range R, ∑ k ∈ Finset.range (r+1), a k * b (r-k)) ≤
      (∑ k ∈ Finset.range R, a k) * ∑ l ∈ Finset.range R, b l := by
  classical
  let S := (Finset.range R).sigma (fun r => Finset.range (r+1))
  let F (p : Sigma fun _ : ℕ => ℕ) := (p.2, p.1-p.2)
  let A (p : ℕ × ℕ) := a p.1 * b p.2
  have hF : Set.InjOn F ↑S := by
    intro x hx y hy h
    have hx' := (Finset.mem_sigma.mp hx).2
    have hy' := (Finset.mem_sigma.mp hy).2
    have h₁ : x.2 = y.2 := congrArg Prod.fst h
    have h₂ : x.1-x.2 = y.1-y.2 := congrArg Prod.snd h
    have hx'' := Finset.mem_range.mp hx'
    have hy'' := Finset.mem_range.mp hy'
    have hmain : x.1 = y.1 := by omega
    exact Sigma.ext hmain (heq_of_eq h₁)
  have hS : S.image F ⊆ (Finset.range R) ×ˢ (Finset.range R) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have ⟨hx₁,hx₂⟩ := Finset.mem_sigma.mp hx
    have h₁ := Finset.mem_range.mp hx₁
    have h₂ := Finset.mem_range.mp hx₂
    apply Finset.mem_product.mpr
    change x.2 ∈ Finset.range R ∧ x.1-x.2 ∈ Finset.range R
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  calc
    _ = ∑ p ∈ S, A (F p) := (Finset.sum_sigma _ _ _).symm
    _ = ∑ p ∈ S.image F, A p := (Finset.sum_image hF).symm
    _ ≤ ∑ p ∈ (Finset.range R) ×ˢ (Finset.range R), A p :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => bot_le)
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rfl

/-- Coupling fugacities multiply exactly at additive orders, so
the same truncation inequality holds for their weighted convolution. -/
theorem referenceUV_weighted_truncated_convolution_le
    (R : ℕ) (γ : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) :
    (∑ r ∈ Finset.range R, γ^r * ∑ k ∈ Finset.range (r+1), a k*b (r-k)) ≤
      (∑ k ∈ Finset.range R, γ^k*a k) * ∑ l ∈ Finset.range R, γ^l*b l := by
  have h (r : ℕ) : γ^r * (∑ k ∈ Finset.range (r+1), a k*b (r-k)) =
      ∑ k ∈ Finset.range (r+1), (γ^k*a k)*(γ^(r-k)*b (r-k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hr : k+(r-k)=r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hp : γ^r = γ^k * γ^(r-k) := (congrArg (γ ^ ·) hr.symm).trans (pow_add _ _ _)
    rw [hp]
    ac_rfl
  simp_rw [h]
  exact referenceUV_truncated_convolution_le R (fun k => γ^k*a k) (fun l => γ^l*b l)

/-- A finite-order recurrence with a summed trace budget gives one
bound on the full coupling series. The induction works in extended
nonnegative reals, so no convergence hypothesis is needed. -/
theorem referenceUV_tsum_orderMass_le_of_convolution_recurrence
    (y t : ℕ → ℝ≥0∞) (γ C Y₀ T K : ℝ≥0∞)
    (h₀ : y 0 ≤ Y₀) (hT : (∑' r, γ^r*t r) ≤ T)
    (hsmall : Y₀ + γ*T + γ*C*K^2 ≤ K)
    (hstep : ∀ r, y (r+1) ≤ t r + C * ∑ k ∈ Finset.range (r+1), y k * y (r-k)) :
    (∑' r, γ^r*y r) ≤ K := by
  let Y (N : ℕ) := ∑ r ∈ Finset.range N, γ^r*y r
  have hY (N : ℕ) : Y N ≤ K := by
    induction N with
    | zero => simp [Y]
    | succ N ih =>
      have hsum : (∑ r ∈ Finset.range N, γ^r * t r) ≤ T :=
        (ENNReal.sum_le_tsum _).trans hT
      have hprod : (∑ r ∈ Finset.range N, γ^r *
          (∑ k ∈ Finset.range (r+1), y k*y (r-k))) ≤ K^2 := by
        have hb : Y N * Y N ≤ K^2 := by rw [pow_two]; exact mul_le_mul' ih ih
        exact (referenceUV_weighted_truncated_convolution_le N γ y y).trans hb
      calc
        _ = y 0 + ∑ r ∈ Finset.range N, γ^(r+1) * y (r+1) := by
          unfold Y
          rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]
        _ ≤ Y₀ + ∑ r ∈ Finset.range N,
            γ^(r+1) * (t r + C * ∑ k ∈ Finset.range (r+1), y k*y (r-k)) :=
          add_le_add h₀ (Finset.sum_le_sum fun r _ => mul_le_mul' le_rfl (hstep r))
        _ = Y₀ + γ * (∑ r ∈ Finset.range N, γ^r * t r) +
            γ*C * ∑ r ∈ Finset.range N, γ^r *
              (∑ k ∈ Finset.range (r+1), y k*y (r-k)) := by
          have heq (r : ℕ) :
              γ^(r+1) * (t r + C * (∑ k ∈ Finset.range (r+1), y k*y (r-k))) =
                γ*(γ^r*t r) + (γ*C)*(γ^r*(∑ k ∈ Finset.range (r+1), y k*y (r-k))) := by
            rw [pow_succ']
            ring
          simp_rw [heq]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← add_assoc]
        _ ≤ _ := (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hsum))
          (mul_le_mul' le_rfl hprod)).trans hsmall
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le hY

/-- For the cutoff difference, the two ordered products have
one difference each. A bound on both undifferenced series then
gives a linear absorption condition for the full difference series. -/
theorem referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence
    (d y y' t : ℕ → ℝ≥0∞) (γ C D₀ T A A' K : ℝ≥0∞)
    (h₀ : d 0 ≤ D₀) (hT : (∑' r, γ^r*t r) ≤ T)
    (hA : (∑' r, γ^r*y r) ≤ A) (hA' : (∑' r, γ^r*y' r) ≤ A')
    (hsmall : D₀ + γ*T + γ*C*(K*A' + A*K) ≤ K)
    (hstep : ∀ r, d (r+1) ≤ t r + C *
      ((∑ k ∈ Finset.range (r+1), d k * y' (r-k)) + ∑ k ∈ Finset.range (r+1), y k * d (r-k))) :
    (∑' r, γ^r*d r) ≤ K := by
  let D (N : ℕ) := ∑ r ∈ Finset.range N, γ^r*d r
  have hD (N : ℕ) : D N ≤ K := by
    induction N with
    | zero => simp [D]
    | succ N ih =>
      let U (r : ℕ) := ∑ k ∈ Finset.range (r+1), d k*y' (r-k)
      let V (r : ℕ) := ∑ k ∈ Finset.range (r+1), y k*d (r-k)
      have hsum : (∑ r ∈ Finset.range N, γ^r*t r) ≤ T :=
        (ENNReal.sum_le_tsum _).trans hT
      have hU : (∑ r ∈ Finset.range N, γ^r*U r) ≤ K*A' :=
        (referenceUV_weighted_truncated_convolution_le N γ d y').trans
          (mul_le_mul' ih ((ENNReal.sum_le_tsum _).trans hA'))
      have hV : (∑ r ∈ Finset.range N, γ^r*V r) ≤ A*K :=
        (referenceUV_weighted_truncated_convolution_le N γ y d).trans
          (mul_le_mul' ((ENNReal.sum_le_tsum _).trans hA) ih)
      calc
        _ = d 0 + ∑ r ∈ Finset.range N, γ^(r+1)*d (r+1) := by
          unfold D
          rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]
        _ ≤ D₀ + ∑ r ∈ Finset.range N, γ^(r+1)*(t r+C*(U r+V r)) :=
          add_le_add h₀ (Finset.sum_le_sum fun r _ => mul_le_mul' le_rfl (hstep r))
        _ = D₀ + γ*(∑ r ∈ Finset.range N, γ^r*t r) +
            γ*C*((∑ r ∈ Finset.range N, γ^r*U r) + ∑ r ∈ Finset.range N, γ^r*V r) := by
          have heq (r : ℕ) : γ^(r+1)*(t r + C*(U r+V r)) =
              γ*(γ^r*t r)+(γ*C)*(γ^r*U r + γ^r*V r) := by
            rw [pow_succ']
            ring
          simp_rw [heq]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            ← add_assoc]
        _ ≤ _ := (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hsum))
          (mul_le_mul' le_rfl (add_le_add hU hV))).trans hsmall
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le hD

/-- The full weighted convolution inherits the product of the
two summed input bounds. -/
theorem referenceUV_weighted_convolution_tsum_le
    (γ : ℝ≥0∞) (a b : ℕ → ℝ≥0∞) (A B : ℝ≥0∞)
    (hA : (∑' r, γ^r*a r) ≤ A) (hB : (∑' r, γ^r*b r) ≤ B) :
    (∑' r, γ^r * ∑ k ∈ Finset.range (r+1), a k*b (r-k)) ≤ A*B := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => (referenceUV_weighted_truncated_convolution_le N γ a b).trans
    (mul_le_mul' ((ENNReal.sum_le_tsum _).trans hA) ((ENNReal.sum_le_tsum _).trans hB))

/-- Every term of positive total order has at least one factor
of positive order. This keeps the bare term out of the remainder. -/
theorem referenceUV_weighted_positive_convolution_tsum_le
    (γ : ℝ≥0∞) (a : ℕ → ℝ≥0∞) (A B : ℝ≥0∞)
    (hA : (∑' r, γ^r*a r) ≤ A) (hB : (∑' r, γ^(r+1)*a (r+1)) ≤ B) :
    (∑' r, γ^(r+1)*∑ k ∈ Finset.range (r+2), a k*a (r+1-k)) ≤ 2*A*B := by
  let p (k : ℕ) := if k = 0 then 0 else a k
  let E (a b : ℕ → ℝ≥0∞) (r : ℕ) := γ^r * ∑ k ∈ Finset.range (r+1), a k*b (r-k)
  have hp : (∑' r, γ^r*p r) ≤ B := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simpa [p] using hB
  have he (r : ℕ) : E a a (r+1) ≤ E a p (r+1) + E p a (r+1) := by
    unfold E
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul' le_rfl
    refine Finset.sum_le_sum fun k hk => ?_
    by_cases h : k = 0
    · subst k
      simp [p]
    · rw [show p k = a k from if_neg h]
      exact le_add_left le_rfl
  have h (c : ℕ → ℝ≥0∞) : (∑' r, c (r+1)) ≤ ∑' r, c r := by
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    exact le_add_left le_rfl
  calc
    _ ≤ ∑' r, (E a p (r+1) + E p a (r+1)) := ENNReal.tsum_le_tsum he
    _ ≤ (∑' r, E a p r) + ∑' r, E p a r := by
      rw [ENNReal.tsum_add]
      exact add_le_add (h _) (h _)
    _ ≤ A*B + B*A :=
      add_le_add (referenceUV_weighted_convolution_tsum_le γ a p A B hA hp)
        (referenceUV_weighted_convolution_tsum_le γ p a B A hp hA)
    _ = _ := by ring

end TiltedIsing.Impl.RG

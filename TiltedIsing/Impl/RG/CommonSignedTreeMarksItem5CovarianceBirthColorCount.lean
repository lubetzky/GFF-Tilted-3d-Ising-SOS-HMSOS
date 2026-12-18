-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBranchUnits

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreePayment
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedDegree
import Mathlib.Tactic

/-! # Canonical color count with a distinguished covariance factor -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_mixedBranch_birth_strict_margin {b cΓ : ℝ} (hb : 0 < b)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
    let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
    a / (24 / 25) + 4 * (θ / (24 / 25)) ≤ 1 := by
  intro a θ
  have ha : a ≤ 3 / 4 := by
    have hroot : (4 / 3 : ℝ) ≤ Real.sqrt (2 * (95 / 96 : ℝ)) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    unfold a
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hroot])
  have hinflate : Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) ≤ 2 :=
    (Real.sqrt_le_sqrt (show (97 / 96 : ℝ) / (95 / 96) ≤ 2 ^ 2 by norm_num)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hθ : 4 * θ ≤ 2 * (4 * (Real.sqrt cΓ / b)) := by
    unfold θ
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right hinflate (by positivity)
  linarith only [ha, hθ, hdegree]

private theorem item5_covarianceBirth_count_le_totalDegree {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (hk : r - 1 ≤ d.pairs) :
    (r - 1) + (d.pairs - (r - 1)) ^ 2 ≤ (1 + ∑ i, (d.degree i + 2)) ^ 2 := by
  rw [d.total_degree]
  have hres : d.pairs - (r - 1) ≤ d.pairs := Nat.sub_le ..
  have hq : d.pairs + d.pairs ^ 2 ≤ (d.pairs + 1) ^ 2 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  exact (Nat.add_le_add hk (Nat.pow_le_pow_left hres 2)).trans
    (hq.trans (Nat.pow_le_pow_left (by omega) 2))

open Classical in
/-- The original number of tree lines plus the number of residual cofactor
choices is absorbed by a single strict degree payment in the mixed color
sum. The same constant applies at every arity and ordered source allocation. -/
theorem item5_covarianceBirth_colorCount
    {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℕ}, 2 ≤ r → ∀ (e : SourceWord) (owner : Fin e.length → Fin r)
        (s c₁ : ℝ), 0 < s → 0 ≤ c₁ →
        ∀ (A : (i : Fin r) → (f : ℕ) → (Fin f → JetLeg) → ℝ), (∀ i f l, 0 ≤ A i f l) →
        let B (i : Fin r) (f : ℕ) (l : Fin f → JetLeg) :=
          s ^ (subword e owner i).length * A i f l
        let a := 1 / Real.sqrt (2 * (95 / 96 : ℝ))
        let θ := Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)
        let lam := c₁ / cΓ
        let alloc := ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
          ((e.length.factorial : ℝ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℝ)))
        (∀ i, wickSineLabelActivity b s (B i) < ⊤) →
        (∑' d : JetKernelOneStepColorDatum r, if r - 1 ≤ d.pairs then
          alloc * ENNReal.ofReal
            (((r - 1 + (d.pairs - (r - 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d a θ lam *
              ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
                sineBranchDegreeWeight b s (d.degree i + 2) * B i (d.degree i + 2) l else 0)
          else 0) ≤
          alloc * (ENNReal.ofReal (C * (4 / ((r : ℝ) * (r - 1 : ℕ)) *
            lam ^ (r - 1) * (1 / 2 : ℝ) ^ r)) * ∏ i, wickSineLabelActivity b s (B i)) := by
  classical
  obtain ⟨C, hC, hpay⟩ := item4_polynomial_paid_by_degree_reserve 2
    (show (0 : ℝ) < 24 / 25 by norm_num) (show (24 / 25 : ℝ) < 1 by norm_num)
  refine ⟨C, hC, ?_⟩
  intro r hr e owner s c₁ hs h₁ A hA B a θ lam alloc hfinite
  let ρ : ℝ := 24 / 25
  have hρ : 0 < ρ := by norm_num [ρ]
  have ha : 0 ≤ a := by unfold a; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hlam : 0 ≤ lam := div_nonneg h₁ hΓ.le
  have hB (i f l) : 0 ≤ B i f l := mul_nonneg (pow_nonneg hs.le _) (hA i f l)
  let P (d : JetKernelOneStepColorDatum r) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
      sineBranchDegreeWeight b s (d.degree i + 2) * B i (d.degree i + 2) l else 0
  have hP (d) : 0 ≤ P d := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro l _
    split_ifs
    · have := hB i (d.degree i + 2) l
      unfold sineBranchDegreeWeight
      positivity
    · exact le_rfl
  let w (d : JetKernelOneStepColorDatum r) := sineBranchWeight d (a / ρ) (θ / ρ) lam
  have hw (d) : 0 ≤ w d := by
    unfold w sineBranchWeight
    positivity
  have hweight (d) : sineBranchWeight d a θ lam = w d * ρ ^ ∑ i, (d.degree i + 2) := by
    have h := item4_sineBranchWeight_degree_payment d (a / ρ) (θ / ρ) lam ρ
    have hqa : ρ * (a / ρ) = a := by rw [mul_comm, div_mul_cancel₀ _ hρ.ne']
    have hqθ : ρ * (θ / ρ) = θ := by rw [mul_comm, div_mul_cancel₀ _ hρ.ne']
    rw [hqa, hqθ, Finset.prod_pow_eq_pow_sum] at h
    exact h
  have hpoint (d) (hk : r - 1 ≤ d.pairs) :
      ((r - 1 + (d.pairs - (r - 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d a θ lam * P d ≤
        C * (w d * P d) := by
    let N := ∑ i, (d.degree i + 2)
    have hcount : ((r - 1 + (d.pairs - (r - 1)) ^ 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by
      have h : r - 1 + (d.pairs - (r - 1)) ^ 2 ≤ (N + 1) ^ 2 := by
        rw [Nat.add_comm N 1]
        exact item5_covarianceBirth_count_le_totalDegree d hk
      exact_mod_cast h
    have hpaid := (mul_le_mul_of_nonneg_right hcount (pow_nonneg hρ.le N)).trans (hpay N)
    rw [one_pow, mul_one] at hpaid
    rw [hweight]
    calc
      _ = (w d * P d) * (((r - 1 + (d.pairs - (r - 1)) ^ 2 : ℕ) : ℝ) * ρ ^ N) := by ring
      _ ≤ (w d * P d) * C := mul_le_mul_of_nonneg_left hpaid (mul_nonneg (hw d) (hP d))
      _ = _ := mul_comm _ _
  have hcount := sineBranch_count_le_of_labelActivities hr (a / ρ) (θ / ρ) lam b s
    (div_nonneg ha hρ.le) (div_nonneg hθ hρ.le) hlam hb hs
    (item5_mixedBranch_birth_strict_margin hb hdegree) B hB hfinite
  have hsum := ENNReal.tsum_le_tsum (f := fun d : JetKernelOneStepColorDatum r =>
    if r - 1 ≤ d.pairs then alloc * ENNReal.ofReal
      (((r - 1 + (d.pairs - (r - 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight d a θ lam * P d) else 0)
    (g := fun d => alloc * (ENNReal.ofReal C * ENNReal.ofReal (w d * P d)))
    (fun d => by
      split_ifs with hk
      · rw [← ENNReal.ofReal_mul hC.le]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hpoint d hk)) _
      · exact zero_le)
  refine hsum.trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le]
  exact mul_le_mul_right ((mul_le_mul_right hcount _).trans_eq (mul_assoc ..).symm) _

end TiltedIsing.Impl.RG.Packet3

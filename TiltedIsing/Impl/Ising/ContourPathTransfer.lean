-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Contour path transfer operator

The unrestricted ordered-walk majorant in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Each extra
step contributes the transfer weight; repetitions are retained. The factor
2 in the window sum counts the two starting colors. This is the analytic
step, separate from the switching/deletion probability comparison.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Sum of weights of all ordered continuation walks of length n, starting
at i. For n=0 the continuation is empty and has weight 1 (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourWalkSum {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 1
  | n + 1, i => ∑ j, T i j * contourWalkSum T n j

/-- Transfer contraction bounds every ordered-walk level by κ^n m. -/
theorem contourWalkSum_le {ι : Type*} [Fintype ι] (T : ι → ι → ℝ)
    (m : ι → ℝ) (κ : ℝ) (hT : ∀ i j, 0 ≤ T i j) (hm : ∀ i, 1 ≤ m i)
    (hκ : 0 ≤ κ) (hbudget : ∀ i, (∑ j, T i j * m j) ≤ κ * m i) :
    ∀ n i, 0 ≤ contourWalkSum T n i ∧ contourWalkSum T n i ≤ κ ^ n * m i := by
  intro n
  induction n with
  | zero => intro i; simpa [contourWalkSum] using And.intro (by norm_num : (0 : ℝ) ≤ 1) (hm i)
  | succ n ih =>
    intro i
    refine ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hT i j) (ih j).1), ?_⟩
    calc
      contourWalkSum T (n + 1) i ≤ ∑ j, T i j * (κ ^ n * m j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (hT i j)
      _ = κ ^ n * ∑ j, T i j * m j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ κ ^ n * (κ * m i) := mul_le_mul_of_nonneg_left (hbudget i) (pow_nonneg hκ n)
      _ = κ ^ (n + 1) * m i := by rw [pow_succ]; ring

/-- Weighted walks rooted at fillings meeting the finite window, including
both choices of starting color (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourWindowPathLevel {ι V : Type*} [Fintype ι]
    (T : ι → ι → ℝ) (w : ι → ℝ) (hits : V → ι → Prop)
    (A : Finset V) (n : ℕ) : ℝ :=
  2 * ∑ v ∈ A, ∑ i, if hits v i then w i * contourWalkSum T n i else 0

/-- The transfer-operator numerical path estimate of the proof of Proposition 6.25 [`prop:ising-contour-kernel`],
from the ancestor and fixed-cube budgets. No path simplicity or terminal
constraint is imposed, so the series retains all repeated contour types. -/
theorem contourPathWeightBound_of_budgets {ι V : Type*} [Fintype ι]
    (T : ι → ι → ℝ) (w m : ι → ℝ) (hits : V → ι → Prop)
    (A : Finset V) (κ η : ℝ) (hT : ∀ i j, 0 ≤ T i j)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 1 ≤ m i) (hκ : 0 ≤ κ) (hκ' : κ < 1)
    (hη : 0 ≤ η) (hancestor : ∀ i, (∑ j, T i j * m j) ≤ κ * m i)
    (hfilling : ∀ v ∈ A, (∑ i, if hits v i then w i * m i else 0) ≤ η) :
    Summable (contourWindowPathLevel T w hits A) ∧
      (∑' n, contourWindowPathLevel T w hits A n) ≤
        2 * (A.card : ℝ) * η / (1 - κ) := by
  have hi := contourWalkSum_le T m κ hT hm hκ hancestor
  let D : ℝ := 2 * (A.card : ℝ) * η
  have hlevel (n : ℕ) : 0 ≤ contourWindowPathLevel T w hits A n ∧
      contourWindowPathLevel T w hits A n ≤ D * κ ^ n := by
    constructor
    · unfold contourWindowPathLevel
      apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact mul_nonneg (hw i) (hi n i).1
        · rfl
    · calc
        _ ≤ 2 * ∑ v ∈ A, ∑ i, if hits v i then w i * (κ ^ n * m i) else 0 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro v hv
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact mul_le_mul_of_nonneg_left (hi n i).2 (hw i)
          · rfl
        _ = 2 * (κ ^ n * ∑ v ∈ A, ∑ i, if hits v i then w i * m i else 0) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> ring
        _ ≤ 2 * (κ ^ n * ∑ _v ∈ A, η) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun v hv => hfilling v hv) (pow_nonneg hκ n)
        _ = D * κ ^ n := by simp [D]; ring
  have hmajor : Summable (fun n : ℕ => D * κ ^ n) :=
    (summable_geometric_of_lt_one hκ hκ').mul_left D
  have hs : Summable (contourWindowPathLevel T w hits A) :=
    hmajor.of_nonneg_of_le (fun n => (hlevel n).1) (fun n => (hlevel n).2)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, D * κ ^ n := hs.tsum_le_tsum (fun n => (hlevel n).2) hmajor
    _ = D * (1 - κ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hκ hκ']
    _ = _ := by rw [div_eq_mul_inv]

end
end TiltedIsing.Impl.Ising
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineTaggedActivity
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranching

import Mathlib.Tactic

/-! # Counting positive complete-label branching masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Canonical colors partition positive child label masses. A label at an
occurrence determines its color, even when several occurrences have the
same position. -/
theorem sineBranch_color_partition {r : ℕ}
    (d e : Fin r → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) e)
    (A : (i : Fin r) → (Fin (d i + 2) → JetLeg) → ℝ)
    (hA : ∀ i a, 0 ≤ A i a) :
    (∑ c : JetKernelOneStepColorFiber d e S, ∏ i,
      ∑ a, if jetKernelOneStepWordColorMask (c.val i) a then A i a else 0) ≤
      ∏ i, ∑ a, A i a := by
  let F (c : (i : Fin r) → Fin (d i + 2) → Bool) :=
    ∏ i, ∑ a, if jetKernelOneStepWordColorMask (c i) a then A i a else 0
  change (∑ c : JetKernelOneStepColorFiber d e S, F c.val) ≤ _
  calc
    _ ≤ ∑ c, F c := by
      exact Finset.sum_le_sum_of_injOn Subtype.val
        (fun _ _ _ _ h => Subtype.ext h) (by simp)
        (fun _ _ => le_rfl)
        (fun c _ _ => Finset.prod_nonneg (fun i _ =>
          Finset.sum_nonneg (fun a _ => by split_ifs <;> first | exact hA i a | exact le_rfl)))
    _ = _ := by
      unfold F
      rw [← Fintype.prod_sum (fun (i : Fin r) (c : Fin (d i + 2) → Bool) =>
        ∑ a, if jetKernelOneStepWordColorMask c a then A i a else 0)]
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      let color : Fin (d i + 2) → Bool := fun j => decide ((a j).1.val % 2 = 0)
      have hm (c : Fin (d i + 2) → Bool) : jetKernelOneStepWordColorMask c a ↔ c = color := by
        constructor
        · intro hc
          funext j
          cases h : c j
          · have hn : ¬ (a j).1.val % 2 = 0 := by
              intro hj
              have he := (hc j).mp hj
              simp [h] at he
            simp [color, hn]
          · have hp : (a j).1.val % 2 = 0 := (hc j).mpr h
            simp [color, hp]
        · rintro rfl j
          simp [color]
      simp only [hm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The positive branching majorant after the complete-label sums.
The occurrence assignments and the sibling factorial use the one-step counting weights. -/
@[expose] noncomputable def sineBranchWeight {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (a τ lam : ℝ) : ℝ :=
  (4 * lam ^ (r - 1) / (r.factorial : ℝ)) *
    (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
    ∏ i, a ^ (d.retained i) * τ ^ (d.degree i + 2 - d.retained i)

private theorem sineBranchColorDegree_le {r : ℕ}
    (d : Fin r → ℕ) (a τ lam : ℝ) (M : Fin r → ℝ)
    (F : (e : {e // e ∈ jetKernelOneStepRetainedBox d}) →
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) →
      JetKernelOneStepColorFiber d e.val S → ℝ)
    (hpartition : ∀ e S, (∑ b, F e S b) ≤ ∏ i, M i)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    let c := 4 * lam ^ (r - 1) / (r.factorial : ℝ)
    let W (e : Fin r → ℕ) :=
      c * (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
        ∏ i, a ^ (e i) * τ ^ (d i + 2 - e i)
    (∑ e, ∑ S, ∑ b, W e.val * F e S b) ≤
      jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, M i := by
  intro c W
  let G (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) := W e.val * F e S b
  have hW (e : Fin r → ℕ) : 0 ≤ W e := by dsimp [W, c]; positivity
  change (∑ e, ∑ S, ∑ b, G e S b) ≤ _
  let E := jetKernelOneStepRetainedBox d
  have hfixed (e : {e // e ∈ E}) :
      (∑ S, ∑ b, G e S b) ≤
        W e.val * (∏ i, ((d i + 2).choose (e.val i) : ℝ)) * ∏ i, M i := by
    calc
      _ ≤ ∑ _S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
            W e.val * ∏ i, M i := by
        apply Finset.sum_le_sum
        intro S _
        exact (Finset.mul_sum ..).symm.le.trans
          (mul_le_mul_of_nonneg_left (hpartition e S) (hW _))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          jetKernelOneStepSelections_card, Nat.cast_prod]
        ring
  apply (Finset.sum_le_sum fun e _ => hfixed e).trans_eq
  unfold jetKernelOneStepCountedBranching
  change _ = c * (∑ e ∈ E, _) * _
  rw [← Finset.sum_coe_sort E, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  have hprod' :
      (∏ i, ((d i + 2).choose (e.val i) : ℝ) * a ^ e.val i * τ ^ (d i + 2 - e.val i)) =
        (∏ i, ((d i + 2).choose (e.val i) : ℝ)) *
        ∏ i, a ^ e.val i * τ ^ (d i + 2 - e.val i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_assoc]
  rw [hprod']
  dsimp only [W]
  ring

private theorem sineBranch_reindex {r : ℕ} (hr : 0 < r) (a τ lam : ℝ)
    (F : JetKernelOneStepColorDatum r → ℝ) :
    (∑' z : JetKernelOneStepColorDatum r, ENNReal.ofReal (sineBranchWeight z a τ lam * F z)) =
      ∑' d : Fin r → ℕ, ∑ e : {e // e ∈ jetKernelOneStepRetainedBox d}, ∑ S,
        ∑ b : JetKernelOneStepColorFiber d e.val S,
          ENNReal.ofReal (sineBranchWeight (jetKernelOneStepDatumOfFiber hr d e.val S b)
            a τ lam * F (jetKernelOneStepDatumOfFiber hr d e.val S b)) := by
  rw [← (jetKernelOneStepCanonicalEquiv hr).symm.tsum_eq]
  simp only [JetKernelOneStepCanonicalIndex, ENNReal.tsum_sigma']
  simp only [tsum_fintype]
  rfl

private theorem sineBranch_colorDegree_ennreal_le {r : ℕ} (hr : 0 < r)
    (d : Fin r → ℕ) (a τ lam : ℝ) (M : Fin r → ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (F : JetKernelOneStepColorDatum r → ℝ) (hF : ∀ d, 0 ≤ F d)
    (hpartition : ∀ e S, (∑ b : JetKernelOneStepColorFiber d e S,
      F (jetKernelOneStepDatumOfFiber hr d e S b)) ≤ ∏ i, M i) :
    (∑ e : {e // e ∈ jetKernelOneStepRetainedBox d}, ∑ S,
      ∑ b : JetKernelOneStepColorFiber d e.val S,
        ENNReal.ofReal (sineBranchWeight (jetKernelOneStepDatumOfFiber hr d e.val S b)
          a τ lam * F (jetKernelOneStepDatumOfFiber hr d e.val S b))) ≤
      ENNReal.ofReal (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, M i) := by
  let W (e : Fin r → ℕ) :=
    (4 * lam ^ (r - 1) / (r.factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, a ^ (e i) * τ ^ (d i + 2 - e i)
  let G (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) :=
    W e.val * F (jetKernelOneStepDatumOfFiber hr d e.val S b)
  change (∑ e, ∑ S, ∑ b, ENNReal.ofReal (G e S b)) ≤ _
  have hW e : 0 ≤ W e := by dsimp only [W]; positivity
  have hG e S b : 0 ≤ G e S b := mul_nonneg (hW _) (hF _)
  have hfinite :
      (∑ e, ∑ S, ∑ b, ENNReal.ofReal (G e S b)) =
      ENNReal.ofReal (∑ e, ∑ S, ∑ b, G e S b) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hG e S b)))]
    apply Finset.sum_congr rfl
    intro e _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hG e S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact (ENNReal.ofReal_sum_of_nonneg (fun b _ => hG e S b)).symm
  rw [hfinite]
  exact ENNReal.ofReal_le_ofReal (sineBranchColorDegree_le d a τ lam M
    (fun e S b => F (jetKernelOneStepDatumOfFiber hr d e.val S b))
    (fun e S => hpartition e.val S) ha hτ hlam)

private theorem sineBranch_degree_series_le {r : ℕ} (hr : 2 ≤ r)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (M : Fin r → ℕ → ℝ) (hM : ∀ i d, 0 ≤ M i d) (hMs : ∀ i, Summable (M i)) :
    (∑' d : Fin r → ℕ, ENNReal.ofReal
      (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, M i (d i))) ≤
      ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, ∑' d, M i d) := by
  let B (d : Fin r → ℕ) := jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam *
    ∏ i, M i (d i)
  let C := 4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hP (d : Fin r → ℕ) : 0 ≤ ∏ i, M i (d i) :=
    Finset.prod_nonneg (fun i _ => hM i _)
  have hprod := jetKernelOneStep_dependent_product_rows M (fun i => ∑' d, M i d)
    hM hMs (fun _ => le_rfl)
  change (∑' d, ENNReal.ofReal (B d)) ≤ ENNReal.ofReal (C * ∏ i, ∑' d, M i d)
  calc
    _ ≤ ∑' d : Fin r → ℕ, ENNReal.ofReal (C * ∏ i, M i (d i)) := by
      apply ENNReal.tsum_le_tsum
      intro d
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (jetKernelOneStep_counted_branching_reserve (fun i => d i + 2) hr a τ lam ha hτ hlam hreserve) (hP d))
    _ = ENNReal.ofReal (C * ∑' d : Fin r → ℕ, ∏ i, M i (d i)) := by
      simp only [ENNReal.ofReal_mul hC, ENNReal.tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg hP hprod.1]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hprod.2 hC)

/-- Sum a positive color-fiber majorant over canonical branching data.
The count is applied to masses already summed over the complete child
words, and is independent of the primitive spatial realization. -/
theorem sineBranchWeight_tsum_le_of_partition {r : ℕ} (hr : 2 ≤ r)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (M : Fin r → ℕ → ℝ) (hM : ∀ i d, 0 ≤ M i d) (hMs : ∀ i, Summable (M i))
    (F : JetKernelOneStepColorDatum r → ℝ) (hF : ∀ d, 0 ≤ F d)
    (hpartition : ∀ d e S,
      (∑ b : JetKernelOneStepColorFiber d e S,
        F (jetKernelOneStepDatumOfFiber (by omega : 0 < r) d e S b)) ≤
        ∏ i, M i (d i)) :
    (∑' z : JetKernelOneStepColorDatum r, ENNReal.ofReal (sineBranchWeight z a τ lam * F z)) ≤
      ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, ∑' d, M i d) := by
  refine (sineBranch_reindex (by omega) a τ lam F).le.trans ?_
  refine le_trans (ENNReal.tsum_le_tsum (fun d =>
    sineBranch_colorDegree_ennreal_le (by omega) d a τ lam (fun i => M i (d i))
      ha hτ hlam F hF (hpartition d))) ?_
  exact sineBranch_degree_series_le hr a τ lam ha hτ hlam hreserve M hM hMs

end TiltedIsing.Impl.RG.Packet3

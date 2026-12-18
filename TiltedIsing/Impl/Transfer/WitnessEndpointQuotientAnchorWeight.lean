-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # The absolute insertion anchor in the quotient BBF weight -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Adding the insertion site to the retained spatial row costs at most
one line weight, from that site to the chosen pivot of the marked word.
The remaining factors are the original child and tree-line weights
on the finite quotient (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchorWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : Fin (a.words root).length)
    (z : Fin (q + q + n) → JetLeg × Q[Γ]) (anchor : Q[Γ])
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) :
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (Fin.cons anchor (fun i => (z (Fin.natAdd (q + q) i)).2)) ≤
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - (z ((a.words root).get pivot)).2) *
        ((∏ v, (s ^ 2)⁻¹ *
          finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z ((a.words v).get j)).2)) *
          finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z) := by
  let metric := finiteVolumeJetPseudoMetric Γ
  let y (j : Fin (q + q + n)) := (z j).2
  let p := y ((a.words root).get pivot)
  let b (k : Fin h.1.val.toList.length) :=
    Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))
  let w (k : Fin h.1.val.toList.length) :=
    Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))
  let D (v : Fin (r + 1)) := Real.sqrt (s * Metric.diam (Set.range (fun j => y ((a.words v).get j))))
  let L (k : Fin h.1.val.toList.length) := Real.sqrt (s * dist (y (b k)) (y (w k)))
  let S := (∑ v, D v) + ∑ k, L k
  have hS : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hp : p ∈ Set.range y := Set.mem_range_self _
  have hdiam : Metric.diam (Set.range y) ≤ S ^ 2 / s := by
    apply Metric.diam_le_of_forall_dist_le (div_nonneg (sq_nonneg _) hs.le)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hij : Real.sqrt (s * dist (y i) (y j)) ≤ S :=
      jetBBF_metric_winding_charge a h root y s (dist (y i) (y j)) hs.le i j le_rfl
    apply (le_div_iff₀ hs).mpr
    calc
      dist (y i) (y j) * s = (Real.sqrt (s * dist (y i) (y j))) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hs.le dist_nonneg), mul_comm]
      _ ≤ S ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hij 2
  let out : Fin (n + 1) → Q[Γ] := Fin.cons anchor (fun i => y (Fin.natAdd (q + q) i))
  have hsub : Set.range out ⊆ insert anchor (Set.range y) := by
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (Set.mem_insert _ _) (fun j => Set.mem_insert_of_mem _ (Set.mem_range_self _)) i
  have hanchor : Metric.diam (Set.range out) ≤ dist anchor p + Metric.diam (Set.range y) := by
    refine (Metric.diam_mono hsub ((Set.finite_range y).insert _).isBounded).trans ?_
    apply Metric.diam_le_of_forall_dist_le (add_nonneg dist_nonneg Metric.diam_nonneg)
    intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with huEq | huRange
    · rcases Set.mem_insert_iff.mp hv with hvEq | hvRange
      · rw [huEq, hvEq, dist_self]
        positivity
      · rw [huEq]
        exact (dist_triangle _ p _).trans
          (add_le_add_right (Metric.dist_le_diam_of_mem (Set.finite_range y).isBounded hp hvRange) _)
    · rcases Set.mem_insert_iff.mp hv with hvEq | hvRange
      · rw [hvEq, dist_comm u anchor]
        exact (dist_triangle _ p _).trans
          (add_le_add_right (Metric.dist_le_diam_of_mem (Set.finite_range y).isBounded hp huRange) _)
      · exact (Metric.dist_le_diam_of_mem (Set.finite_range y).isBounded huRange hvRange).trans
          (le_add_of_nonneg_left dist_nonneg)
  have hsplit : Real.sqrt (s * Metric.diam (Set.range out)) ≤ Real.sqrt (s * dist anchor p) + S := by
    have h := mul_le_mul_of_nonneg_left (hanchor.trans (add_le_add_right hdiam (dist anchor p))) hs.le
    rw [mul_add, mul_comm s (S ^ 2 / s), div_mul_cancel₀ _ hs.ne'] at h
    have hroot := Real.sq_sqrt (mul_nonneg hs.le (dist_nonneg (x := anchor) (y := p)))
    have hout := Real.sq_sqrt (mul_nonneg hs.le (Metric.diam_nonneg (s := Set.range out)))
    have hcross := mul_nonneg (Real.sqrt_nonneg (s * dist anchor p)) hS
    nlinarith [Real.sqrt_nonneg (s * dist anchor p), Real.sqrt_nonneg (s * Metric.diam (Set.range out))]
  have hweight : finiteVolumeJetBBFPositionWeight Γ κ s out ≤
      finiteVolumeJetBBFLineWeight Γ κ s (anchor - p) *
        ((∏ v, finiteVolumeJetBBFPositionWeight Γ κ s (fun j => y ((a.words v).get j))) *
          ∏ k, finiteVolumeJetBBFLineWeight Γ κ s (y (b k) - y (w k))) := by
    simp only [finiteVolumeJetBBFPositionWeight, finiteVolumeJetBBFLineWeight,
      finiteVolumeJetDiameter_eq_diam, ← Finset.mul_sum, ← Real.exp_sum, ← Real.exp_add,
      Real.exp_le_exp]
    change κ * Real.sqrt (s * Metric.diam (Set.range out)) ≤
      κ * Real.sqrt (s * dist anchor p) + (κ * (∑ v, D v) + κ * ∑ k, L k)
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hsplit hκ
  let W := ∏ v, finiteVolumeJetBBFPositionWeight Γ κ s (fun j => y ((a.words v).get j))
  let E := ∏ k, finiteVolumeJetBBFLineWeight Γ κ s (y (b k) - y (w k))
  have hscale : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  refine (mul_le_mul_of_nonneg_left hweight (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
  simp only [finiteVolumeJetBBFHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change (s ^ 2)⁻¹ * (finiteVolumeJetBBFLineWeight Γ κ s (anchor - p) * (W * E)) =
    finiteVolumeJetBBFLineWeight Γ κ s (anchor - p) *
      (((s ^ 2)⁻¹ ^ (r + 1) * W) * ((s ^ 2) ^ r * E))
  linear_combination -(finiteVolumeJetBBFLineWeight Γ κ s (anchor - p) * W * E) * hscale

end TiltedIsing.Impl.Transfer

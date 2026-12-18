-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Residual BBF differences charged to the changed marked slots -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

private theorem witnessEndpoint_gramDet_sub_le_sum_rows
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A A' B : Fin n → H) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖(Matrix.of fun i j => ⟪A' i, B j⟫_ℂ).det -
      (Matrix.of fun i j => ⟪A i, B j⟫_ℂ).det‖ ≤ ∑ i, ‖A' i - A i‖ := by
  classical
  let gram (L : Fin n → H) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j => ⟪L i, B j⟫_ℂ
  let mix (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then A' i else A i
  have hm (s : Finset (Fin n)) (i : Fin n) : ‖mix s i‖ ≤ 1 := by
    dsimp only [mix]
    split_ifs <;> first | exact hA _ | exact hA' _
  have hchange (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
      ‖(gram (mix (insert i s))).det - (gram (mix s)).det‖ ≤ ‖A' i - A i‖ := by
    let L := mix s
    let D := Function.update L i (A' i - A i)
    have hrow (u : H) : gram (Function.update L i u) =
        (gram L).updateRow i (fun j => ⟪u, B j⟫_ℂ) := by
      ext k j
      by_cases hk : k = i
      · subst k
        simp [gram]
      · simp [gram, Function.update_of_ne hk, Matrix.updateRow_ne hk]
    have hmix : mix (insert i s) = Function.update L i (A' i) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [mix]
      · simp [L, mix, hk]
    have hbase : Function.update L i (A i) = L := by
      rw [← show L i = A i by simp [L, mix, hi], Function.update_eq_self]
    have hsplit : (gram (mix (insert i s))).det =
        (gram D).det + (gram L).det := by
      rw [hmix, hrow, show (fun j => ⟪A' i, B j⟫_ℂ) =
          (fun j => ⟪A' i - A i, B j⟫_ℂ) + (fun j => ⟪A i, B j⟫_ℂ) by
            funext j
            simp,
        Matrix.det_updateRow_add, ← hrow, ← hrow, hbase]
    rw [hsplit, add_sub_cancel_right]
    refine (gramHadamardNode n D B).trans ?_
    have hright : (∏ j, ‖B j‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hB j
    have hleft : (∏ k, ‖D k‖) ≤ ‖A' i - A i‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => ‖D k‖) (Finset.mem_univ i)]
      simp only [D, Function.update_self]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      exact hm s k
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _) hright).trans hleft
  have hbound (s : Finset (Fin n)) :
      ‖(gram (mix s)).det - (gram A).det‖ ≤ ∑ i ∈ s, ‖A' i - A i‖ := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,
        ← sub_add_sub_cancel (gram (mix (insert i s))).det (gram (mix s)).det (gram A).det]
      exact (norm_add_le _ _).trans (add_le_add (hchange s i hi) ih)
  simpa [gram, mix] using hbound Finset.univ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The residual BBF difference can be charged to
each changed black Gram vector separately, while the white vectors
are fixed. Interpolation tensors the two black vectors with the same
unit vector. Unchanged slots have zero cost, and no extra factor in
the number of unshifted residual contractions is needed. -/
theorem witnessEndpoint_residualIntegral_sub_le_sum_slots
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (edges : Finset (ForestPair V)) (black white : Fin q → V)
    (hedges : edges ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q edges.toList.length)
    (A A' B : Fin q → H)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hA' : ∀ i, ‖A' i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    let R (L : Fin q → H) := ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix edges black white (fun i j => ⟪L i, B j⟫_ℂ) t h).det
    ‖R A' - R A‖ ≤ ∑ i : Fin (q - edges.toList.length),
      ‖A' (contractionResidualBlack h i) - A (contractionResidualBlack h i)‖ := by
  classical
  intro R
  let cube := Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1)
  let finiteCube : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let M (L : Fin q → H) t :=
    wickResidualMatrix edges black white (fun i j => ⟪L i, B j⟫_ℂ) t h
  have hpoint (t : edges → ℝ) : ‖(M A' t).det - (M A t).det‖ ≤
      ∑ i : Fin (q - edges.toList.length),
        ‖A' (contractionResidualBlack h i) - A (contractionResidualBlack h i)‖ := by
    let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) edges
    let p := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) edges t
    obtain ⟨u, hu, hunit⟩ := forestInterpolation_tensor_gram (H := H) G p
    let l := contractionResidualBlack h
    let r := contractionResidualWhite h
    let left (L : Fin q → H) i := L (l i) ⊗ₜ[ℂ] u (black (l i))
    let right j := B (r j) ⊗ₜ[ℂ] u (white (r j))
    have heq (L : Fin q → H) :
        M L t = Matrix.of (fun i j => ⟪left L i, right j⟫_ℂ) := by
      ext i j
      change _ = ⟪L (l i) ⊗ₜ[ℂ] u (black (l i)), B (r j) ⊗ₜ[ℂ] u (white (r j))⟫_ℂ
      rw [hu]
      exact mul_comm _ _
    rw [heq, heq]
    refine (witnessEndpoint_gramDet_sub_le_sum_rows (left A) (left A') right
      (fun i => by simpa [left, TensorProduct.norm_tmul, hunit] using hA (l i))
      (fun i => by simpa [left, TensorProduct.norm_tmul, hunit] using hA' (l i))
      (fun j => by simpa [right, TensorProduct.norm_tmul, hunit] using hB (r j))).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [show left A' i - left A i = (A' (l i) - A (l i)) ⊗ₜ[ℂ] u (black (l i)) by
      simp only [left, TensorProduct.sub_tmul],
      hunit]
  have hi (L : Fin q → H) : IntegrableOn (fun t => (M L t).det) cube := by
    exact (integrableOn_contractionHistoryMinor hedges black white (fun i j => ⟪L i, B j⟫_ℂ) h).congr_fun_ae
      (Filter.Eventually.of_forall fun t => eval_contractionHistoryMinor edges black white _ t h)
  change ‖(∫ t in cube, (M A' t).det) - ∫ t in cube, (M A t).det‖ ≤ _
  rw [← integral_sub (hi A') (hi A)]
  have hnorm := norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
    (Filter.Eventually.of_forall hpoint)
  simpa [cube, Real.volume_Icc_pi, Measure.real] using hnorm

end TiltedIsing.Impl.Transfer

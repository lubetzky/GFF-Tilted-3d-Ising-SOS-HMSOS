-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeDeltaPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLeftPatch
import Mathlib.Tactic

/-! # A bordered pressure estimate for the hard column mix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace ComplexConjugate

private theorem euclidean_norm_le_sum {J : Type*} [Fintype J] (x : EuclideanSpace ℂ J) :
    ‖x‖ ≤ ∑ j, ‖x j‖ := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

/-- Use the delta determinant bound on the left-patched matrix
from which the actual minor was deleted. The border costs only the
deleted slots. The hypothesis concerns Gram vectors of the stencil
remainder on the full matrix, prior to taking any minor. -/
theorem vacuumFirstChange_borderedMinor_le_of_deltaGram
    {I J K V X Y H : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq X] [DecidableEq Y]
    [Nonempty V] [Nonempty X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (rows cols : I ⊕ J ≃ K) (C A : Matrix K K ℂ)
    (g : SimpleGraph V) (h : Sym2 V → ℝ) (b w : K → V)
    (x z : K → X) (π : X → Y) (keep : K → Bool)
    (a c : K → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hc : ∀ j, ‖c j‖ ≤ 1)
    (U W : K → H) {B : ℝ} (hB : ∀ k, (∑ i, ‖A i k‖) ≤ B) :
    let same (i j : K) := if keep j then decide (x i = z j) else decide (π (x i) = π (z j))
    (∀ i j, (A * C) i j =
      a i * (if same i j then (forestInterpolation g h (b i) (w j) : ℂ) else 0) * c j + ⟪U i,W j⟫_ℂ) →
    ‖(C.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det‖ * ‖A.det‖ ≤
      ((∏ i, (1 + ‖U i‖)) * ∏ j, (1 + ‖W j‖)) *
        Real.exp ((B+1) * Fintype.card J) * (4 : ℝ)^Fintype.card J := by
  classical
  intro same hG
  let E : Matrix K J ℂ := fun i j => if i = rows (.inr j) then 1 else 0
  let F : Matrix J K ℂ := fun i j => if j = cols (.inr i) then 1 else 0
  let L : Matrix (K ⊕ J) (K ⊕ J) ℂ := fromBlocks (A * C) (A * E) F 0
  let e := (Fintype.equivFin (K ⊕ J)).symm
  let B₀ := EuclideanSpace ℂ J
  let S (i : K) : B₀ := WithLp.toLp 2 fun k => conj (A i (rows (.inr k)))
  let R (j : K) : B₀ := WithLp.toLp 2 fun k => if j = cols (.inr k) then 1 else 0
  let δ (j : J) : B₀ := EuclideanSpace.single j 1
  let P : K ⊕ J → WithLp 2 (H × WithLp 2 (B₀ × B₀))
    | .inl i => WithLp.toLp 2 (U i, WithLp.toLp 2 (S i, 0))
    | .inr i => WithLp.toLp 2 (0, WithLp.toLp 2 (0, δ i))
  let Q : K ⊕ J → WithLp 2 (H × WithLp 2 (B₀ × B₀))
    | .inl j => WithLp.toLp 2 (W j, WithLp.toLp 2 (0, R j))
    | .inr j => WithLp.toLp 2 (0, WithLp.toLp 2 (δ j, 0))
  let b' := Sum.elim b (fun _ : J => Classical.choice ‹Nonempty V›)
  let w' := Sum.elim w (fun _ : J => Classical.choice ‹Nonempty V›)
  let x' := Sum.elim x (fun _ : J => Classical.choice ‹Nonempty X›)
  let z' := Sum.elim z (fun _ : J => Classical.choice ‹Nonempty X›)
  let keep' := Sum.elim keep (fun _ : J => false)
  let a' := Sum.elim a (fun _ : J => 0)
  let c' := Sum.elim c (fun _ : J => 0)
  have ha' (i : K ⊕ J) : ‖a' i‖ ≤ 1 := by cases i <;> simp [a',ha]
  have hc' (j : K ⊕ J) : ‖c' j‖ ≤ 1 := by cases j <;> simp [c',hc]
  let Delta : Matrix (K ⊕ J) (K ⊕ J) ℂ := Matrix.of fun i j =>
    a' i * (if (if keep' j then decide (x' i = z' j) else decide (π (x' i) = π (z' j)))
      then (forestInterpolation g h (b' i) (w' j) : ℂ) else 0) * c' j
  have hAE (i : K) (j : J) : (A * E) i j = A i (rows (.inr j)) := by
    change (∑ k, A i k * (if k = rows (.inr j) then 1 else 0)) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hL (i j : K ⊕ J) : L i j = Delta i j + ⟪P i,Q j⟫_ℂ := by
    rcases i with i | i <;> rcases j with j | j
    · change (A * C) i j = a i * (if same i j then (forestInterpolation g h (b i) (w j) : ℂ)
          else 0) * c j + (⟪U i,W j⟫_ℂ + (⟪S i,(0 : B₀)⟫_ℂ + ⟪(0 : B₀),R j⟫_ℂ))
      have hs : ⟪S i,(0 : B₀)⟫_ℂ = 0 := inner_zero_right (𝕜 := ℂ) _
      have hr : ⟪(0 : B₀),R j⟫_ℂ = 0 := inner_zero_left (𝕜 := ℂ) _
      rw [hs,hr,add_zero,add_zero]
      exact hG i j
    · have hval : ⟪S i,δ j⟫_ℂ = A i (rows (.inr j)) := by
        rw [show ⟪S i,δ j⟫_ℂ = (1 : ℂ) * conj (conj (A i (rows (.inr j))))
          from EuclideanSpace.inner_single_right ..]
        simp
      simp [L,Delta,P,Q,c',WithLp.prod_inner_apply,hAE,hval]
    · have hval : ⟪δ i,R j⟫_ℂ = F i j := by
        rw [show ⟪δ i,R j⟫_ℂ = conj (1 : ℂ) * F i j from EuclideanSpace.inner_single_left ..]
        simp
      simp [L,Delta,P,Q,a',WithLp.prod_inner_apply,hval]
    · simp [L,Delta,P,Q,a',c',WithLp.prod_inner_apply]
  have he : L.submatrix e e =
      (Delta.submatrix e e) + (Matrix.of fun i j => ⟪P (e i),Q (e j)⟫_ℂ) := by
    ext i j
    exact hL _ _
  have hdet := vacuumFirstChange_forestDeltaAdd_det_le g h (b' ∘ e) (w' ∘ e)
    (x' ∘ e) (z' ∘ e) π (keep' ∘ e) (a' ∘ e) (c' ∘ e)
    (fun i => ha' (e i)) (fun j => hc' (e j)) (P ∘ e) (Q ∘ e)
  change ‖(Delta.submatrix e e + Matrix.of fun i j => ⟪P (e i),Q (e j)⟫_ℂ).det‖ ≤ _ at hdet
  simp only [Function.comp_apply] at hdet
  rw [← he, det_submatrix_equiv_self,
    e.prod_comp (fun i => 1 + ‖P i‖), e.prod_comp (fun j => 1 + ‖Q j‖),
    vacuumFirstChange_borderedMinor_left_mul_det rows cols C A] at hdet
  have hδ (j : J) : ‖δ j‖ = 1 := (PiLp.norm_single 2 (fun _ : J => ℂ) j 1).trans norm_one
  have hP (i : K) : ‖P (.inl i)‖ ≤ ‖U i‖ + ‖S i‖ := by
    have hq : ‖P (.inl i)‖^2 = ‖U i‖^2 + ‖S i‖^2 := by
      simp [P,WithLp.prod_norm_sq_eq_of_L2]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith only [hq, mul_nonneg (norm_nonneg (U i)) (norm_nonneg (S i))]
  have hQ (j : K) : ‖Q (.inl j)‖ ≤ ‖W j‖ + ‖R j‖ := by
    have hq : ‖Q (.inl j)‖^2 = ‖W j‖^2 + ‖R j‖^2 := by
      simp [Q,WithLp.prod_norm_sq_eq_of_L2]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    nlinarith only [hq, mul_nonneg (norm_nonneg (W j)) (norm_nonneg (R j))]
  have hSumS : (∑ i, ‖S i‖) ≤ B * Fintype.card J := by
    calc
      _ ≤ ∑ i, ∑ j : J, ‖A i (rows (.inr j))‖ := by
        apply Finset.sum_le_sum
        intro i _
        simpa [S,Complex.norm_conj] using (euclidean_norm_le_sum (S i))
      _ = ∑ j : J, ∑ i, ‖A i (rows (.inr j))‖ := Finset.sum_comm
      _ ≤ _ := (Finset.sum_le_sum fun j _ => hB (rows (.inr j))).trans_eq (by simp [mul_comm])
  have hSumR : (∑ j, ‖R j‖) ≤ Fintype.card J := by
    calc
      _ ≤ ∑ j, ∑ i : J, if j = cols (.inr i) then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro j _
        simpa [R, apply_ite norm] using (euclidean_norm_le_sum (R j))
      _ = _ := by rw [Finset.sum_comm]; simp
  have hFactor {u s p : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (h : p ≤ u+s) :
      1+p ≤ (1+u) * Real.exp s := by
    calc
      _ ≤ 1+u+s := by linarith
      _ ≤ (1+u)*(1+s) := by nlinarith only [mul_nonneg hu hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((add_comm (1 : ℝ) s).le.trans (Real.add_one_le_exp s)) (by positivity)
  have hL' (i : J) : ‖P (.inr i)‖ = 1 := by simp [P,hδ]
  have hR' (j : J) : ‖Q (.inr j)‖ = 1 := by simp [Q,hδ]
  refine hdet.trans ?_
  simp only [Function.comp_apply, Fintype.prod_sum_type, hL', hR', Finset.prod_const,
    Finset.card_univ] 
  have h1 : (∏ i : K, (1 + ‖P (.inl i)‖)) ≤
      ∏ i : K, (1+‖U i‖) * Real.exp ‖S i‖ :=
    Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => hFactor (norm_nonneg _) (norm_nonneg _) (hP i))
  have h2 : (∏ j : K, (1 + ‖Q (.inl j)‖)) ≤
      ∏ j : K, (1+‖W j‖) * Real.exp ‖R j‖ :=
    Finset.prod_le_prod₀ (fun j _ => by positivity)
      (fun j _ => hFactor (norm_nonneg _) (norm_nonneg _) (hQ j))
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at h1 h2
  have hExp : Real.exp (∑ i, ‖S i‖) * Real.exp (∑ j, ‖R j‖) ≤
      Real.exp ((B+1)*Fintype.card J) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hSumS,hSumR]
  have h2pow : ((1 : ℝ)+1)^Fintype.card J * (1+1)^Fintype.card J = (4 : ℝ)^Fintype.card J := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((∏ i, (1+‖P (.inl i)‖)) * ∏ j, (1+‖Q (.inl j)‖)) * (4 : ℝ)^Fintype.card J := by
      rw [mul_mul_mul_comm, h2pow]
    _ ≤ (((∏ i, (1+‖U i‖)) * ∏ j, (1+‖W j‖)) * Real.exp ((B+1)*Fintype.card J)) *
        (4 : ℝ)^Fintype.card J := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
      rw [mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_left hExp (by positivity)

end TiltedIsing.Impl.RG.Packet3


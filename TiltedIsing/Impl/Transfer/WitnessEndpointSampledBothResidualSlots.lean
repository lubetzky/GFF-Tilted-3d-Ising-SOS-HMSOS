-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesGram
import all TiltedIsing.Impl.Transfer.WitnessEndpointSampledResidualSlots
import Mathlib.Tactic

/-! # Residual BBF differences when both colours of a marked vertex move -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped ComplexConjugate InnerProductSpace

private theorem witnessEndpoint_gramDet_sub_le_sum_columns
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B B' : Fin n → H) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1) :
    ‖(Matrix.of fun i j => ⟪A i, B' j⟫_ℂ).det -
      (Matrix.of fun i j => ⟪A i, B j⟫_ℂ).det‖ ≤ ∑ i, ‖B' i - B i‖ := by
  let M (R : Fin n → H) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟪A i, R j⟫_ℂ
  have hH (R : Fin n → H) : (M R).conjTranspose = Matrix.of fun i j => ⟪R i, A j⟫_ℂ := by
    ext i j
    exact inner_conj_symm _ _
  have h := witnessEndpoint_gramDet_sub_le_sum_rows B B' A hB hB' hA
  rw [← hH B', ← hH B, Matrix.det_conjTranspose, Matrix.det_conjTranspose] at h
  change ‖conj ((M B').det) - conj ((M B).det)‖ ≤ _ at h
  rwa [← map_sub, Complex.norm_conj] at h

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The residual BBF determinant charges each moved
black or white occurrence once, with the same unit Gram bound for
all unchanged occurrences. Only the slots left in the residual
minor enter this estimate. -/
theorem witnessEndpoint_residualIntegral_sub_le_sum_both_slots
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (edges : Finset (ForestPair V)) (black white : Fin q → V)
    (hedges : edges ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q edges.toList.length)
    (A A' B B' : Fin q → H)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hA' : ∀ i, ‖A' i‖ ≤ 1)
    (hB : ∀ i, ‖B i‖ ≤ 1) (hB' : ∀ i, ‖B' i‖ ≤ 1) :
    let R (L K : Fin q → H) := ∫ t in Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix edges black white (fun i j => ⟪L i, K j⟫_ℂ) t h).det
    ‖R A' B' - R A B‖ ≤ (∑ i : Fin (q - edges.toList.length),
      ‖A' (contractionResidualBlack h i) - A (contractionResidualBlack h i)‖) +
      ∑ j : Fin (q - edges.toList.length),
        ‖B' (contractionResidualWhite h j) - B (contractionResidualWhite h j)‖ := by
  classical
  intro R
  let cube := Set.Icc (fun _ : edges => (0 : ℝ)) (fun _ => 1)
  let finiteCube : IsFiniteMeasure (volume.restrict cube) :=
    ⟨by simp [cube, Real.volume_Icc_pi]⟩
  let M (L K : Fin q → H) t :=
    wickResidualMatrix edges black white (fun i j => ⟪L i, K j⟫_ℂ) t h
  let r := contractionResidualWhite h
  have hpoint (t : edges → ℝ) :
      ‖(M A' B' t).det - (M A' B t).det‖ ≤ ∑ j, ‖B' (r j) - B (r j)‖ := by
    let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) edges
    let p := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) edges t
    obtain ⟨u, hu, hunit⟩ := forestInterpolation_tensor_gram (H := H) G p
    let l := contractionResidualBlack h
    let left i := A' (l i) ⊗ₜ[ℂ] u (black (l i))
    let right (K : Fin q → H) j := K (r j) ⊗ₜ[ℂ] u (white (r j))
    have heq (K : Fin q → H) :
        M A' K t = Matrix.of (fun i j => ⟪left i, right K j⟫_ℂ) := by
      ext i j
      change _ = ⟪A' (l i) ⊗ₜ[ℂ] u (black (l i)), K (r j) ⊗ₜ[ℂ] u (white (r j))⟫_ℂ
      rw [hu]
      exact mul_comm _ _
    rw [heq, heq]
    refine (witnessEndpoint_gramDet_sub_le_sum_columns left (right B) (right B')
      (fun i => by simpa [left, TensorProduct.norm_tmul, hunit] using hA' (l i))
      (fun j => by simpa [right, TensorProduct.norm_tmul, hunit] using hB (r j))
      (fun j => by simpa [right, TensorProduct.norm_tmul, hunit] using hB' (r j))).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [show right B' j - right B j = (B' (r j) - B (r j)) ⊗ₜ[ℂ] u (white (r j)) by
      simp only [right, TensorProduct.sub_tmul], hunit]
  have hint (K : Fin q → H) : IntegrableOn (fun t => (M A' K t).det) cube :=
    (integrableOn_contractionHistoryMinor hedges black white (fun i j => ⟪A' i, K j⟫_ℂ) h).congr_fun_ae
      (Filter.Eventually.of_forall fun t => eval_contractionHistoryMinor edges black white _ t h)
  have hright : ‖R A' B' - R A' B‖ ≤ ∑ j, ‖B' (r j) - B (r j)‖ := by
    change ‖(∫ t in cube, (M A' B' t).det) - ∫ t in cube, (M A' B t).det‖ ≤ _
    rw [← integral_sub (hint B') (hint B)]
    have hnorm := norm_integral_le_of_norm_le_const (μ := volume.restrict cube)
      (Filter.Eventually.of_forall hpoint)
    simpa [cube, Real.volume_Icc_pi, Measure.real] using hnorm
  have hleft :=
    witnessEndpoint_residualIntegral_sub_le_sum_slots edges black white hedges h A A' B hA hA' hB
  rw [← sub_add_sub_cancel (R A' B') (R A' B) (R A B)]
  exact (norm_add_le _ _).trans ((add_le_add hright hleft).trans_eq (add_comm _ _))

end TiltedIsing.Impl.Transfer

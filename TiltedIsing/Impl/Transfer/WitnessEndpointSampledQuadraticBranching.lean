-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSelections
import Mathlib.Tactic

/-! # Summing marked quadratic displacement bounds over branching orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The positive branching orders of the signed
quadratic defect are absolutely summable at the common activity
radius. The per-order input is the fixed-degree majorant. There is no
factor depending on the degree cutoff or the size of the marked word. -/
theorem witnessEndpoint_sampledQuadraticBranching_le_of_orderBounds
    {B : ℕ} (a τ Λ C M A : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hreserve : a + 4 * τ ≤ 9 / 10)
    (hsmall : Λ * A / 2 < 1)
    (mass : (r : ℕ) → Fin (r + 2) → Fin (r + 2) → Fin B → ℝ)
    (hnn : ∀ r root i n, 0 ≤ mass r root i n)
    (htotal : ∀ r root i, (∑ n, mass r root i n) ≤ if i = root then M else A)
    (defect : ℕ → ℂ)
    (horder : ∀ r, ‖defect r‖ ≤ C *
      ∑ root : Fin (r + 2), ∑ d : Fin (r + 2) → Fin B, ((d root).val + 2 : ℕ) *
        jetKernelOneStepCountedBranching (fun i => (d i).val + 2) a τ Λ *
          ∏ i, mass r root i (d i)) :
    let x := Λ * A / 2
    Summable (fun r => ‖defect r‖) ∧ ‖∑' r, defect r‖ ≤ C * (18 * M * x / (1 - x)) := by
  intro x
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hprod (r : ℕ) (root : Fin (r + 2)) :
      (∏ i, ∑ n, mass r root i n) ≤ M * A ^ (r + 1) := by
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun n _ => hnn r root i n)
      (fun i _ => htotal r root i)).trans_eq ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = root then M else A)
      (Finset.mem_univ root), ite_eq_left rfl]
    have heq := Finset.prod_congr (f := fun i : Fin (r + 2) => if i = root then M else A)
      (g := fun _ : Fin (r + 2) => A)
      (rfl : Finset.univ.erase root = Finset.univ.erase root)
      (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi))
    rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ,
      Fintype.card_fin, show r + 2 - 1 = r + 1 by omega]
  have hbound (r : ℕ) : ‖defect r‖ ≤ C * (18 * M * x ^ (r + 1)) := by
    let K := 9 * (4 / ((r + 2 : ℝ) * (r + 1 : ℝ)) * Λ ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    refine (horder r).trans (mul_le_mul_of_nonneg_left ?_ hC)
    calc
      _ ≤ ∑ _ : Fin (r + 2), K * (M * A ^ (r + 1)) := by
        apply Finset.sum_le_sum
        intro root _
        have h := witnessEndpoint_sampledQuadraticDegreeSum_le (show 2 ≤ r + 2 by omega)
          root a τ Λ ha hτ hΛ hreserve (mass r root) (hnn r root)
        rw [show r + 2 - 1 = r + 1 by omega] at h
        simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
        simpa only [K, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
          h.trans (mul_le_mul_of_nonneg_left (hprod r root) hK)
      _ = 18 * M * x ^ (r + 1) / (r + 1 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_ofNat]
        dsimp only [K, x]
        rw [show Λ * A / 2 = Λ * A * (1 / 2 : ℝ) by ring, mul_pow, mul_pow, pow_succ (1 / 2 : ℝ)]
        field_simp [show (r + 2 : ℝ) ≠ 0 by positivity, show (r + 1 : ℝ) ≠ 0 by positivity]
        ring
      _ ≤ _ := div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hmajor : Summable (fun r : ℕ => C * (18 * M * x ^ (r + 1))) := by
    simp only [pow_succ']
    exact (((summable_geometric_of_lt_one hx hsmall).mul_left x).mul_left (18 * M)).mul_left C
  have hsum := hmajor.of_nonneg_of_le (fun r => norm_nonneg (defect r)) hbound
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hbound hmajor).trans_eq ?_)⟩
  simp only [pow_succ', ← mul_assoc, tsum_mul_left]
  rw [tsum_geometric_of_lt_one hx hsmall, div_eq_mul_inv]
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. In physical scale-`s` units the accumulated
first moment of the carried marked word is `s² * M`. At the activity
radius of the sampled prefix, the quadratic defect after summing
positive branching orders inherits its decay in shell units
`s * V` for a torus of volume `V`. -/
theorem witnessEndpoint_sampledQuadraticBranchingRate_le_of_orderBounds
    {B : ℕ} (j : ℕ) (a τ Λ C M A s V Q : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hs : 0 < s) (hV : 0 < V)
    (hreserve : a + 4 * τ ≤ 9 / 10) (hsmall : Λ * A / 2 ≤ 1 / 32)
    (hmoment : s ^ 2 * M ≤ Q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j))
    (mass : (r : ℕ) → Fin (r + 2) → Fin (r + 2) → Fin B → ℝ)
    (hnn : ∀ r root i n, 0 ≤ mass r root i n)
    (htotal : ∀ r root i, (∑ n, mass r root i n) ≤ if i = root then M else A)
    (defect : ℕ → ℂ)
    (horder : ∀ r, ‖defect r‖ ≤ (C * (s / V)) *
      ∑ root : Fin (r + 2), ∑ d : Fin (r + 2) → Fin B, ((d root).val + 2 : ℕ) *
        jetKernelOneStepCountedBranching (fun i => (d i).val + 2) a τ Λ *
          ∏ i, mass r root i (d i)) :
    Summable (fun r => ‖defect r‖) ∧
    s * V * ‖∑' r, defect r‖ ≤ C * Q * (2 : ℝ) ^ (-(3 / 4 : ℝ) * j) := by
  obtain ⟨hsum, hbound⟩ :=
    witnessEndpoint_sampledQuadraticBranching_le_of_orderBounds a τ Λ (C * (s / V)) M A
      ha hτ hΛ (by positivity) hM hA hreserve (hsmall.trans_lt (by norm_num)) mass hnn htotal defect horder
  let x := Λ * A / 2
  change ‖∑' r, defect r‖ ≤ C * (s / V) * (18 * M * x / (1 - x)) at hbound
  have hsmall' : x ≤ 1 / 32 := hsmall
  have hgap : 0 < 1 - x := by linarith
  have hgeom : 18 * M * x / (1 - x) ≤ M := by
    apply (div_le_iff₀ hgap).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hsmall' hM, hM]
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ s * V * (C * (s / V) * (18 * M * x / (1 - x))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ s * V * (C * (s / V) * M) := by gcongr
    _ = C * (s ^ 2 * M) := by field_simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmoment hC

end TiltedIsing.Impl.Transfer

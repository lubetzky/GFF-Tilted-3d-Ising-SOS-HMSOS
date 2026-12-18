-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationFactorials
import Mathlib.Tactic

/-! # Summing allocated bulk vacuum rows by complete field degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- All colours and compatible histories at a fixed complete degree vector. -/
abbrev BulkVacuumDegreeRows {r : ℕ} (degree : Fin (r + 1) → ℕ) :=
  Σ d : {d : SourceRGVacuumColorDatum (r + 1) // d.degree = degree},
    BulkVacuumOccurrences d.val ×
      JetKernelOneStepWickHistories d.val.family.blackVertex d.val.family.whiteVertex

private theorem sourceAllocationFactor_sum_le (m r : ℕ) :
    (∑ owner : Fin m → Fin (r + 1), sourceAllocationFactor owner) ≤ (2 : ℝ) ^ (m + r) := by
  have h :
      (∑ owner : Fin m → Fin (r + 1), sourceAllocationFactor owner) =
        ((m + r).choose m : ℝ) := by
    unfold sourceAllocationFactor
    rw [← Finset.sum_div]
    simp_rw [← Nat.cast_prod, ← Nat.cast_sum, sourceAllocation_sum_fiberFactorials, Nat.cast_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [h]
  exact_mod_cast Nat.choose_le_two_pow (m + r) m

private def bulkVacuumRowsDegreeEquiv (m r : ℕ) :
    (Σ d : SourceRGVacuumColorDatum (r + 1), Σ _ : Fin m → Fin (r + 1),
      BulkVacuumOccurrences d × JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) ≃
      (Σ _ : Fin m → Fin (r + 1), Σ degree, BulkVacuumDegreeRows (r := r) degree) where
  toFun := fun ⟨d, owner, z, h⟩ => ⟨owner, d.degree, ⟨d, rfl⟩, z, h⟩
  invFun := fun ⟨owner, _, d, z, h⟩ => ⟨d.val, owner, z, h⟩
  left_inv := by rintro ⟨d, owner, z, h⟩; rfl
  right_inv := by rintro ⟨owner, degree, ⟨d, rfl⟩, z, h⟩; rfl

/-- Sum the genuine connected bulk scalar on its signed history carrier
from complete-degree estimates. The labelled source allocations retain the
Taylor factorial when they are summed, giving an exponential envelope in
source order on the same carrier, with the factor `w` intact. The degree
input includes the unary order. -/
theorem bulkVacuumBBFRows_weightedMass_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord)
    (w R lam x : ℝ) (hw : 0 ≤ w) (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : 2 * lam * x < 1)
    (A : ℕ → ℝ) (hA₀ : ∀ d, 0 ≤ A d) (hA : Summable A) (hAx : ∑' d, A d ≤ x)
    (hDegree : ∀ r (owner : Fin e.length → Fin (r + 1)) degree,
      let row (a : BulkVacuumDegreeRows (r := r) degree) :=
        w * ‖bulkVacuumBBFRow g U e ⟨r, a.1.val, owner, a.2.1, a.2.2⟩‖
      Summable row ∧ (∑' a, row a) ≤
        sourceAllocationFactor owner * lam ^ r * R ^ e.length * ∏ i, A (degree i)) :
    let row (a : BulkVacuumRowIndex e.length) := w * ‖bulkVacuumBBFRow g U e a‖
    Summable row ∧ (∑' a, row a) ≤ x * (2 * R) ^ e.length / (1 - 2 * lam * x) := by
  intro row
  let Q := 2 * lam * x
  let M r := x * (2 * R) ^ e.length * Q ^ r
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hM : Summable M := (summable_geometric_of_lt_one hQ hsmall).mul_left _
  let W (r : ℕ) (a : Σ _ : Fin e.length → Fin (r + 1), Σ degree, BulkVacuumDegreeRows (r := r) degree) :=
    row ⟨r, (bulkVacuumRowsDegreeEquiv e.length r).symm a⟩
  have hW₀ (r) (a) : 0 ≤ W r a := mul_nonneg hw (norm_nonneg _)
  have hW (r : ℕ) : Summable (W r) ∧ ∑' a, W r a ≤ M r := by
    let P (d : Fin (r + 1) → ℕ) := ∏ i, A (d i)
    have hP₀ (d) : 0 ≤ P d := Finset.prod_nonneg (fun i _ => hA₀ (d i))
    have hP' := Interface.interfaceGas_tsum_finPi_prod (r + 1) (fun _ => ℕ)
      (fun _ => A) (fun _ => by simpa only [Real.norm_of_nonneg (hA₀ _)] using hA)
    have hP : Summable P := hP'.1.congr (fun d => Real.norm_of_nonneg (hP₀ d))
    have hPmass : (∑' d, P d) ≤ x ^ (r + 1) := by
      refine hP'.2.le.trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (tsum_nonneg hA₀) hAx _
    let S (owner : Fin e.length → Fin (r + 1)) := sourceAllocationFactor owner * lam ^ r * R ^ e.length
    let fibre (owner : Fin e.length → Fin (r + 1)) (degree : Fin (r + 1) → ℕ) :=
      fun a : BulkVacuumDegreeRows (r := r) degree => W r ⟨owner, degree, a⟩
    have hS₀ (owner) : 0 ≤ S owner := by
      unfold S
      exact mul_nonneg (mul_nonneg (sourceAllocationFactor_le_one owner).1 (pow_nonneg hlam _))
        (pow_nonneg hR _)
    have hSummable (owner) : Summable (fun a : Σ degree, BulkVacuumDegreeRows (r := r) degree =>
        W r ⟨owner, a⟩) ∧
        (∑' a : Σ degree, BulkVacuumDegreeRows (r := r) degree, W r ⟨owner, a⟩) ≤
          S owner * x ^ (r + 1) := by
      have hF (degree) : Summable (fibre owner degree) ∧
          (∑' a, fibre owner degree a) ≤ S owner * P degree := hDegree r owner degree
      have hT := (hP.mul_left (S owner)).of_nonneg_of_le
        (fun degree => tsum_nonneg (fun a => hW₀ r ⟨owner, degree, a⟩)) (fun degree => (hF degree).2)
      have h := (summable_sigma_of_nonneg (fun a :
        Σ degree, BulkVacuumDegreeRows (r := r) degree => hW₀ r ⟨owner, a⟩)).mpr
        ⟨fun d => (hF d).1, hT⟩
      refine ⟨h, ?_⟩
      rw [h.tsum_sigma]
      refine (hT.tsum_le_tsum (fun degree => (hF degree).2) (hP.mul_left (S owner))).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hPmass (hS₀ owner)
    have h := (summable_sigma_of_nonneg (hW₀ r)).mpr ⟨fun o => (hSummable o).1, Summable.of_finite⟩
    refine ⟨h, ?_⟩
    rw [h.tsum_sigma, tsum_fintype]
    refine (Finset.sum_le_sum (fun o _ => (hSummable o).2)).trans ?_
    dsimp only [S]
    simp only [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sourceAllocationFactor_sum_le _ _) (by positivity))
        (by positivity)) (by positivity)).trans_eq ?_
    unfold M Q
    simp only [pow_add, mul_pow, pow_succ x]
    ring
  let W₀ (r : ℕ) (a) := row ⟨r, a⟩
  have hW₀' r : Summable (W₀ r) ∧ ∑' a, W₀ r a ≤ M r := by
    have h := hW r
    let E := (bulkVacuumRowsDegreeEquiv e.length r).symm
    exact ⟨E.summable_iff.mp h.1, (E.tsum_eq (W₀ r)).symm.trans_le h.2⟩
  have hOut := hM.of_nonneg_of_le (fun r => tsum_nonneg (fun a => mul_nonneg hw (norm_nonneg _)))
    (fun r => (hW₀' r).2)
  have h := (summable_sigma_of_nonneg (fun a => mul_nonneg hw (norm_nonneg (bulkVacuumBBFRow g U e a)))).mpr
    ⟨fun r => (hW₀' r).1, hOut⟩
  refine ⟨h, ?_⟩
  rw [h.tsum_sigma]
  refine (hOut.tsum_le_tsum (fun r => (hW₀' r).2) hM).trans_eq ?_
  unfold M
  rw [tsum_mul_left, tsum_geometric_of_lt_one hQ hsmall]
  rfl

end TiltedIsing.Impl.RG.Packet3


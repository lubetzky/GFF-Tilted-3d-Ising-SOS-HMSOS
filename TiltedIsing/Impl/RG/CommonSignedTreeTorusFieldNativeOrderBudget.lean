-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumCount
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumCount
import Mathlib.Tactic

/-! # Summing the native complete-degree bounds at two labelled sources -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- An absolute budget for each complete-degree fibre on the emitted
carrier sums with the same series margin as the vacuum. The two
labelled source allocations are counted with their own factorial. -/
theorem emittedNative_jointMass_le_of_degreeMass
    (X : (r : ℕ) → (Fin 2 → Fin (r+1)) → (Fin (r+1) → ℕ) → Type*)
    (row : (Σ r, Σ owner, Σ degree, X r owner degree) → ℝ)
    (h₀ : ∀ u, 0 ≤ row u) {C lam x : ℝ} (hC : 0 ≤ C) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (hsmall : 2*lam*x < 1) (A : ℕ → ℝ) (hA₀ : ∀ k, 0 ≤ A k)
    (hA : Summable A) (hAx : ∑' k, A k ≤ x)
    (hDegree : ∀ r (owner : Fin 2 → Fin (r+1)) (degree : Fin (r+1) → ℕ),
      let mass (u : X r owner degree) := row ⟨r,owner,degree,u⟩
      Summable mass ∧ (∑' u, mass u) ≤ sourceAllocationFactor owner * C * lam^r * ∏ i, A (degree i)) :
    Summable row ∧ (∑' u, row u) ≤ 4*C*x / (1-2*lam*x) := by
  let P (r : ℕ) (d : Fin (r+1) → ℕ) := ∏ i, A (d i)
  have hP₀ r d : 0 ≤ P r d := Finset.prod_nonneg (fun i _ => hA₀ (d i))
  have hP (r : ℕ) : Summable (P r) ∧ (∑' d, P r d) ≤ x^(r+1) := by
    have h := Interface.interfaceGas_tsum_finPi_prod (r+1) (fun _ => ℕ)
      (fun _ => A) (fun _ => by simpa only [Real.norm_of_nonneg (hA₀ _)] using hA)
    refine ⟨h.1.congr (fun d => Real.norm_of_nonneg (hP₀ r d)), h.2.le.trans ?_⟩
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (tsum_nonneg hA₀) hAx _
  let B (r : ℕ) (owner : Fin 2 → Fin (r+1)) := sourceAllocationFactor owner * C * lam^r
  let R (r : ℕ) (owner : Fin 2 → Fin (r+1)) (u : Σ d, X r owner d) := row ⟨r,owner,u⟩
  have hOwner r owner : Summable (R r owner) ∧ (∑' u, R r owner u) ≤ B r owner * x^(r+1) := by
    have hB : 0 ≤ B r owner := mul_nonneg
      (mul_nonneg (sourceAllocationFactor_le_one owner).1 hC) (pow_nonneg hlam _)
    have hF d := hDegree r owner d
    have hBound := (hP r).1.mul_left (B r owner)
    have hDs := hBound.of_nonneg_of_le
      (fun d => tsum_nonneg (fun u => h₀ ⟨r,owner,d,u⟩)) (fun d => (hF d).2)
    have hS := (summable_sigma_of_nonneg (fun u => h₀ ⟨r,owner,u⟩)).mpr
      ⟨fun d => (hF d).1, hDs⟩
    refine ⟨hS, ?_⟩
    rw [hS.tsum_sigma]
    refine (hDs.tsum_le_tsum (fun d => (hF d).2) hBound).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hP r).2 hB
  let a (r : ℕ) := 4*C*x * (2*lam*x)^r
  have ha : Summable a := (summable_geometric_of_lt_one (by positivity) hsmall).mul_left _
  let F (r : ℕ) (u : Σ owner, Σ degree, X r owner degree) := row ⟨r,u⟩
  have hF r : Summable (F r) ∧ (∑' u, F r u) ≤ a r := by
    have h := (summable_sigma_of_nonneg (fun u => h₀ ⟨r,u⟩)).mpr
      ⟨fun o => (hOwner r o).1, Summable.of_finite⟩
    refine ⟨h, ?_⟩
    rw [h.tsum_sigma, tsum_fintype]
    refine (Finset.sum_le_sum (fun o _ => (hOwner r o).2)).trans ?_
    simp only [B, ← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sourceAllocationFactor_sum_le 2 r) hC) (pow_nonneg hlam _)) (pow_nonneg hx _)).trans_eq ?_
    unfold a
    simp only [pow_add, mul_pow, pow_succ x]
    ring
  have hArity := ha.of_nonneg_of_le (fun r => tsum_nonneg (fun u => h₀ ⟨r,u⟩))
    (fun r => (hF r).2)
  have h := (summable_sigma_of_nonneg h₀).mpr ⟨fun r => (hF r).1, hArity⟩
  refine ⟨h, ?_⟩
  rw [h.tsum_sigma]
  refine (hArity.tsum_le_tsum (fun r => (hF r).2) ha).trans_eq ?_
  unfold a
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hsmall, div_eq_mul_inv]

end TiltedIsing.Impl.RG.Packet3


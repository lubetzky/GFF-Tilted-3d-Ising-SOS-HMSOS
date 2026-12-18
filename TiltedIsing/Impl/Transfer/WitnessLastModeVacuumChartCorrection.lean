-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumChartOrder
import Mathlib.Tactic

/-! # A mixed quotient chart at fixed complete degree and colour -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumChart_norm_products (r : ℕ) (u e : ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅,
      ∏ i, if i ∈ S then e else u) = (u + e) ^ (r + 1) - u ^ (r + 1) := by
  let U := (Finset.univ : Finset (Fin (r + 1)))
  let F (S : Finset (Fin (r + 1))) := ∏ i, if i ∈ S then e else u
  have hf (S : Finset (Fin (r + 1))) : F S = (∏ _ ∈ S, e) * ∏ _ ∈ U \ S, u := by
    unfold F
    rw [Finset.prod_ite]
    have h₁ : U.filter (fun i => i ∈ S) = S := by ext; simp [U]
    have h₂ : U.filter (fun i => i ∉ S) = U \ S := by ext; simp
    rw [h₁, h₂]
  have hsum : ∑ S ∈ U.powerset, F S = (u + e) ^ (r + 1) := by
    simp only [hf]
    rw [← Finset.prod_add (fun _ => e) (fun _ => u) U, add_comm e u, Finset.prod_const]
    simp [U]
  have hzero : F ∅ = u ^ (r + 1) := by simp [F]
  have hsplit := Finset.sum_erase_add U.powerset F (by simp : ∅ ∈ U.powerset)
  rw [hsum, hzero] at hsplit
  exact (eq_sub_of_add_eq hsplit)

/-- The term with at least one chart correction is bounded linearly
in its chart norm. The branching factor still uses the same Gram
and tree-line costs. -/
theorem witnessLastMode_vacuumChartOrder_correction_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (hτ : ∀ w v, ‖τ w v‖ = 1) (κ ρ s cGram Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hJ : ∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hline : ∀ l m, (∑' z, ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s) (l, z) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) (d r : ℕ)
    (u e : FiniteVolumeJetChart Γ) :
    let F := witnessLastModeVacuumChartOrder Γ τ g κ ρ s cGram d (r := r)
    ‖F (fun _ => u + e) - F (fun _ => u)‖ ≤
      (s ^ 2 * witnessLastModeVacuumBranching Λ r) *
        (‖e‖ * (r + 1 : ℕ) * (‖u‖ + ‖e‖) ^ r) := by
  intro F
  rw [witnessLastMode_vacuumChartOrder_add_sub]
  let U := (Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅
  let cost := s ^ 2 * witnessLastModeVacuumBranching Λ r
  have hcost : 0 ≤ cost := by
    unfold cost witnessLastModeVacuumBranching
    split_ifs <;> positivity
  calc
    _ ≤ ∑ S ∈ U, ‖F (fun i => if i ∈ S then e else u)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ U, cost * ∏ i : Fin (r + 1), (if i ∈ S then ‖e‖ else ‖u‖) := by
      apply Finset.sum_le_sum
      intro S _
      simpa only [apply_ite norm] using
        witnessLastMode_vacuumChartOrder_le Γ τ g hτ κ ρ s cGram Λ hκ hρ hs hGram
          hΛ hreserve A B hJ hA hB hline (d := d) (fun i : Fin (r + 1) => if i ∈ S then e else u)
    _ = cost * ((‖u‖ + ‖e‖) ^ (r + 1) - ‖u‖ ^ (r + 1)) := by
      rw [← Finset.mul_sum, vacuumChart_norm_products]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hcost
      have h := abs_pow_sub_pow_le (a := ‖u‖ + ‖e‖) (b := ‖u‖) (n := r + 1)
      have hmax : max |‖u‖ + ‖e‖| |‖u‖| = ‖u‖ + ‖e‖ := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
        exact max_eq_left (le_add_of_nonneg_right (norm_nonneg _))
      rw [hmax, Nat.add_sub_cancel, add_sub_cancel_left, abs_of_nonneg (norm_nonneg _)] at h
      exact (le_abs_self _).trans h

end TiltedIsing.Impl.Transfer

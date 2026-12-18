-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFVacuum
import TiltedIsing.Impl.RG.RenormalizedTreeVertexScaling
import Mathlib.Tactic

/-! # Absorbing the vacuum Gram normalization in the integrated degree reserve -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- At a balanced vacuum datum, the log-series factorial and the
normalized Gram reserve together absorb the assigned-tree count.
The reserve is charged to the complete input words, including the
integrated pivot (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumDefect_degreeReserve
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (hr : 1 ≤ r) (ρ cGram Λ : ℝ) (hρ : 0 < ρ) (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1) :
    ‖((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q‖ *
        ((5 / 4 : ℝ) ^ (2 * q) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
            Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
              Λ ^ r)) ≤
      (1 / (((r + 1 : ℕ) : ℝ) * r)) * Λ ^ r * (1 / 2 : ℝ) ^ (r + 1) := by
  let t : ℝ := (5 / 4) * Real.sqrt cGram / ρ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hlen : (∑ i, (a.words i).length) = 2 * q := by
    rw [renormalizedVertex_total_child_degree]
    omega
  have hsquare : t ^ 2 = (5 / 4 : ℝ)^2 * (cGram / ρ^2) := by
    rw [show t = (5 / 4) * Real.sqrt cGram / ρ from rfl,
      div_pow, mul_pow, Real.sq_sqrt hGram, mul_div_assoc]
  have hpow : (5 / 4 : ℝ) ^ (2 * q) * (cGram / ρ^2)^q =
      ∏ i, t ^ (a.words i).length := by
    rw [Finset.prod_pow_eq_pow_sum, hlen, pow_mul t, hsquare, mul_pow, ← pow_mul]
  simp only [norm_mul, norm_inv, norm_div, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hGram, abs_of_pos hρ]
  simp_rw [GaussianOccurrenceFamily.vacuum_capacity_eq_wordLength]
  calc
    _ = (Λ ^ r / ((r + 1).factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v => (a.words v).length)) : ℝ) *
          ((5 / 4 : ℝ) ^ (2 * q) * (cGram / ρ^2)^q)) := by ring
    _ ≤ _ := by
      rw [hpow]
      exact finiteVolumeJetBBF_vacuum_degree_reserve _ hr t Λ ht hΛ hreserve

private theorem vacuumSingletonAssignedTrees_card_le_one (capacity : Fin 1 → ℕ) :
    Nat.card (JetKernelOneStepAssignedWickTrees capacity) ≤ 1 := by
  let Trees := {S : Finset (ForestPair (Fin 1)) // S ∈ wickSpanningTrees}
  have hempty (S : Trees) : S.val = ∅ := by
    have h := wickSpanningTrees_card S.property
    simp only [Fintype.card_fin] at h
    exact Finset.card_eq_zero.mp (by omega)
  change Nat.card ((S : Trees) × JetKernelOneStepAssignments capacity
    (jetKernelOneStepWickDegree S.val)) ≤ 1
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨?_⟩
  rintro ⟨S, f⟩ ⟨T, g⟩
  have hST : S = T := Subtype.ext ((hempty S).trans (hempty T).symm)
  subst T
  apply congrArg (Sigma.mk S)
  funext i
  apply Function.Embedding.ext
  intro j
  have hdegree : jetKernelOneStepWickDegree S.val i = 0 :=
    SimpleGraph.degree_eq_zero_of_subsingleton i
  exact Fin.elim0 (Fin.cast hdegree j)

/-- Vacuum branching estimate indexed by the number of tree lines. At
order one the tree has no lines and no branching factor. -/
@[expose] noncomputable def witnessLastModeVacuumBranching (Λ : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else
    (1 / (((r + 1 : ℕ) : ℝ) * r)) * Λ ^ r * (1 / 2 : ℝ) ^ (r + 1)

/-- Degree reserve for every vacuum order, including the one-vertex
term with an empty spanning tree. -/
theorem witnessLastMode_vacuumDefect_degreeReserve_allOrders
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (ρ cGram Λ : ℝ) (hρ : 0 < ρ) (hGram : 0 ≤ cGram) (hΛ : 0 ≤ Λ)
    (hreserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1) :
    ‖((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q‖ *
        ((5 / 4 : ℝ) ^ (2 * q) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
            Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
              Λ ^ r)) ≤ witnessLastModeVacuumBranching Λ r := by
  cases r with
  | succ r =>
    simpa only [witnessLastModeVacuumBranching, Nat.succ_ne_zero, ite_false] using
      witnessLastMode_vacuumDefect_degreeReserve a (Nat.succ_pos r) ρ cGram Λ hρ hGram hΛ hreserve
  | zero =>
    let t : ℝ := (5 / 4) * Real.sqrt cGram / ρ
    let capacity (v : Fin 1) :=
      Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}
    let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees capacity)
    have hc : count ≤ 1 := by
      change (Nat.card (JetKernelOneStepAssignedWickTrees capacity) : ℝ) ≤ 1
      exact_mod_cast vacuumSingletonAssignedTrees_card_le_one capacity
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht₁ : t ≤ 1 := by change 4 * t ≤ 1 at hreserve; linarith
    have hsquare : t ^ 2 = (5 / 4 : ℝ)^2 * (cGram / ρ^2) := by
      rw [show t = (5 / 4) * Real.sqrt cGram / ρ from rfl,
        div_pow, mul_pow, Real.sq_sqrt hGram, mul_div_assoc]
    change _ * ((5 / 4 : ℝ) ^ (2 * q) * (count * Λ ^ 0)) ≤ _
    simp only [witnessLastModeVacuumBranching, ite_true, pow_zero, mul_one, Nat.zero_add,
      Nat.factorial_one, Nat.cast_one, inv_one, one_mul, norm_pow, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hGram, abs_of_pos hρ]
    calc
      _ = t ^ (2 * q) * count := by rw [pow_mul t, hsquare, mul_pow, ← pow_mul]; ring
      _ ≤ 1 := (mul_le_of_le_one_right (pow_nonneg ht _) hc).trans (pow_le_one₀ ht ht₁)

/-- If the incoming bulk norm and the shell line cost have product at
most one, the complete logarithmic-order sum costs at most twice the
incoming norm. This includes the first-order term. -/
theorem witnessLastMode_vacuumBranching_tsum_le (Λ M : ℝ) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hsmall : Λ * M ≤ 1) :
    Summable (fun r => witnessLastModeVacuumBranching Λ r * M ^ (r + 1)) ∧
      (∑' r, witnessLastModeVacuumBranching Λ r * M ^ (r + 1)) ≤ 2 * M := by
  let major (r : ℕ) := M * (1 / 2 : ℝ) ^ r
  have hmajor : Summable major :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have hn (r : ℕ) : 0 ≤ witnessLastModeVacuumBranching Λ r * M ^ (r + 1) := by
    unfold witnessLastModeVacuumBranching
    split_ifs <;> positivity
  have hb (r : ℕ) : witnessLastModeVacuumBranching Λ r * M ^ (r + 1) ≤ major r := by
    by_cases hr : r = 0
    · simp [hr, witnessLastModeVacuumBranching, major]
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have hr₂ : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hrec : 1 / (((r + 1 : ℕ) : ℝ) * r) ≤ 1 :=
      (div_le_one (mul_pos (by linarith) (by linarith))).mpr
        (one_le_mul_of_one_le_of_one_le hr₂ hr₁)
    have hp : (Λ * M) ^ r ≤ 1 := pow_le_one₀ (mul_nonneg hΛ hM) hsmall
    have half : (1 / 2 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) ^ r := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    rw [witnessLastModeVacuumBranching, ite_eq_right hr]
    calc
      _ = (1 / (((r + 1 : ℕ) : ℝ) * r)) * (Λ * M) ^ r *
          (M * (1 / 2 : ℝ) ^ (r + 1)) := by rw [mul_pow, pow_succ M]; ring
      _ ≤ 1 * (M * (1 / 2 : ℝ) ^ (r + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (mul_le_of_le_one_right (by positivity) hp).trans hrec
      _ ≤ major r := by simpa only [one_mul, major] using mul_le_mul_of_nonneg_left half hM
  have hsum := hmajor.of_nonneg_of_le hn hb
  refine ⟨hsum, (hsum.tsum_le_tsum hb hmajor).trans_eq ?_⟩
  rw [show (∑' r, major r) = M * ∑' r, (1 / 2 : ℝ) ^ r from tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end TiltedIsing.Impl.Transfer

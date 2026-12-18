-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Summing the counted one-source branching majorant -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The counted majorant at one branching arity. At each marked slot,
replace exactly that slot's degree masses by the one-source masses.
The count of geometric trees and the branching factorial are those
of the ordinary step (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] noncomputable def sourceFlowCountedBranching
    (r : ℕ) (a τ lam : ℝ) (V K : ℕ → ℝ) : ℝ :=
  ∑ i : Fin (r + 2), ∑' f : Fin (r + 2) → ℕ,
    jetKernelOneStepCountedBranching f a τ lam *
      ∏ l, Function.update (fun _ : Fin (r + 2) => V) i K l (f l)

/-- At each branching arity the marked degree sum has at least one
ordinary endpoint and its absolute majorant is bounded by the product
of the marked mass and the ordinary mass to the multiplicity of the
ordinary slots (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceFlowCountedBranching_le_of_reserve
    (r : ℕ) {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    {V K : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (hK : ∀ n, 0 ≤ K n)
    (hVs : Summable V) (hKs : Summable K) :
    0 ≤ sourceFlowCountedBranching r a τ lam V K ∧
      sourceFlowCountedBranching r a τ lam V K ≤
        (lam * (∑' n, V n)) ^ (r + 1) * ∑' n, K n := by
  classical
  let s := r + 2
  let v := ∑' n, V n
  let k := ∑' n, K n
  have hv : 0 ≤ v := tsum_nonneg hV
  have hk : 0 ≤ k := tsum_nonneg hK
  have hone (i : Fin s) :
      (∑' f : Fin s → ℕ, jetKernelOneStepCountedBranching f a τ lam *
          ∏ l, Function.update (fun _ : Fin s => V) i K l (f l)) ≤
        (1 / (s : ℝ)) * (lam * v) ^ (r + 1) * k := by
    let A := Function.update (fun _ : Fin s => V) i K
    have hA (l : Fin s) : (∀ n, 0 ≤ A l n) ∧ Summable (A l) := by
      by_cases hl : l = i
      · subst l
        simpa [A] using And.intro hK hKs
      · simpa [A, Function.update_of_ne hl] using And.intro hV hVs
    have hp : (∏ l : Fin s, ∑' n, A l n) = k * v ^ (s - 1) := by
      have he (l : Fin s) : (∑' n, A l n) =
          Function.update (fun _ : Fin s => v) i k l := by
        by_cases hl : l = i
        · subst l
          simp [A, k]
        · simp [A, v, Function.update_of_ne hl]
      simp_rw [he]
      rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hs : 2 ≤ s := by omega
    have hbound := (jetKernelOneStep_counted_branching_norm hs a τ lam ha hτ hlam hreserve
      A (fun l => (hA l).1) (fun l => (hA l).2)).2
    rw [hp] at hbound
    have hsone : s - 1 = r + 1 := by omega
    have hfac : 4 / ((s - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s ≤ 1 := by
      have h₁ : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ s - 1 by omega)
      have hpow : (1 / 2 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      calc
        _ ≤ (4 : ℝ) / 1 * (1 / 2 : ℝ) ^ 2 := by gcongr
        _ = _ := by norm_num
    refine hbound.trans ?_
    rw [mul_pow, hsone]
    calc
      _ = (4 / ((r + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s) *
          ((1 / (s : ℝ)) * (lam ^ (r + 1) * v ^ (r + 1)) * k) := by ring
      _ ≤ _ := by
        exact mul_le_of_le_one_left (by positivity) (by simpa only [hsone] using hfac)
  constructor
  · apply Finset.sum_nonneg
    intro i _
    apply tsum_nonneg
    intro f
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · apply Finset.prod_nonneg
      intro l _
      by_cases hl : l = i
      · subst l
        simpa using hK (f i)
      · simpa [Function.update_of_ne hl] using hV (f l)
  · unfold sourceFlowCountedBranching
    calc
      _ ≤ ∑ _ : Fin s, (1 / (s : ℝ)) * (lam * v) ^ (r + 1) * k :=
        Finset.sum_le_sum fun i _ => hone i
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hs0 : (s : ℝ) ≠ 0 := by dsimp [s]; positivity
        field_simp
        rfl

/-- Summing the marked branching degrees costs at most twice the small
ordinary endpoint mass, multiplied by the marked mass. All arities
remain absolutely summable (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceFlowCountedBranching_tsum_le_of_reserve
    {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    {V K : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (hK : ∀ n, 0 ≤ K n)
    (hVs : Summable V) (hKs : Summable K)
    (hsmall : lam * (∑' n, V n) ≤ 1 / 2) :
    Summable (fun r => sourceFlowCountedBranching r a τ lam V K) ∧
      (∑' r, sourceFlowCountedBranching r a τ lam V K) ≤
        2 * (lam * (∑' n, V n)) * ∑' n, K n := by
  let u := lam * ∑' n, V n
  let k := ∑' n, K n
  have hu : 0 ≤ u := mul_nonneg hlam (tsum_nonneg hV)
  have hk : 0 ≤ k := tsum_nonneg hK
  have hu' : u ≤ 1 / 2 := hsmall
  have hlt : u < 1 := by linarith
  have hgeom := summable_geometric_of_lt_one hu hlt
  have hb (r : ℕ) := sourceFlowCountedBranching_le_of_reserve r ha hτ hlam hreserve hV hK hVs hKs
  have hf (r : ℕ) : sourceFlowCountedBranching r a τ lam V K ≤ (u * k) * u ^ r := by
    convert (hb r).2 using 1
    rw [pow_succ]
    ring
  have hs := (hgeom.mul_left (u * k)).of_nonneg_of_le (fun r => (hb r).1) hf
  refine ⟨hs, (hs.tsum_le_tsum hf (hgeom.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hu hlt]
  have hinv : (1 - u)⁻¹ ≤ (2 : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - u)]
    linarith
  calc
    _ ≤ (u * k) * 2 := mul_le_mul_of_nonneg_left hinv (mul_nonneg hu hk)
    _ = _ := by ring

/-! ## Statement

The fixed-arity count is the exact counted branching majorant used for the
ordinary kernel, with one of the input masses replaced. The sum over
marked slots is retained. Under the ordinary counting reserve, a common
small ordinary mass gives an absolutely convergent geometric sum with
one ordinary endpoint factor. The weighted estimates relating physical
color terms to these degree masses are separate.
-/

end TiltedIsing.Impl.RG

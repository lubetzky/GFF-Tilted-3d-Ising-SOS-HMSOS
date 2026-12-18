-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Tactic

/-! # A fixed-period lower bound for zero-free vacuum polynomials -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Polynomial TiltedIsing.Impl.Reference.TwoBlock

private theorem polynomialNormOne_ge_of_zeroFree {p : ℂ[X]} {d : ℕ}
    (hDegree : p.natDegree ≤ d) (hZero : p.eval 0 = 1)
    (hDisc : ∀ z : ℂ, ‖z‖ ≤ 2 → p.eval z ≠ 0) :
    (1 / 2 : ℝ)^d ≤ ‖p.eval 1‖ := by
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hZero
  have hs : p.Splits := IsAlgClosed.splits p
  have hNorm (x : ℂ) : ‖p.eval x‖ =
      ‖p.leadingCoeff‖ * (p.roots.map fun z => ‖x - z‖).prod := by
    rw [hs.eval_eq_prod_roots, norm_mul, Multiset.norm_prod_map]
  have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun z => (1 / 2 : ℝ) * ‖(0 : ℂ) - z‖)
    (fun z => ‖(1 : ℂ) - z‖) (fun _ _ => by positivity) (by
      intro z hz
      have hz' : 2 < ‖z‖ := lt_of_not_ge fun h =>
        hDisc z h ((mem_roots hp).mp hz)
      have htri := norm_sub_norm_le z (1 : ℂ)
      rw [norm_sub_rev z 1, norm_one] at htri
      simp only [zero_sub, norm_neg]
      linarith)
  have hprod' : (1 / 2 : ℝ)^p.roots.card *
      (p.roots.map fun z => ‖(0 : ℂ) - z‖).prod ≤
      (p.roots.map fun z => ‖(1 : ℂ) - z‖).prod := by
    simpa only [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] using hprod
  have hcard : p.roots.card ≤ d := p.card_roots'.trans hDegree
  calc
    (1 / 2 : ℝ)^d ≤ (1 / 2 : ℝ)^p.roots.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    _ = ‖p.leadingCoeff‖ * ((1 / 2 : ℝ)^p.roots.card *
        (p.roots.map fun z => ‖(0 : ℂ) - z‖).prod) := by
      rw [mul_left_comm, ← hNorm 0, hZero, norm_one, mul_one]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hprod' (norm_nonneg _)).trans_eq (hNorm 1).symm

/-- A zero-free coupling disc of radius two for a finite Gaussian vacuum
gives a positive lower bound at coupling one. The bound depends only on
the dimension of the fixed-period algebra. -/
theorem packet9FixedPrefix_vacuumNorm_ge_of_zeroFree {m : ℕ}
    (C : Fin m → ℂ) (X : Alg m)
    (hDisc : ∀ z : ℂ, ‖z‖ ≤ 2 → scalarPart (partialWick C (expTrunc (z • X))) ≠ 0) :
    (1 / 2 : ℝ)^(4 * m + 1) ≤ ‖scalarPart (partialWick C (expTrunc X))‖ := by
  let p : ℂ[X] := ∑ k ∈ Finset.range (4 * m + 2),
    monomial k (scalarPart (partialWick C (((k.factorial : ℂ)⁻¹) • X ^ k)))
  have hEval (z : ℂ) : p.eval z = scalarPart (partialWick C (expTrunc (z • X))) := by
    unfold p expTrunc
    simp only [eval_finsetSum, eval_monomial, map_sum, smul_pow, map_smul, smul_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hDegree : p.natDegree ≤ 4 * m + 1 := by
    unfold p
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hk; omega)
  have hZero : p.eval 0 = 1 := by
    rw [hEval, zero_smul, expTrunc_zero, partialWick_one, scalarPart_one]
  have h := polynomialNormOne_ge_of_zeroFree hDegree hZero
    (fun z hz => (hEval z).symm ▸ hDisc z hz)
  simpa only [hEval, one_smul] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

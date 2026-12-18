-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityBerezinChange
import Mathlib.Tactic

/-! # Selective black–white exchange

The plus-flavor exchange, allowing the signs needed
on auxiliary variables in the actual doubled Berezin realization.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Swap colors on `P`, with multiplier `a`, and fix the other fields. -/
@[expose] noncomputable def diracSelectiveExchange {n : ℕ}
    (P : Fin n → Prop) (a : Fin n → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun j =>
    if h : j.val < n then
      if P ⟨j.val, h⟩ then a ⟨j.val, h⟩ • whiteVector ⟨j.val, h⟩
      else blackVector ⟨j.val, h⟩
    else
      if P ⟨j.val - n, by omega⟩ then a ⟨j.val - n, by omega⟩ • blackVector ⟨j.val - n, by omega⟩
      else whiteVector ⟨j.val - n, by omega⟩)

@[simp] theorem diracSelectiveExchange_black {n : ℕ}
    (P : Fin n → Prop) (a : Fin n → ℂ) (i : Fin n) :
    diracSelectiveExchange P a (blackVector i) =
      if P i then a i • whiteVector i else blackVector i := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, diracSelectiveExchange, Module.Basis.constr_basis]
  simp [blackVector]

@[simp] theorem diracSelectiveExchange_white {n : ℕ}
    (P : Fin n → Prop) (a : Fin n → ℂ) (i : Fin n) :
    diracSelectiveExchange P a (whiteVector i) =
      if P i then a i • blackVector i else whiteVector i := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, diracSelectiveExchange, Module.Basis.constr_basis]
  simp [show ¬n + i.val < n by omega, whiteVector]

/-- Independent blocks permit exchange on just one block. The signs on
the doubled auxiliary fields are retained in the exact kernel condition. -/
theorem diracSelectiveExchange_bilinearForm {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (P : Fin n → Prop) (a : Fin n → ℂ)
    (hcross : ∀ i j, (P i ↔ ¬P j) → K i j = 0)
    (hswap : ∀ i j, P i → P j → -(a i * a j * K i j) = K j i) :
    ExteriorAlgebra.map (diracSelectiveExchange P a) (bilinearForm n K) = bilinearForm n K := by
  have hterm (i j : Fin n) :
      ExteriorAlgebra.map (diracSelectiveExchange P a) (K i j • pair i j) =
        (if P i ∧ P j then K j i • pair j i else 0) +
        (if ¬P i ∧ ¬P j then K i j • pair i j else 0) := by
    change ExteriorAlgebra.map (diracSelectiveExchange P a)
      (K i j • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
    simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι,
      diracSelectiveExchange_black, diracSelectiveExchange_white]
    by_cases hi : P i <;> by_cases hj : P j
    · simp only [hi, hj, ite_true, not_true_eq_false, and_self, ite_false, add_zero,
        map_smul, smul_mul_smul_comm, smul_smul]
      have hc := generator_anticommute n (whiteVector i) (blackVector j)
      rw [hc]
      rw [show K i j * (a i * a j) = -(K j i) by linear_combination -(hswap i j hi hj)]
      simp [pair, psiB, psiW, blackVector, whiteVector]
    · have hz := hcross i j (by tauto)
      simp [hi, hj, hz]
    · have hz := hcross i j (by tauto)
      simp [hi, hj, hz]
    · simp [hi, hj, pair, psiB, psiW, blackVector, whiteVector]
  have hdecomp : bilinearForm n K =
      (∑ i, ∑ j, if P i ∧ P j then K i j • pair i j else 0) +
      (∑ i, ∑ j, if ¬P i ∧ ¬P j then K i j • pair i j else 0) := by
    simp only [← Finset.sum_add_distrib, bilinearForm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : P i <;> by_cases hj : P j
    · simp [hi, hj]
    · simp [hi, hj, hcross i j (by tauto)]
    · simp [hi, hj, hcross i j (by tauto)]
    · simp [hi, hj]
  conv_rhs => rw [hdecomp]
  simp only [bilinearForm, map_sum, hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [and_comm]

end TiltedIsing.Impl.RG

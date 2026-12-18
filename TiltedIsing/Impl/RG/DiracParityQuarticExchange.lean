-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import Mathlib.Tactic

/-! # The source quartic under plus-flavor exchange

Both integrated and external fields undergo the same
substitution. The minus sign follows from actual anticommutation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

theorem diracShiftedBlack_exchange {n : ℕ} (P : Fin n → Prop) (i : Fin n) :
    ExteriorAlgebra.map ((diracSelectiveExchange P (fun _ => 1)).prodMap
      (diracSelectiveExchange P (fun _ => 1))) (diracShiftedBlack i) =
      if P i then diracShiftedWhite i else diracShiftedBlack i := by
  simp only [diracShiftedBlack, ExteriorAlgebra.map_apply_ι, LinearMap.prodMap_apply,
    diracSelectiveExchange_black, one_smul]
  by_cases hi : P i <;> simp [hi, diracShiftedBlack, diracShiftedWhite]

theorem diracShiftedWhite_exchange {n : ℕ} (P : Fin n → Prop) (i : Fin n) :
    ExteriorAlgebra.map ((diracSelectiveExchange P (fun _ => 1)).prodMap
      (diracSelectiveExchange P (fun _ => 1))) (diracShiftedWhite i) =
      if P i then diracShiftedBlack i else diracShiftedWhite i := by
  simp only [diracShiftedWhite, ExteriorAlgebra.map_apply_ι, LinearMap.prodMap_apply,
    diracSelectiveExchange_white, one_smul]
  by_cases hi : P i <;> simp [hi, diracShiftedBlack, diracShiftedWhite]

/-- Exchanging only the plus flavor changes the sign of the actual
shifted source vertex. -/
theorem diracShiftedQuartic_exchange {n : ℕ} (P : Fin n → Prop)
    (i j : Fin n) (hi : P i) (hj : ¬P j) :
    ExteriorAlgebra.map ((diracSelectiveExchange P (fun _ => 1)).prodMap
      (diracSelectiveExchange P (fun _ => 1))) (diracShiftedQuartic i j) =
        -diracShiftedQuartic i j := by
  have hc : diracShiftedWhite i * diracShiftedBlack i =
      -(diracShiftedBlack i * diracShiftedWhite i) := by
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap
      (R := ℂ) (whiteVector i, whiteVector i) (blackVector i, blackVector i))
  simp only [diracShiftedQuartic, map_mul, diracShiftedBlack_exchange,
    diracShiftedWhite_exchange, hi, hj, ite_true, ite_false, hc, neg_mul]

/-- Source interaction changes from `λ` to `-λ` under plus exchange. -/
theorem diracShiftedInteraction_exchange {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) :
    let P := fun i => (E.symm i).2 = 0
    ExteriorAlgebra.map ((diracSelectiveExchange P (fun _ => 1)).prodMap
      (diracSelectiveExchange P (fun _ => 1)))
      (diracShiftedInteraction (fun x flavor => E (x, flavor))) =
        -diracShiftedInteraction (fun x flavor => E (x, flavor)) := by
  intro P
  simp only [diracShiftedInteraction, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact diracShiftedQuartic_exchange P _ _ (by simp [P]) (by simp [P])

theorem diracFiniteReference_exchange {Site : Type*} {n : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (position : Site → ℤ × ℤ)
    (E : (Site × Fin 2) ≃ Fin n) (F : Algebra n) :
    gaussianCovarianceFunctional (diracFiniteReferenceCovariance D J position E)
      (ExteriorAlgebra.map (diracSelectiveExchange (fun i => (E.symm i).2 = 0)
        (fun _ => 1)) F) =
    gaussianCovarianceFunctional (diracFiniteReferenceCovariance D J position E) F := by
  apply gaussianCovarianceFunctional_selectiveExchange
  · intro i j hij
    have hne : (E.symm i).2 ≠ (E.symm j).2 := by
      intro he
      rw [he] at hij
      tauto
    simp [diracFiniteReferenceCovariance, hne]
  · intro i j hi hj
    have he : (E.symm j).2 = (E.symm i).2 := hj.trans hi.symm
    have hz : position (E.symm j).1 - position (E.symm i).1 =
        -(position (E.symm i).1 - position (E.symm j).1) := by abel
    simp only [diracFiniteReferenceCovariance, he, ite_true, hz,
      diracReferencePropagator_odd]

/-- The actual connected effective interaction satisfies the source
coupling-reflection identity coefficient by coefficient. -/
theorem diracFiniteReference_connected_exchange {Site : Type*} [Fintype Site] {n : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (position : Site → ℤ × ℤ)
    (E : (Site × Fin 2) ≃ Fin n) (order : ℕ) :
    let C := diracFiniteReferenceCovariance D J position E
    let V := diracShiftedInteraction (fun x flavor => E (x, flavor))
    ExteriorAlgebra.map (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1))
      (diracConnectedCoefficient C V order) =
        (-1 : ℂ) ^ order • diracConnectedCoefficient C V order := by
  intro C V
  have h := diracConnectedCoefficient_naturality C
    (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1))
    (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1))
    (diracFiniteReference_exchange D J position E) V order
  rw [diracShiftedInteraction_exchange E] at h
  rw [show -V = (-1 : ℂ) • V by simp, diracConnectedCoefficient_smul] at h
  exact h.symm

end TiltedIsing.Impl.RG

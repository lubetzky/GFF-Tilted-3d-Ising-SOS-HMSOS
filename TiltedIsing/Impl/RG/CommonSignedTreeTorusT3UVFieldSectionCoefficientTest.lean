-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Ordered coefficient tests on finite exterior sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Classical

/-- Test one ordered section word in its exterior degree. The determinant
keeps the sign of the order of the tested letters. -/
@[expose] noncomputable def uvFieldSectionCoefficientTest
    {X : Type*} {n : ℕ} (word : Fin n → X) :
    ExteriorAlgebra ℂ (X → ℂ) →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating fun j =>
    if h : j = n then h.symm ▸ Matrix.detRowAlternating.compLinearMap
      (LinearMap.funLeft ℂ ℂ word) else 0

/-- The section word test kills all other exterior degrees. -/
theorem uvFieldSectionCoefficientTest_otherDegree
    {X : Type*} {n j : ℕ} (word : Fin n → X) (hj : j ≠ n) (v : Fin j → X → ℂ) :
    uvFieldSectionCoefficientTest word (ExteriorAlgebra.ιMulti ℂ j v) = 0 := by
  rw [uvFieldSectionCoefficientTest, ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp only [dite_eq_right hj, zero_apply]

/-- Applying the test to the factorial-normalized sum of ordered words
returns the original alternating coefficient of the tested word. -/
theorem uvFieldSectionCoefficientTest_orderedSum
    {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (word : Fin n → X) (a : (Fin n → X) → ℂ)
    (hAlt : ∀ v (σ : Equiv.Perm (Fin n)), a (v ∘ σ) = (σ.sign : ℂ) * a v) :
    uvFieldSectionCoefficientTest word
      ((n.factorial : ℂ)⁻¹ • ∑ v : Fin n → X, a v •
        ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (v j) (1 : ℂ))) = a word := by
  have hTest (v : Fin n → X) :
      uvFieldSectionCoefficientTest word
        (ExteriorAlgebra.ιMulti ℂ n (fun j => Pi.single (v j) (1 : ℂ))) =
      ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℂ) *
        (if v = word ∘ σ.symm then 1 else 0) := by
    rw [uvFieldSectionCoefficientTest, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    rw [dite_eq_left rfl]
    change (Matrix.of fun i j => (Pi.single (v i) (1 : ℂ) : X → ℂ) (word j)).det = _
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Matrix.of_apply, Pi.single_apply, Fintype.prod_ite_zero, Finset.prod_const_one]
    have he : (∀ j, word j = v (σ j)) ↔ v = word ∘ σ.symm := by
      constructor
      · intro h
        funext j
        simpa using (h (σ.symm j)).symm
      · intro h j
        rw [h, Function.comp_apply, Equiv.symm_apply_apply]
    rw [if_congr he rfl rfl]
  simp only [map_smul, map_sum, hTest, smul_eq_mul]
  have hSwap :
      (∑ v : Fin n → X, a v * ∑ σ : Equiv.Perm (Fin n),
        (σ.sign : ℂ) * (if v = word ∘ σ.symm then 1 else 0)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ v : Fin n → X,
        a v * ((σ.sign : ℂ) * (if v = word ∘ σ.symm then 1 else 0)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hSwap]
  have hTerm (σ : Equiv.Perm (Fin n)) :
      (∑ v : Fin n → X, a v * ((σ.sign : ℂ) *
        (if v = word ∘ σ.symm then 1 else 0))) = a word := by
    rw [Finset.sum_eq_single (word ∘ σ.symm)]
    · rw [ite_eq_left rfl, mul_one, hAlt]
      rw [mul_comm (Equiv.Perm.sign σ.symm : ℂ) (a word), mul_assoc]
      rcases Int.units_eq_one_or σ.sign with h | h <;>
        simp [Equiv.Perm.sign_symm, h]
    · intro v _ hv
      rw [ite_eq_right hv, mul_zero, mul_zero]
    · simp
  simp only [hTerm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero), one_mul]

/-- Other receiving degrees remain in the original section polynomial
while the ordered coefficient test extracts the selected degree. -/
theorem uvFieldSectionCoefficientTest_degreeSum
    {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (word : Fin n → X)
    (degrees : Finset ℕ) (hn : n ∈ degrees) (a : ∀ j, (Fin j → X) → ℂ)
    (hAlt : ∀ v (σ : Equiv.Perm (Fin n)), a n (v ∘ σ) = (σ.sign : ℂ) * a n v) :
    uvFieldSectionCoefficientTest word
      (∑ j ∈ degrees, (j.factorial : ℂ)⁻¹ • ∑ v : Fin j → X, a j v •
        ExteriorAlgebra.ιMulti ℂ j (fun l => Pi.single (v l) (1 : ℂ))) = a n word := by
  rw [map_sum, Finset.sum_eq_single_of_mem n hn]
  · exact uvFieldSectionCoefficientTest_orderedSum word (a n) hAlt
  · intro j _ hj
    simp only [map_smul, map_sum, uvFieldSectionCoefficientTest_otherDegree word hj,
      smul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3

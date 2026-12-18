-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesExternalLog
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! # Moving the total source degree into the formal coupling degree -/

public section

open Classical PowerSeries
open scoped BigOperators Polynomial

namespace TiltedIsing.Impl.RG

private noncomputable def sourceDegreeMonomial {U : Type*} [Fintype U] :
    Multiplicative (U →₀ ℕ) →* PowerSeries (AddMonoidAlgebra ℂ (U →₀ ℕ)) where
  toFun a := X ^ (∑ i, a.toAdd i) * C (AddMonoidAlgebra.single a.toAdd 1)
  map_one' := by simp [← AddMonoidAlgebra.one_def]
  map_mul' a b := by
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib,
      pow_add]
    rw [mul_mul_mul_comm (X ^ _) (C _) (X ^ _) (C _), ← map_mul,
      AddMonoidAlgebra.single_mul_single, mul_one]

/-- Redistribute the total degree of a source monomial to the coupling
variable while retaining its separate source labels. -/
noncomputable def referenceLatticeSourceDegreeShift {U : Type*} [Fintype U] :
    AddMonoidAlgebra ℂ⟦X⟧ (U →₀ ℕ) →ₐ[ℂ]
      PowerSeries (AddMonoidAlgebra ℂ (U →₀ ℕ)) :=
  AddMonoidAlgebra.liftNCAlgHom
    (PowerSeries.mapAlgHom AddMonoidAlgebra.singleZeroAlgHom)
    sourceDegreeMonomial (fun _ _ => Commute.all _ _)

theorem referenceLatticeSourceDegreeShift_single {U : Type*} [Fintype U]
    (a : U →₀ ℕ) (w : ℂ⟦X⟧) :
    referenceLatticeSourceDegreeShift (AddMonoidAlgebra.single a w) =
      X ^ (∑ i, a i) * (PowerSeries.map (AddMonoidAlgebra.singleZeroAlgHom
        (R := ℂ) (A := ℂ) (M := U →₀ ℕ)) w *
          C (AddMonoidAlgebra.single a 1)) := by
  simp only [referenceLatticeSourceDegreeShift, AddMonoidAlgebra.coe_liftNCAlgHom,
    AddMonoidAlgebra.liftNC_single]
  change PowerSeries.map (AddMonoidAlgebra.singleZeroAlgHom
    (R := ℂ) (A := ℂ) (M := U →₀ ℕ)) w *
    (X ^ (∑ i, a i) * C (AddMonoidAlgebra.single a (1 : ℂ))) = _
  ac_rfl

/-- Reading a source coefficient after shifting the total degree gives
the original coupling coefficient. -/
theorem referenceLatticeSourceDegreeShift_coeff {U : Type*} [Fintype U]
    (p : AddMonoidAlgebra ℂ⟦X⟧ (U →₀ ℕ)) (a : U →₀ ℕ) (r : ℕ) :
    (coeff (r + ∑ i, a i) (referenceLatticeSourceDegreeShift p)).coeff a =
      coeff r (p.coeff a) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
  | single b w =>
    rw [referenceLatticeSourceDegreeShift_single]
    by_cases h : b = a
    · subst b
      rw [coeff_X_pow_mul, mul_comm, coeff_C_mul, coeff_map]
      simp [AddMonoidAlgebra.singleZeroAlgHom, AddMonoidAlgebra.single_mul_single]
    · rw [coeff_X_pow_mul']
      split_ifs
      · rw [mul_comm, coeff_C_mul, coeff_map]
        simp [AddMonoidAlgebra.singleZeroAlgHom, AddMonoidAlgebra.single_mul_single, h]
      · simp [h]

/-- Shifting each nonempty labelled source contributes positive degree.
The constant of the shifted moment polynomial is the vacuum constant. -/
theorem referenceLatticeSourceDegreeShift_constantCoeff {U : Type*} [Fintype U]
    (w : Finset U → ℂ⟦X⟧) :
    constantCoeff (referenceLatticeSourceDegreeShift (firstSourceExternalMomentPolynomial w)) =
      AddMonoidAlgebra.single 0 (constantCoeff (w ∅)) := by
  unfold firstSourceExternalMomentPolynomial
  rw [map_sum, map_sum, Finset.sum_eq_single ∅]
  · simp [firstSourceLabelDegree, referenceLatticeSourceDegreeShift_single,
      ← AddMonoidAlgebra.one_def, AddMonoidAlgebra.singleZeroAlgHom]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    rfl
  · intro A _ hA
    simp [referenceLatticeSourceDegreeShift_single, hA]
  · simp

end TiltedIsing.Impl.RG

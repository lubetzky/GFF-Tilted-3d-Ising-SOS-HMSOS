-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherSourceDegree
public import TiltedIsing.Impl.RG.ReferenceLatticeHigherFormalLog
public import TiltedIsing.Impl.RG.FirstSourcesExponentialPolarization
import Mathlib.Tactic

/-! # Factoring the vacuum in the higher-source logarithm -/

public section

open Classical PowerSeries
open scoped BigOperators Polynomial

namespace TiltedIsing.Impl.RG

/-- The vacuum factor cancels from a nonempty squarefree source coefficient
of the formal logarithm. The total order controls the initial truncation
and the number of sources controls the normalized truncation. -/
theorem referenceLatticeHigherTaylor_remove_vacuum
    {U : Type*} [Fintype U] [Nonempty U]
    (w : Finset U → ℂ⟦X⟧) (hw : constantCoeff (w ∅) = 1) (r : ℕ) :
    let w' A := w A * (w ∅)⁻¹
    let a := firstSourceLabelDegree (Finset.univ : Finset U)
    coeff r ((referenceUV_finiteLog (Fintype.card U + r)
      (firstSourceExternalMomentPolynomial w - 1)).coeff a) =
    coeff r ((firstSourceExternalLogMomentPolynomial w').coeff a) := by
  intro w' a
  let v : AddMonoidAlgebra ℂ⟦X⟧ (U →₀ ℕ) := AddMonoidAlgebra.single 0 (w ∅)
  let P := firstSourceExternalMomentPolynomial w
  let Q := firstSourceExternalMomentPolynomial w'
  let e := referenceLatticeSourceDegreeShift (U := U)
  let n := Fintype.card U + r
  have hunit : w ∅ * (w ∅)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hw])
  have hw' : w' ∅ = 1 := hunit
  have hP : P = v * Q := by
    unfold P Q firstSourceExternalMomentPolynomial
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    dsimp only [v]
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    congr 1
    dsimp only [w']
    rw [mul_left_comm, hunit, mul_one]
  have hp0 : constantCoeff (e P) = 1 := by
    rw [referenceLatticeSourceDegreeShift_constantCoeff, hw, AddMonoidAlgebra.one_def]
  have hq0 : constantCoeff (e Q) = 1 := by
    rw [referenceLatticeSourceDegreeShift_constantCoeff, hw', map_one, AddMonoidAlgebra.one_def]
  have hv0 : constantCoeff (e v) = 1 := by
    rw [hP, map_mul, map_mul, hq0, mul_one] at hp0
    exact hp0
  have ha : a ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty U›
    intro h
    have h' := DFunLike.congr_fun h i
    simp [a] at h'
  have hdeg : r + (∑ i, a i) = n := by
    simp [a, n, add_comm]
  have hshift (p : AddMonoidAlgebra ℂ⟦X⟧ (U →₀ ℕ)) :
      (coeff n (e p)).coeff a = coeff r (p.coeff a) := by
    rw [← hdeg]
    exact referenceLatticeSourceDegreeShift_coeff p a r
  have hlog (p : AddMonoidAlgebra ℂ⟦X⟧ (U →₀ ℕ)) (hp : constantCoeff (e p) = 1) :
      (coeff n (logOf (e p))).coeff a =
        coeff r ((referenceUV_finiteLog n (p - 1)).coeff a) := by
    rw [referenceLattice_formalLog_coeff_finiteLog _ hp le_rfl, ← hshift]
    congr 2
    simp only [referenceUV_finiteLog, map_sum, map_sub, map_one, map_pow, map_smul]
  have hvac : coeff r ((referenceUV_finiteLog n (v - 1)).coeff a) = 0 := by
    have he : v - 1 = AddMonoidAlgebra.single 0 (w ∅ - 1) := by
      dsimp only [v]
      rw [AddMonoidAlgebra.single_sub, AddMonoidAlgebra.one_def]
    have hpow (k : ℕ) : (v - 1) ^ k = AddMonoidAlgebra.single 0 ((w ∅ - 1) ^ k) := by
      induction k with
      | zero => simp [AddMonoidAlgebra.one_def]
      | succ k ih => rw [pow_succ, ih, he, AddMonoidAlgebra.single_mul_single, zero_add, pow_succ]
    simp [referenceUV_finiteLog, hpow, ha, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  have hsplit := referenceLattice_formalLog_mul (e v) (e Q) hv0 hq0
  have hsplit' : logOf (e P) = logOf (e v) + logOf (e Q) := by
    rw [hP, map_mul, hsplit]
  have hread := congrArg (fun f => (coeff n f).coeff a) hsplit'
  change (coeff n (logOf (e P))).coeff a =
    (coeff n (logOf (e v) + logOf (e Q))).coeff a at hread
  simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hlog _ hp0,
    hlog _ hv0, hlog _ hq0, hvac, zero_add] at hread
  change coeff r ((referenceUV_finiteLog n (P - 1)).coeff a) = _
  rw [hread]
  congr 1
  unfold referenceUV_finiteLog firstSourceExternalLogMomentPolynomial
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply]
  symm
  apply Finset.sum_subset
  · intro k hk
    have h := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_range.mpr (by
      have hk' := Finset.mem_range.mp h.2
      dsimp [n]
      omega)⟩
  · intro k hk hkm
    have hmk : Fintype.card U < k := by
      have hk0 := (Finset.mem_erase.mp hk).1
      by_contra! h
      exact hkm (Finset.mem_erase.mpr ⟨hk0, Finset.mem_range.mpr (Nat.lt_succ_of_le h)⟩)
    rw [firstSourceExternalMomentPolynomial_sub_one w' hw']
    change _ • ((firstSourceExternalMomentPolynomial _) ^ k).coeff _ = _
    rw [firstSourceExternalMomentPolynomial_pow_coefficient_surjective _ (by simp)]
    rw [Finset.sum_eq_zero, smul_zero]
    intro f _
    exact ite_eq_right (fun hs => (Nat.not_le.mpr hmk) (by
      simpa using Fintype.card_le_of_surjective f hs))

end TiltedIsing.Impl.RG

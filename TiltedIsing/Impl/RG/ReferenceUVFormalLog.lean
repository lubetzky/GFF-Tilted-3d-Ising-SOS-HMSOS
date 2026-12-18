-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
import Mathlib.Tactic

/-! # Exact truncation for nilpotent and square-free logarithms -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical MvPowerSeries

/-- A positive-degree element of a square-free multi-index has exponent one
on its support. -/
theorem referenceUV_labelIndex_support_of_le {V : Type*} [Fintype V]
    (a : V →₀ ℕ) (ha : a ≤ referenceUV_labelIndex Finset.univ) :
    referenceUV_labelIndex a.support = a := by
  ext i
  have h := ha i
  simp only [referenceUV_labelIndex_apply, Finset.mem_univ, ite_true] at h
  simp only [referenceUV_labelIndex_apply, Finsupp.mem_support_iff]
  split_ifs <;> omega

/-- The logarithm at the full labeled coefficient depends only on the
square-free coefficients of its increment. -/
theorem referenceUV_finiteLog_congr_squarefree {V A : Type*} [Fintype V]
    [CommRing A] [Algebra ℂ A] (Z W : MvPowerSeries V A) (m : ℕ)
    (h : ∀ S : Finset V, coeff (referenceUV_labelIndex S) Z =
      coeff (referenceUV_labelIndex S) W) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V)) (referenceUV_finiteLog m Z) =
      coeff (referenceUV_labelIndex (Finset.univ : Finset V)) (referenceUV_finiteLog m W) := by
  simp only [referenceUV_finiteLog, map_sum, LinearMap.map_smul_of_tower]
  refine Finset.sum_congr rfl fun r _ => congrArg (_ • ·) ?_
  rw [coeff_pow, coeff_pow]
  refine Finset.sum_congr rfl fun a ha => Finset.prod_congr rfl fun i hi => ?_
  have hsum := (Finset.mem_finsuppAntidiag.mp ha).1
  have hai : a i ≤ referenceUV_labelIndex (Finset.univ : Finset V) := by
    intro j
    rw [← hsum, Finsupp.finsetSum_apply]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (a i j)) hi
  rw [← referenceUV_labelIndex_support_of_le (a i) hai]
  exact h _

/-- The labeled increment agrees with the partition moments on nonempty
square-free indices and vanishes at the empty index. -/
theorem referenceUV_labeledIncrement_coeff {V A : Type*} [Fintype V] [CommRing A]
    (moment : Finset V → A) (S : Finset V) :
    coeff (referenceUV_labelIndex S) (referenceUV_labeledIncrement moment) =
      if S = ∅ then 0 else moment S := by
  have hinj : Function.Injective (referenceUV_labelIndex (V := V)) := by
    intro S T h
    ext i
    have hi := congrArg (fun f : V →₀ ℕ => f i) h
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢
  simp only [referenceUV_labeledIncrement, map_sum, coeff_monomial, hinj.eq_iff]
  by_cases h : S = ∅
  · rw [ite_eq_left h]
    apply Finset.sum_eq_zero
    intro T hT
    have hST : S ≠ T := fun he => (Finset.mem_erase.mp hT).1 (he ▸ h)
    simp [hST]
  · rw [ite_eq_right h, Finset.sum_eq_single S, ite_eq_left rfl]
    · intro T _ hT
      simp [Ne.symm hT]
    · exact fun hS => (hS (Finset.mem_erase.mpr
        ⟨h, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩)).elim

/-- At finite probe dimension the nilpotent logarithm is independent
of the cutoff once the increment's next power is zero. -/
theorem referenceUV_finiteLog_eq_of_pow_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    (x : A) {m n : ℕ} (hmn : m ≤ n) (hx : x ^ (m + 1) = 0) :
    referenceUV_finiteLog n x = referenceUV_finiteLog m x := by
  symm
  unfold referenceUV_finiteLog
  refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.range_mono (by omega))) ?_
  intro k hk hnot
  have hkm : m + 1 ≤ k := by
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hk
    by_contra! h
    exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr h⟩)
  rw [pow_eq_zero_of_le hkm hx, smul_zero]

/-- The component beyond the number of occurrence labels vanishes. This
explains why the finite logarithm computes the labeled coefficient even
when the full generating series has a scalar interaction contribution. -/
theorem referenceUV_labeledIncrement_coeff_pow_eq_zero {V A : Type*}
    [Fintype V] [CommRing A] (moment : Finset V → A) {r : ℕ} (hr : Fintype.card V < r) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_labeledIncrement moment ^ r) = 0 := by
  rw [referenceUV_labeledIncrement_coeff_pow]
  apply Finset.sum_eq_zero
  intro f _
  refine ite_eq_right (fun hf => ?_)
  exact hr.not_ge (by simpa using Fintype.card_le_of_surjective f hf)

/-- The full labeled coefficient stabilizes at the number of labels,
independently of all higher square-free logarithm truncations. -/
theorem referenceUV_labeledLog_stabilizes {V A : Type*} [Fintype V]
    [CommRing A] [Algebra ℂ A] (moment : Finset V → A)
    (n : ℕ) (hn : Fintype.card V ≤ n) :
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog n (referenceUV_labeledIncrement moment)) =
    coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V) (referenceUV_labeledIncrement moment)) := by
  simp only [referenceUV_finiteLog, map_sum, LinearMap.map_smul_of_tower]
  symm
  refine Finset.sum_subset (Finset.erase_subset_erase _ (Finset.range_mono (by omega))) ?_
  intro k hk hnmem
  have hgt : Fintype.card V < k := by
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp hk
    by_contra! h
    exact hnmem (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by omega)⟩)
  rw [referenceUV_labeledIncrement_coeff_pow_eq_zero moment hgt, smul_zero]

end TiltedIsing.Impl.RG

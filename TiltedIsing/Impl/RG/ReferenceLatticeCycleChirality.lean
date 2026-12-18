-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
public import TiltedIsing.Impl.RG.ReferenceDensityGroupedWick
import Mathlib.Tactic

/-! # Chirality of carrier cycles -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A free-current cycle with mixed chiralities has zero weight on any carrier. -/
theorem referenceLatticeCarrierCycleOrderWeight_eq_zero_of_mixedChirality
    {A : Type*} [Fintype A] [DecidableEq A]
    (D : ReferenceLatticeCarrierDatum) (χ : A → Bool) (σ : Equiv.Perm A)
    (hσ : ∀ i j, σ.SameCycle i j) (p : A → ℤ × ℤ)
    (hmixed : ∃ i j, χ i ≠ χ j) :
    (∑ b : A → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)), ∏ i,
      referenceLatticeCarrierDensityMatrix D (χ i) (p i) (b i) (b (σ i)) *
        (D.volume * D.multiplier (referenceLatticeCarrierDecode D (b i)).1
          (referenceLatticeCarrierDecode D (b i)).2)) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  by_contra hn
  have h i : (referenceLatticeCarrierDecode D (b i)).1 = χ i ∧
      (referenceLatticeCarrierDecode D (b (σ i))).1 = χ i := by
    by_contra hbad
    have hD : referenceLatticeCarrierDensityMatrix D (χ i) (p i) (b i) (b (σ i)) = 0 := by
      simp only [referenceLatticeCarrierDensityMatrix]
      rw [ite_eq_right (fun hi => hbad ⟨hi.1, hi.2.1⟩)]
    exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) (by simp [hD])
  have hstep i : χ (σ i) = χ i := (h (σ i)).1.symm.trans (h i).2
  obtain ⟨i, j, hij⟩ := hmixed
  obtain ⟨n, hn', rfl⟩ := (hσ i j).exists_pow_eq'
  apply hij
  clear hn' hij
  symm
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]

/-- Grouping signed cycles preserves the mixed-chirality cancellation. -/
theorem referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_mixedChirality
    {A : Type*} [Fintype A] [DecidableEq A]
    (D : ReferenceLatticeCarrierDatum) (χ : A → Bool) (p : A → ℤ × ℤ)
    (hmixed : ∃ i j, χ i ≠ χ j) :
    referenceDensityGroupedCycleWeight
      (fun i => referenceLatticeCarrierDensityMatrix D (χ i) (p i))
      (fun j => D.volume * D.multiplier (referenceLatticeCarrierDecode D j).1
        (referenceLatticeCarrierDecode D j).2) = 0 := by
  unfold referenceDensityGroupedCycleWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [referenceLatticeCarrierCycleOrderWeight_eq_zero_of_mixedChirality
    D χ σ.val σ.property p hmixed, mul_zero]

end TiltedIsing.Impl.RG

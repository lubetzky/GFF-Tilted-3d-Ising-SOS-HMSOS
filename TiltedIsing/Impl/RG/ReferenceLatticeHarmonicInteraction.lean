-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticePolarizedCoefficient
import Mathlib.Tactic

/-! # The zero-transfer interaction on the carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Fourier sample selecting only the zero-transfer interaction. -/
@[expose] def referenceLatticeHarmonicSample (p : ℤ × ℤ) : ℂ :=
  if p = 0 then 1 else 0

/-- A product of harmonic samples selects the all-zero assignment. -/
theorem referenceLatticeHarmonicSample_prod {ι : Type*} [Fintype ι]
    (t : ι → ℤ × ℤ) :
    (∏ i, referenceLatticeHarmonicSample (t i)) =
      if ∀ i, t i = 0 then 1 else 0 := by
  by_cases h : ∀ i, t i = 0
  · simp [referenceLatticeHarmonicSample, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hp : (∏ i, referenceLatticeHarmonicSample (t i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [referenceLatticeHarmonicSample, hi]
    simp [h, hp]

/-- Weighting every leg by a potential with value one at zero gives the
same zero-sector selector. -/
theorem referenceLatticeHarmonicSample_weighted_prod {ι : Type*} [Fintype ι]
    (v : (ℤ × ℤ) → ℂ) (hv : v 0 = 1) (t : ι → ℤ × ℤ) :
    (∏ i, v (t i) * referenceLatticeHarmonicSample (t i)) =
      if ∀ i, t i = 0 then 1 else 0 := by
  by_cases h : ∀ i, t i = 0
  · simp [h, hv, referenceLatticeHarmonicSample]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hp : (∏ i, v (t i) * referenceLatticeHarmonicSample (t i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [referenceLatticeHarmonicSample, hi]
    simp [h, hp]

/-- Any retained mode witnesses that zero belongs to the carrier difference set. -/
theorem referenceLatticeCarrier_zero_mem_differenceSet
    (D : ReferenceLatticeCarrierDatum) (k : ReferenceLatticeCarrierMode D) :
    0 ∈ referenceLatticeCarrierDifferenceSet D := by
  unfold referenceLatticeCarrierDifferenceSet
  apply Finset.mem_image.mpr
  refine ⟨(k, k), Finset.mem_univ _, ?_⟩
  simp

/-- The harmonic sample extracts the zero momentum term whenever it is present
in the finite carrier difference set. -/
theorem referenceLatticeCarrierInteraction_harmonic
    (D : ReferenceLatticeCarrierDatum) (g : ℂ)
    (h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D) :
    referenceLatticeCarrierInteraction D g referenceLatticeHarmonicSample =
      (g * D.volume) •
        (referenceLatticeCarrierDensityFourier D true 0 *
          referenceLatticeCarrierDensityFourier D false 0) := by
  classical
  unfold referenceLatticeCarrierInteraction
  rw [Finset.sum_eq_single 0]
  · simp [referenceLatticeHarmonicSample]
  · intro p hp hne
    simp [referenceLatticeHarmonicSample, hne]
  · exact fun h => (h h0).elim

/-- If zero is absent from the difference set, the carrier has no density modes. -/
theorem referenceLatticeCarrierDensityFourier_eq_zero_of_zero_not_mem
    (D : ReferenceLatticeCarrierDatum) (h0 : 0 ∉ referenceLatticeCarrierDifferenceSet D)
    (ω : Bool) (p : ℤ × ℤ) :
    referenceLatticeCarrierDensityFourier D ω p = 0 := by
  unfold referenceLatticeCarrierDensityFourier Grassmann.bilinearForm
  apply Finset.sum_eq_zero
  intro i hi
  exact (h0 (referenceLatticeCarrier_zero_mem_differenceSet D
    (referenceLatticeCarrierDecode D i).2)).elim

/-- Harmonic extraction holds also for the empty carrier. -/
theorem referenceLatticeCarrierInteraction_harmonic_all
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) :
    referenceLatticeCarrierInteraction D g referenceLatticeHarmonicSample =
      (g * D.volume) •
        (referenceLatticeCarrierDensityFourier D true 0 *
          referenceLatticeCarrierDensityFourier D false 0) := by
  by_cases h0 : 0 ∈ referenceLatticeCarrierDifferenceSet D
  · exact referenceLatticeCarrierInteraction_harmonic D g h0
  · rw [referenceLatticeCarrierDensityFourier_eq_zero_of_zero_not_mem D h0 true 0]
    simp only [zero_mul, smul_zero]
    unfold referenceLatticeCarrierInteraction
    apply Finset.sum_eq_zero
    intro p hp
    rw [referenceLatticeCarrierDensityFourier_eq_zero_of_zero_not_mem D h0 true p]
    simp

end TiltedIsing.Impl.RG

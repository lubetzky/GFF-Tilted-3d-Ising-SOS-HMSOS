-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedOrderedTransport
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectionFactors

/-! # Factoring chiral multipliers from ordered selections

At a fixed retained word the contracted chiral product is common to all
selections. This transports the finite ordered sum without treating it as an
endpoint identification.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- Factor the chiral multiplier out of the ordered sum for a retained word.
The reference selection is only a choice of representative of that word. -/
theorem referencePlanar_physicalWidth_chiral_orderedSum_factor {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0)
    (u : {t // t ∈ referenceUV_bareSelections r q f})
    (hu : referenceUV_bareRetainedWord χ u = α) :
    (∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
        (fun x => referencePlanar_barePotential
          (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
          (referencePlanar_bareSelection χ t j).bandLogDensity
            (fun ω z => c ω * referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
        (fun x => referenceUV_reanchor j
          (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i))))) =
    (∏ i, c ((referencePlanar_bareSelection χ u j).blackChirality i)) •
      ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
        ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
          referencePlanar_widthSelectedLog (s / Real.sqrt Δ) χ t j h n) := by
  rw [referencePlanar_physicalWidth_chiral_orderedSum s Δ hs hΔ M h n hh hM χ α j D c]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have htword : referenceUV_bareRetainedWord χ t = α := (Finset.mem_filter.mp ht).2
  rw [referencePlanar_bareSelection_chiral_product_eq_of_word χ t u j j c hc
    (htword.trans hu.symm)]

/-- The contracted-row product is the original black-slot product divided by
its retained black-field contribution. This formula is independent of the
selection and remains meaningful when the retained-word class is empty. -/
theorem referencePlanar_bareSelection_chiral_product_explicit {r q f : ℕ}
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) =
    (∏ z : ReferenceUVBareSlot r q,
      if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm z).2.val % 2 = 0
      then c (referenceUV_bareChirality χ ((jetKernelOneStepInputEnum
        (referenceUV_bareDegree r q)).symm z)) else 1) /
    (∏ i, if (referenceUV_bareRetainedWord χ t i).2
      then c (referenceUV_bareRetainedWord χ t i).1 else 1) := by
  apply (eq_div_iff ?_).2
  · exact (referencePlanar_bareSelection_chiral_factors χ t j c).symm
  · apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    split_ifs
    · exact hc _
    · exact one_ne_zero

/-- The ordered-sum factor uses only the original slots and the retained word,
including when the selection set for that word is empty. -/
theorem referencePlanar_physicalWidth_chiral_orderedSum_explicit {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ)
    (hc : ∀ ω, c ω ≠ 0) :
    (∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
        (fun x => referencePlanar_barePotential
          (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
          (referencePlanar_bareSelection χ t j).bandLogDensity
            (fun ω z => c ω * referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
        (fun x => referenceUV_reanchor j
          (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i))))) =
    ((∏ z : ReferenceUVBareSlot r q,
      if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm z).2.val % 2 = 0
      then c (referenceUV_bareChirality χ ((jetKernelOneStepInputEnum
        (referenceUV_bareDegree r q)).symm z)) else 1) /
      (∏ i, if (α i).2 then c (α i).1 else 1)) •
      ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
        ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
          referencePlanar_widthSelectedLog (s / Real.sqrt Δ) χ t j h n) := by
  rw [referencePlanar_physicalWidth_chiral_orderedSum s Δ hs hΔ M h n hh hM χ α j D c]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have htword : referenceUV_bareRetainedWord χ t = α := (Finset.mem_filter.mp ht).2
  rw [referencePlanar_bareSelection_chiral_product_explicit χ t j c hc, htword]

end TiltedIsing.Impl.RG

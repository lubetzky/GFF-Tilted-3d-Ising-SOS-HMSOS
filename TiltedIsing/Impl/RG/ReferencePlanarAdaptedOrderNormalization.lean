-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedBareProduct

/-! # Order-by-order adapted normalization

The Jacobian and the chiral factors are combined before summing coupling
orders. The retained-field factor is displayed explicitly.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- At fixed coupling and source order, the transported ordered selection sum
has one common factor, including the pinned-site Jacobian. -/
theorem referencePlanar_physicalWidth_orderedSum_by_order {r q f : ℕ}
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
    (((c false * c true)^r * ∏ i, c (χ i)) /
      (∏ i, if (α i).2 then c (α i).1 else 1)) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
        ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
          referenceUV_bareRetainedWord χ t = α),
          referencePlanar_widthSelectedLog (s / Real.sqrt Δ) χ t j h n) := by
  rw [referencePlanar_physicalWidth_chiral_orderedSum_explicit s Δ hs hΔ M h n hh hM χ α j D c hc,
    referencePlanar_bare_chiral_product, Finset.smul_sum]
  simp only [Finset.smul_sum]

/-- For positive coupling order, the pinned Jacobian separates into a fixed
source factor and one factor per additional interaction vertex. -/
theorem referencePlanar_pinnedJacobian_by_order (J : ℝ) (r q : ℕ) (hr : 0 < r) :
    J ^ (2*r+q-1) = J ^ (q+1) * (J^2) ^ (r-1) := by
  have he : 2*r+q-1 = (q+1) + 2*(r-1) := by omega
  rw [he, pow_add, pow_mul]

end TiltedIsing.Impl.RG

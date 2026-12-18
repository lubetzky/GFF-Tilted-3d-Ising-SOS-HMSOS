-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedChiralMeasure
public import TiltedIsing.Impl.RG.ReferencePlanarWidthFamily

/-! # Ordered selection transport

The change of variables and chiral covariance factors commute with the finite
ordered selection sum. The factors are still selection dependent; this is not
an identification of the symmetrized endpoint.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- Transport the complete finite ordered selection sum, retaining each chiral
row product and the pinned Jacobian. -/
theorem referencePlanar_physicalWidth_chiral_orderedSum {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) :
    (∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
        (fun x => referencePlanar_barePotential
          (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
          (referencePlanar_bareSelection χ t j).bandLogDensity
            (fun ω z => c ω * referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
        (fun x => referenceUV_reanchor j
          (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i))))) =
    ∑ t ∈ Finset.univ.filter (fun t : {t // t ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ t = α),
      (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) •
      ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
        referencePlanar_widthSelectedLog (s / Real.sqrt Δ) χ t j h n) := by
  apply Finset.sum_congr rfl
  intro t ht
  simpa [referencePlanar_widthSelectedLog, Function.comp_def] using
    referencePlanar_physicalWidth_chiral_selectedMeasure s Δ hs hΔ M h n hh hM χ t j D c

end TiltedIsing.Impl.RG

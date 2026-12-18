-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedPhysicalWidth
public import TiltedIsing.Impl.RG.ReferencePlanarChiralHomogeneity
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedUVBand

/-! # Chiral factors in the adapted selected measure

The pinned coordinate Jacobian and all contracted covariance row factors are
retained separately. This is a finite-selection ingredient, not the endpoint.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Coordinate transport of a selected measure with arbitrary chiral covariance
factors, at the physical Gaussian width. -/
theorem referencePlanar_physicalWidth_chiral_selectedMeasure {r q f : ℕ}
    [Nonempty (Fin (r+q))] (s Δ : ℝ) (hs : 0 < s) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (D : AdaptedInfraredCutoffData) (c : Bool → ℂ) :
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential
        (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
        (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => c ω * referencePlanar_spatialBand h n ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) •
    ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) ^ (2*r+q-1) •
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (referencePlanar_widthSelectedDensity (s / Real.sqrt Δ) χ t j h n)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i)))) := by
  rw [(referencePlanar_bareSelection χ t j).chiral_scaled_measure]
  rw [referencePlanar_physicalWidth_selectedMeasure s Δ hs hΔ M h n hh hM χ t j D]

/-- The actual adapted Fourier band supplies the explicit chiral row factors
and Fourier Jacobian in the selected-measure transport. -/
theorem referencePlanar_adaptedFourier_selectedMeasure {r q f : ℕ}
    [Nonempty (Fin (r+q))] (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (Δ : ℝ) (hΔ : 0 < Δ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) :
    let s := infraredScale D.shell 0
    let J := s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|
    let c := fun ω : Bool => ((s : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ * (J : ℂ)
    let K := fun ω x => ∑ k ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ p, Complex.exp (Complex.I *
        ((momentumPairing (D.A (s⁻¹ • p)) (-x) : ℝ) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (k : ℤ)) p : ℂ) /
          linearDispersion D.shell (if ω then 0 else 1) p)
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (fun x => referencePlanar_barePotential
        (fun z => referencePlanar_widthPotential (s / Real.sqrt Δ) (D.A (s⁻¹ • z))) x *
        (referencePlanar_bareSelection χ t j).bandLogDensity
          (fun ω z => K ω (D.A (s⁻¹ • z))) x)).map
      (fun x => referenceUV_reanchor j
        (fun i => D.A (s⁻¹ • x (referenceUV_bareOutputSite t i)))) =
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) •
    (J ^ (2*r+q-1) •
    ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite t j)).withDensityᵥ
      (referencePlanar_widthSelectedDensity (s / Real.sqrt Δ) χ t j h n)).map
      (fun x => referenceUV_reanchor j (fun i => x (referenceUV_bareOutputSite t i)))) := by
  have hs : 0 < infraredScale D.shell 0 := by
    simp [infraredScale, D.shell.dStar.property]
  dsimp only
  have hK : ∀ ω x, (∑ k ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ p, Complex.exp (Complex.I *
        ((momentumPairing (D.A ((infraredScale D.shell 0)⁻¹ • p)) (-x) : ℝ) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (k : ℤ)) p : ℂ) /
          linearDispersion D.shell (if ω then 0 else 1) p)) =
      (((infraredScale D.shell 0 : ℂ) * (if ω then Complex.I else -Complex.I))⁻¹ *
        ((infraredScale D.shell 0)^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap| : ℝ)) *
          referencePlanar_spatialBand h n ω x := by
    intro ω x
    rw [referencePlanar_adapted_spatialBand D hχ]
    simp only [Complex.real_smul]
    ring
  simp_rw [hK]
  exact referencePlanar_physicalWidth_chiral_selectedMeasure _ Δ hs hΔ M h n hh hM χ t j D _

end TiltedIsing.Impl.RG

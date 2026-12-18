-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedPinnedMeasure

/-! # Coordinate transport of selected planar data

These identities isolate the potential and output maps in the change of
variables for a pinned selected coefficient. They do not assert equality of
its logarithmic density or of the resulting vector measures.
-/

public section

namespace TiltedIsing.Impl.RG

/-- A linear coordinate change transports every potential edge simultaneously. -/
theorem referencePlanar_barePotential_linear {r q : ℕ}
    (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ → ℂ)
    (x : ReferenceUVBarePositions r q) :
    referencePlanar_barePotential v (fun i => T (x i)) =
      referencePlanar_barePotential (v ∘ T) x := by
  simp [referencePlanar_barePotential, ← map_sub, Function.comp_def]

/-- Selecting output sites and reanchoring commutes with a linear change of
coordinates, including when an output site is repeated. -/
theorem referencePlanar_selectedOutput_linear {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (x : ReferenceUVBarePositions r q) :
    referenceUV_reanchor j (fun i => T (x (referenceUV_bareOutputSite s i))) =
      fun i => T (referenceUV_reanchor j
        (fun i => x (referenceUV_bareOutputSite s i)) i) := by
  exact referencePlanar_linear_reanchor T j _

/-- Transforming positions in the occurrence covariance is equivalent to
transforming the band kernel. -/
theorem referencePlanar_bandOccurrenceCovariance_linear {q : ℕ}
    (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (K : Bool → ℝ × ℝ → ℂ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    referenceUV_bandOccurrenceCovariance K χ χ' (fun i => T (x i)) (fun i => T (y i)) =
      referenceUV_bandOccurrenceCovariance (fun ω z => K ω (T z)) χ χ' x y := by
  ext i j
  simp [referenceUV_bandOccurrenceCovariance, map_sub]

/-- The finite logarithmic readout of a bare selection commutes with a
linear change of its site coordinates and the corresponding band pullback. -/
theorem referencePlanar_bareSelection_bandLogDensity_linear {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (K : Bool → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions r q) :
    (referencePlanar_bareSelection χ s j).bandLogDensity K (fun i => T (x i)) =
      (referencePlanar_bareSelection χ s j).bandLogDensity (fun ω z => K ω (T z)) x := by
  simp [ReferenceUVSelectedCoefficient.bandLogDensity, referencePlanar_bareSelection,
    referenceUV_bareSelectedCoefficient, referenceUV_bandOccurrenceCovariance, map_sub]

/-- The full selected density, including all potential edges and the
finite Gaussian logarithm, is covariant under a linear coordinate pullback. -/
theorem referencePlanar_selectedDensity_linear {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (v : ℝ × ℝ → ℂ) (K : Bool → ℝ × ℝ → ℂ)
    (x : ReferenceUVBarePositions r q) :
    referencePlanar_barePotential v (fun i => T (x i)) *
      (referencePlanar_bareSelection χ s j).bandLogDensity K (fun i => T (x i)) =
    referencePlanar_barePotential (v ∘ T) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity (fun ω z => K ω (T z)) x := by
  rw [referencePlanar_barePotential_linear, referencePlanar_bareSelection_bandLogDensity_linear]

end TiltedIsing.Impl.RG

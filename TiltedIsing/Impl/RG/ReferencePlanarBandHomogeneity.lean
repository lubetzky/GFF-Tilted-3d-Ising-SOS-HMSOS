-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusDilationLog

/-! # Homogeneity of the selected planar band density -/

public section
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A common scalar multiplier of the band contributes once per contracted
black-white pair to the selected logarithmic density. -/
theorem ReferenceUVSelectedCoefficient.bandLogDensity_mul {X G I V : Type*}
    [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (K : Bool → ℝ × ℝ → ℂ)
    (μ : ℂ) (x : X) :
    a.bandLogDensity (fun ω z => μ * K ω z) x = μ ^ a.contractedPairs * a.bandLogDensity K x := by
  have hc : referenceUV_bandOccurrenceCovariance (fun ω z => μ * K ω z)
      a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x) =
      μ • referenceUV_bandOccurrenceCovariance K a.blackChirality a.whiteChirality
        (a.blackPosition x) (a.whitePosition x) := by
    ext i j
    simp [referenceUV_bandOccurrenceCovariance, Matrix.smul_apply, mul_ite]
  unfold ReferenceUVSelectedCoefficient.bandLogDensity
  rw [hc]
  simp only [referenceUV_gaussianPartitionSeries_log_coeff]
  exact a.logCoord_covariance_smul _ μ x

/-- A chirality-dependent band multiplier acts on the black index of the
occurrence covariance. The zero entries for unequal chiralities are retained. -/
theorem referencePlanar_bandOccurrenceCovariance_chiral_mul {q : ℕ}
    (K : Bool → ℝ × ℝ → ℂ) (c : Bool → ℂ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    referenceUV_bandOccurrenceCovariance (fun ω z => c ω * K ω z) χ χ' x y =
      Matrix.of (fun i j => c (χ i) *
        referenceUV_bandOccurrenceCovariance K χ χ' x y i j) := by
  ext i j
  simp [referenceUV_bandOccurrenceCovariance, mul_ite]

end TiltedIsing.Impl.RG

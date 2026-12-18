-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgCore
public import TiltedIsing.Impl.RG.HeightCurrentGaussianLimit
public import TiltedIsing.Impl.RG.JointLawFromProducers
public import TiltedIsing.Impl.RG.RouteDSelectedDiagonalMass

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology ProbabilityTheory

namespace TiltedIsing.V2

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Height
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Re-express the covariance statement's logarithmic variance with the GFF
normalization and determinant-one variance slot. -/
theorem tied_of_card (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (aStar : ℝ)
    (AD Ld : Plane ≃ₗ[ℝ] Plane) (ha : 0 < aStar)
    (hv : CoefficientRgLogHeightVariance μ aStar AD Ld) :
    CoefficientRgLogHeightVariance μ
      ((Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) ^ 2)
      (LinearEquiv.refl ℝ Plane) Ld := by
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hpos : 0 < |LinearMap.det AD.toLinearMap| := abs_pos.2 hdet
  have hq : 0 ≤ aStar / |LinearMap.det AD.toLinearMap| := (div_pos ha hpos).le
  have hc : (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) ^ 2 /
      (Real.pi * |LinearMap.det (LinearEquiv.refl ℝ Plane).toLinearMap|) =
      aStar / (Real.pi * |LinearMap.det AD.toLinearMap|) := by
    rw [Real.sq_sqrt hq, LinearEquiv.refl_toLinearMap, LinearMap.det_id, abs_one, mul_one]
    field_simp
  unfold CoefficientRgLogHeightVariance at hv ⊢
  rw [hc]
  exact hv

/-- The joint law statements retain the cold threshold and covariance data. -/
theorem core_of_cards (F : Family) (hF : Admissible F)
    (hBrouwer : BrouwerFixedPointInput) (hJoint : Packet10JointLawCards F hF)
    (hMassDiagonal : SelectedDiagonalMass F) (hparity : HoneycombTorusParitySignInput)
    (hexistence : FreeLiquidLawExistenceInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input) :
    SectorHeightCore F ∧ ∀ m, F.marks = some m → WitnessTail F m := by
  let hRouteD := packet10_conclusions_of_approvedInputs_and_jointLaw_and_selectedDiagonalMass_routeD
    hBrouwer F hF hJoint hMassDiagonal hparity hexistence hPrinted
  obtain ⟨β₀, hβ₀, hCold⟩ := hJoint
  refine ⟨?_, hRouteD.2⟩
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hRange hβ₀β
  intro x y hx
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ₀β hRange x y hx
  let hP8Card := hP8
  obtain ⟨aStar, Ld, hParams, hVariance, _, hSecond⟩ := hP8
  let σ := Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)
  have hσ : 0 < σ := by
    dsimp [σ]
    apply Real.sqrt_pos.2
    exact div_pos hParams.1 (abs_pos.2 (by
      rw [← LinearEquiv.coe_det]
      exact Units.ne_zero _))
  obtain ⟨aStar', Ld', hParams', hGFF'⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8Card hP9
  have hGFF : HasGFFScalingLimit (hmsosDiagonalHeightLaw ν) σ Ld := by
    intro m f hf
    have hLimit := hGFF' m f hf
    have hCovariance :
        Matrix.of (fun i j => TiltedIsing.gffCovariance σ Ld (f i) (f j)) =
          Matrix.of (fun i j => TiltedIsing.gffCovariance
            (Real.sqrt (aStar' / |LinearMap.det AD.toLinearMap|)) Ld' (f i) (f j)) := by
      ext i j
      exact tendsto_nhds_unique
        (hParams.2.2 ⟨f i, (hf i).1, (hf i).2.1⟩ ⟨f j, (hf j).1, (hf j).2.1⟩
          (hf i).2.2 (hf j).2.2).2
        (hParams'.2.2 ⟨f i, (hf i).1, (hf i).2.1⟩ ⟨f j, (hf j).1, (hf j).2.1⟩
          (hf i).2.2 (hf j).2.2).2
    refine ⟨?_, ?_⟩
    · rw [hCovariance]
      exact hLimit.1
    · have hGaussian := congrArg (multivariateGaussian 0) hCovariance
      simpa only [hGaussian, σ] using hLimit.2
  have hVarianceTied := tied_of_card (hmsosDiagonalHeightLaw ν) aStar AD Ld hParams.1 hVariance
  exact ⟨hRange, ν, hSector, hMixing, hSecond,
    σ, hσ, Ld, by simpa [σ] using hVarianceTied, hGFF⟩

end TiltedIsing.V2

end

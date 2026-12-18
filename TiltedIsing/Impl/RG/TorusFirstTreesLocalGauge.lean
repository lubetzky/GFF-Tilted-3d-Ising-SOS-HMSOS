-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepExternalFourierInversion
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.TorusFatTransformationKernel
import Mathlib.Tactic

/-! # Local twist gauges of the actual connected factors -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge

/-- The local white-row gauge on a physical input position. -/
@[expose] noncomputable def torusFirstTreesWhiteSiteGauge
    (y : Fin 3 → ℂ) (w : HexCoord) : ℂ :=
  (torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates w))⁻¹

/-- The local black-column gauge includes the common white-mode
normalization of the original Fourier transformation. -/
@[expose] noncomputable def torusFirstTreesBlackSiteGauge
    (y : Fin 3 → ℂ) (b : HexCoord) : ℂ :=
  torusFirstStepModeGauge y * torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates b)

private theorem orientationCharacter_ne_zero (y : Fin 3 → ℂ) (x : HexCoord) :
    torusFirstStepOrientationCharacter y x ≠ 0 := by
  intro h
  simpa [h] using torusFirstStepOrientationCharacter_norm y x

private theorem orientationCharacter_edge
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin 3) :
    torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates (honeycombOffset i)) =
      torusFirstStepModeGauge y * y i := by
  have hg := torusFirstStepOrientationCharacter_generators y hy₀ hy₁ hy₂
  fin_cases i
  · exact hg.2
  · exact hg.1
  · have hne : y 1 ≠ 0 := by
      intro h
      simp [h] at hy₁
    have h := rgTorusLocalTwistGauge_step y 0 hy₀ hne hy₂ 2
    have hphase : 1 = torusFirstStepModeGauge y * y 2 := by
      simpa [rgTorusLocalTwistGauge] using h
    change torusFirstStepOrientationCharacter y 0 = torusFirstStepModeGauge y * y 2
    rw [← hphase]
    exact AddChar.map_zero_eq_one _

/-- The product of the two local input gauges cancels the orientation
twist of the original paired edge coefficient, including the common
Fourier normalization of the white modes (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_projectedEdgeCoefficient_mul_siteGauges
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (b : HexCoord) (i : Fin 3) :
    let w := honeycombNeighborCoord b i
    rgBerezinEdgeCoefficient T D.cutoff.weights y
        (rgPlanarEdgeOrbit T (blackVertex b, whiteVertex w)) *
      (torusFirstTreesBlackSiteGauge y b * torusFirstTreesWhiteSiteGauge y w) =
        (Dimers.planeEdgeWeight D.cutoff.weights b w : ℂ) := by
  intro w
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let g := torusFirstStepModeGauge y
  have hW : w = b + honeycombOffset i := by
    fin_cases i <;> simp [w, honeycombNeighborCoord, honeycombOffset, sub_eq_add_neg]
  have hτ : τ (R w) = τ (R b) * (g * y i) := by
    rw [hW, map_add, AddChar.map_add_eq_mul]
    rw [orientationCharacter_edge y hy₀ hy₁ hy₂]
  have ho : (rgPlanarEdgeOrbit T (blackVertex b,whiteVertex w)).2 = i :=
    edgeOrientation_blackNeighbor b i
  rw [rgBerezinEdgeCoefficient, ho, rgBerezinLiquidEdgeWeight_eq_planeEdgeWeight D.cutoff.weights b]
  change _ * y i * ((g * τ (R b)) * (τ (R w))⁻¹) = _
  rw [hτ]
  have hg : g ≠ 0 := Complex.exp_ne_zero _
  have hyNorm : ‖y i‖ = 1 := by
    fin_cases i
    · change ‖y 0‖ = 1
      simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hy : y i ≠ 0 := norm_ne_zero_iff.mp (hyNorm ▸ one_ne_zero)
  let v : ℂ := (Dimers.planeEdgeWeight D.cutoff.weights b w : ℂ)
  have hτb : τ (R b) ≠ 0 := orientationCharacter_ne_zero y (R b)
  change v * y i * ((g * τ (R b)) * (τ (R b) * (g * y i))⁻¹) = v
  calc
    _ = v * ((τ (R b) * (g * y i)) * (τ (R b) * (g * y i))⁻¹) := by ring
    _ = v := by rw [mul_inv_cancel₀ (mul_ne_zero hτb (mul_ne_zero hg hy)), mul_one]

private theorem orientationCharacter_ratio (y : Fin 3 → ℂ) (x z : HexCoord) :
    let τ := torusFirstStepOrientationCharacter y
    (τ x)⁻¹ * τ z * τ (x-z) = 1 := by
  intro τ
  have hx : τ x ≠ 0 := orientationCharacter_ne_zero y x
  have hz : τ z ≠ 0 := orientationCharacter_ne_zero y z
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  calc
    _ = ((τ x)⁻¹ * τ x) * (τ z * (τ z)⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hx, mul_inv_cancel₀ hz, mul_one]

/-- The actual white-row, black-column fast covariance differs from its
local twisted-image version precisely by the same two input gauges. -/
theorem torusFirstTrees_actualFastPair_eq_gaugedLocalImage {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (b w : HexCoord) :
    let R := torusFirstStepModeCoordinates
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w-b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
      (torusFirstTreesWhiteSiteGauge y w * torusFirstTreesBlackSiteGauge y b) *
        firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
          (firstIntegrationFastKernel D.cutoff) (R (w-b)) := by
  intro R Γ τ
  let f := torusFirstStepActualFastQuotientValue (T := T) D.cutoff y
    ((R (w-b) : HexCoord) : HexCoord ⧸ Γ)
  have h := torusFirstStep_actualFastCovariance_eq_localImageSum (T := T) D y (R (w-b))
  change τ (R (w-b)) * f = _ at h
  rw [← h, torusFirstStepActualFastPhysicalValue, torusFirstStepModeQuotientEquiv_mk]
  change torusFirstStepModeGauge y * f =
    ((τ (R w))⁻¹ * (torusFirstStepModeGauge y * τ (R b))) * (τ (R (w-b)) * f)
  have hratio : (τ (R w))⁻¹ * τ (R b) * τ (R (w-b)) = 1 := by
    rw [map_sub]
    exact orientationCharacter_ratio y (R w) (R b)
  calc
    _ = (torusFirstStepModeGauge y * f) * 1 := (mul_one _).symm
    _ = _ := by rw [← hratio]; ring

/-- The local image of the actual external profile uses the character
ratio of its two endpoints, in the same mode coordinates as the fast
covariance. Both the ordinary and transformed profiles use this gauge. -/
theorem torusFirstTrees_actualExternalPair_eq_gaugedLocalImage {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (j : Fin 2) (x z : HexCoord) :
    let R := torusFirstStepModeCoordinates
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    torusFirstStepActualExternalQuotientValue (T := T) D y j (↑(R (x-z)) : HexCoord ⧸ Γ) =
      (τ (R x))⁻¹ * τ (R z) *
        firstStepTwistedImageSum Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
          (firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2*D.cutoff.d.1) j)
          (R (x-z)) := by
  intro R Γ τ
  have h := torusFirstStep_actualExternal_eq_localImageSum (T := T) D y j (R (x-z))
  rw [← h]
  change _ = ((τ (R x))⁻¹ * τ (R z)) *
    (τ (R (x-z)) * torusFirstStepActualExternalQuotientValue D y j _)
  rw [mul_assoc ((τ (R x))⁻¹ * τ (R z)) _ _ |>.symm, map_sub,
    orientationCharacter_ratio y (R x) (R z), one_mul]

end TiltedIsing.Impl.RG

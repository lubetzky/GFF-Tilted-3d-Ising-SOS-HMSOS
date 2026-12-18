-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
public import TiltedIsing.Impl.RG.PropFermionInputPlanar
import TiltedIsing.Impl.RG.TorusFatTransformationKernel

/-! # Cancellation of moving ultraviolet paired-edge gauges

The normalization of the original bare Kasteleyn coefficients is preserved
by the moving integration (Lemma 5.27 [`lem:moving-first-integration`]). The local Fourier gauges
cancel its orientation twists in an embedded word (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The direction character accounts for the bare orientation phase and the
common Fourier normalization, independently of any cutoff radius. -/
theorem torusFirstStep_orientationCharacter_offset (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) (i : Fin 3) :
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

/-- The two input phases of a lifted edge cancel its finite-volume twist at
the original weights, including for a one-edge source vertex. -/
theorem torusFirstTrees_movingEdgeCoefficient_mul_siteGauges
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (b : HexCoord) (i : Fin 3) :
    let z := honeycombNeighborCoord b i
    rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T (blackVertex b, whiteVertex z)) *
      (torusFirstTreesBlackSiteGauge y b * torusFirstTreesWhiteSiteGauge y z) =
      rgPlanarBerezinEdgeCoefficient w (fun _ => 1) (blackVertex b, whiteVertex z) := by
  intro z
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let g := torusFirstStepModeGauge y
  have hz : z = b + honeycombOffset i := by
    fin_cases i <;> simp [z, honeycombNeighborCoord, honeycombOffset, sub_eq_add_neg]
  have ht : τ (R z) = τ (R b) * (g * y i) := by
    rw [hz, map_add, AddChar.map_add_eq_mul, torusFirstStep_orientationCharacter_offset y hy₀ hy₁ hy₂]
  have ho : (rgPlanarEdgeOrbit T (blackVertex b, whiteVertex z)).2 = i :=
    edgeOrientation_blackNeighbor b i
  rw [rgBerezinEdgeCoefficient, ho, rgPlanarBerezinEdgeCoefficient_blackNeighbor]
  change rgBerezinLiquidEdgeWeight w i * y i * ((g * τ (R b)) * (τ (R z))⁻¹) = _
  have hunit : IsUnit (τ (R z)) := τ.val_isUnit _
  have hc : (τ (R z)) ≠ 0 := hunit.ne_zero
  let W := rgBerezinLiquidEdgeWeight w i
  calc
    W * y i * ((g * τ (R b)) * (τ (R z))⁻¹) =
        W * (τ (R z) * (τ (R z))⁻¹) := by
          rw [ht]
          ring
    _ = W := by rw [mul_inv_cancel₀ hc, mul_one]
    _ = _ := rgBerezinLiquidEdgeWeight_eq_planeEdgeWeight w b i

/-- For a joint chart, the product of projected paired-edge factors and
the input gauges is exactly the planar product. This applies to both
labels of a physical interaction and to singleton bare-source vertices. -/
theorem torusFirstTrees_movingPlanarPattern_product_mul_siteGauges
    (T : RGTorusShape) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) (P : RGPlanarPattern) :
    (∏ e ∈ rgPlanarPatternEdges P,
      (rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T e) *
        (torusFirstTreesBlackSiteGauge y e.1.1 *
          torusFirstTreesWhiteSiteGauge y e.2.1))) =
      ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e := by
  apply Finset.prod_congr rfl
  intro e he
  have ha := P.1.2.1 e (P.2.1.mem_toFinset.mp he)
  have hb := P.blackFirst e (P.2.1.mem_toFinset.mp he)
  rcases e with ⟨⟨x, b⟩, z⟩
  change b = true at hb
  subst b
  change honeycomb.Adj (blackVertex x) z at ha
  obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff x z).mp ha
  exact
    torusFirstTrees_movingEdgeCoefficient_mul_siteGauges T w y hy₀ hy₁ hy₂ x i

end TiltedIsing.Impl.RG

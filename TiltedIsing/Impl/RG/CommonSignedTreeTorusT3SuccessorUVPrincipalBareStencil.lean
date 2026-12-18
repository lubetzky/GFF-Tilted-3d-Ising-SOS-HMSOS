-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBareSymbol
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarMass
import TiltedIsing.Impl.RG.FirstStepFamilyMoving
import all TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import Mathlib.Tactic

/-! # Bare principal stencil on the lifted original patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open MeasureTheory Lozenge Transfer Weak51
open scoped InnerProductSpace ComplexConjugate

/-- In the original Berezin gauge the bare fast covariance gives a unit
delta on a complete lifted patch row. The remainder Gram factors cost the
square root of the area bound for the two moving cutoff charts. -/
theorem uvPrincipalBareStencil_gram_of_cutoffSupport
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (w : LiquidHoneycombWeights) (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (p : Fin 2 → ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R) (hinside : ∀ v, ‖p v‖ + R < Real.pi)
    (hsupp : ∀ k, (∀ v, R < momentumNorm (physicalTorusChartDifference k (p v))) →
      physicalDispersionCutoff (sourceFastSetup F z) k = 0) :
    let μ := fatPatternMomentumMeasure
    let M := torusFirstStepModeCoordinates
    let A (x b : HexCoord) := torusFirstTreesWhiteSiteGauge y x *
      dressedSourceFastSpatialMatrixElement F z (M x - M b) * torusFirstTreesBlackSiteGauge y b
    let B := 16 * R^2 / (2*Real.pi)^2
    ∃ U W : HexCoord → Lp ℂ 2 μ,
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ (∀ b, ‖W b‖ ≤ Real.sqrt B) ∧
      ∀ x b, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d * A (x + honeycombOffset d) b) =
        (if x = b then 1 else 0) + ⟪U x,W b⟫_ℂ := by
  classical
  intro μ M A B
  let m := movingFastCovarianceSymbol (sourceFastSetup F z)
  let r := fun k => kasteleynSymbol w k * m k - 1
  have hmcont : Continuous m := F.movingFastCovariance_jointContinuous.comp
    (continuous_const.prodMk continuous_id)
  have hrcont : Continuous r := (show Continuous (kasteleynSymbol w) by
    fun_prop [kasteleynSymbol]).mul hmcont |>.sub continuous_const
  obtain ⟨C, hC, hbound⟩ := F.movingFastCovariance_uniformBound
  have hm : Integrable m μ := Integrable.of_bound hmcont.aestronglyMeasurable C (by
    filter_upwards [firstStepFamily_ae_momentumSquare] with k hk
    exact hbound z k hk)
  have hr (k : ℝ × ℝ) : r k = -(physicalDispersionCutoff (sourceFastSetup F z) k : ℂ) := by
    dsimp [r, m]
    rw [← hμ]
    exact uvPrincipalBareStencilRemainder_eq_neg_cutoff F z k
  obtain ⟨hrint, hrmass⟩ := vacuumFirstChange_planarMass_le_of_chartSupport
    r hrcont p R hR hinside (fun k => by
      have H := firstStepFamilyMoving_interiorBound F z k
      rw [hr, norm_neg]
      calc
        ‖(physicalDispersionCutoff (sourceFastSetup F z) k : ℂ)‖ =
            ‖1 - (1 - (physicalDispersionCutoff (sourceFastSetup F z) k : ℂ))‖ := by
              rw [sub_sub_cancel]
        _ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith))
    (fun k hk => by rw [hr, hsupp k hk]; simp)
  obtain ⟨U,W,hU,hW,hUW⟩ :=
    vacuumFirstChange_planarStencil_gram_of_spectralMass w m hm B hrint hrmass
  let τ := torusFirstStepOrientationCharacter y
  let φ := torusFirstStepModeGauge y
  have hne (v : HexCoord) : τ v ≠ 0 := orientationCharacter_ne_zero y v
  have hnorm (v : HexCoord) : ‖τ v‖ = 1 := torusFirstStepOrientationCharacter_norm y v
  have hφ : φ ≠ 0 := Complex.exp_ne_zero _
  have hy (d : Fin 3) : y d ≠ 0 := by
    fin_cases d
    · exact hy₀ ▸ one_ne_zero
    · exact norm_ne_zero_iff.mp (hy₁ ▸ one_ne_zero)
    · exact norm_ne_zero_iff.mp (hy₂ ▸ one_ne_zero)
  refine ⟨fun x => conj ((τ (M x))⁻¹) • U (M x), fun b => τ (M b) • W (M b),
    fun x => ?_,fun b => ?_,fun x b => ?_⟩
  · simpa only [norm_smul, Complex.norm_conj, norm_inv, hnorm, inv_one, one_mul] using hU (M x)
  · simpa only [norm_smul, hnorm, one_mul] using hW (M b)
  have hshift (d : Fin 3) :
      M (x + honeycombOffset d) = fatPatternSymbolNeighbor (M x) d.rev := by
    rw [map_add]
    fin_cases d <;> simp [M,torusFirstStepModeCoordinates,honeycombOffset,
      fatPatternSymbolNeighbor,Fin.rev]
  have hcoeff (d : Fin 3) : rgBerezinLiquidEdgeWeight w d = fatPatternSymbolWeight w d.rev := by
    fin_cases d <;> simp [rgBerezinLiquidEdgeWeight,fatPatternSymbolWeight,Fin.rev]
  have hsite (d : Fin 3) :
      rgBerezinLiquidEdgeWeight w d * y d * A (x + honeycombOffset d) b =
      ((τ (M x))⁻¹ * τ (M b)) *
        ((fatPatternSymbolWeight w d.rev : ℂ) *
          normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d.rev - M b)) := by
    have hτ : τ (M (x + honeycombOffset d)) = τ (M x) * (φ * y d) := by
      rw [map_add, AddChar.map_add_eq_mul, orientationCharacter_edge y hy₀ hy₁ hy₂]
    change _ * y d * ((τ (M (x + honeycombOffset d)))⁻¹ *
      dressedSourceFastSpatialMatrixElement F z (M (x + honeycombOffset d) - M b) *
      (φ * τ (M b))) = _
    rw [hτ, hshift, hcoeff, uvPrincipalBareFast_eq_normalizedInverse]
    field_simp [hne (M x),hφ,hy d]
    ring
  simp_rw [hsite, ← Finset.mul_sum]
  rw [show (∑ d : Fin 3, (fatPatternSymbolWeight w d.rev : ℂ) *
      normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d.rev - M b)) =
      ∑ d : Fin 3, (fatPatternSymbolWeight w d : ℂ) *
        normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d - M b) from
      by simp [Fin.sum_univ_three,Fin.rev]; abel]
  rw [hUW, mul_add, inner_smul_left, inner_smul_right, starRingEnd_self_apply, mul_assoc]
  by_cases h : x = b
  · subst b
    simp [hne]
  · have hM : M x ≠ M b := fun he => h (M.injective he)
    simp [h,hM]
    ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePlanarStencil
import all TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import Mathlib.Tactic

/-! # Complete planar patch rows in the original Berezin gauge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Lozenge Transfer Weak51
open scoped InnerProductSpace ComplexConjugate

/-- On a complete lifted patch row, the three physical edge coefficients
act on the exact principal covariance. The delta has coefficient one,
in the same gauge as the quotient delta. The unit phases are retained
on the Gram remainder. -/
theorem physicalVacuumFirstChange_planarLeftStencil_gram_of_spectralMass
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart S.family S.member O) (j : Fin 2)
    (w : LiquidHoneycombWeights) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {R : ℝ} (hR : R < Real.pi)
    (hcont : ∀ v, Continuous (physicalTorusUVLocalCorrection
      (sourceFastSetup S.family S.member) O j v))
    (hzero : ∀ v k, R < momentumNorm k →
      physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j v k = 0)
    (hsum : ∀ v, Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation
      (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j v) (x.1,x.2)‖))
    (B : ℝ) :
    let μ := fatPatternMomentumMeasure
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let r k := kasteleynSymbol w k * m k - 1
    Integrable m μ → Integrable r μ → (∫ k, ‖r k‖ ∂μ) ≤ B →
    ∃ U W : HexCoord → Lp ℂ 2 μ,
      (∀ x, ‖U x‖ ≤ Real.sqrt B) ∧ (∀ z, ‖W z‖ ≤ Real.sqrt B) ∧
      ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight w d * y d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ := by
  classical
  intro μ m r hm hr hB
  let M := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let φ := torusFirstStepModeGauge y
  let f := physicalVacuumNativeLatticeRow S.family S.member O j
  have hne (v : HexCoord) : τ v ≠ 0 := orientationCharacter_ne_zero y v
  have hnorm (v : HexCoord) : ‖τ v‖ = 1 := torusFirstStepOrientationCharacter_norm y v
  have hφ : φ ≠ 0 := Complex.exp_ne_zero _
  have hy (d : Fin 3) : y d ≠ 0 := by
    fin_cases d
    · exact hy₀ ▸ one_ne_zero
    · exact norm_ne_zero_iff.mp (hy₁ ▸ one_ne_zero)
    · exact norm_ne_zero_iff.mp (hy₂ ▸ one_ne_zero)
  obtain ⟨U,W,hU,hW,hUW⟩ :=
    vacuumFirstChange_planarStencil_gram_of_spectralMass w m hm B hr hB
  refine ⟨fun x => conj ((τ (M x))⁻¹) • U (M x), fun z => τ (M z) • W (M z),
    fun x => ?_,fun z => ?_,fun x z => ?_⟩
  · simpa only [norm_smul, Complex.norm_conj, norm_inv, hnorm, inv_one, one_mul] using hU (M x)
  · simpa only [norm_smul, hnorm, one_mul] using hW (M z)
  have hshift (d : Fin 3) :
      M (x + honeycombOffset d) = fatPatternSymbolNeighbor (M x) d.rev := by
    rw [map_add]
    fin_cases d <;> simp [M,torusFirstStepModeCoordinates,honeycombOffset,
      fatPatternSymbolNeighbor,Fin.rev]
  have hcoeff (d : Fin 3) : rgBerezinLiquidEdgeWeight w d = fatPatternSymbolWeight w d.rev := by
    fin_cases d <;> simp [rgBerezinLiquidEdgeWeight,fatPatternSymbolWeight,Fin.rev]
  have hsite (d : Fin 3) :
      rgBerezinLiquidEdgeWeight w d * y d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0 =
      ((τ (M x))⁻¹ * τ (M z)) *
        ((fatPatternSymbolWeight w d.rev : ℂ) *
          normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d.rev - M z)) := by
    have hτ : τ (M (x + honeycombOffset d)) = τ (M x) * (φ * y d) := by
      rw [map_add, AddChar.map_add_eq_mul, orientationCharacter_edge y hy₀ hy₁ hy₂]
    simp only [physicalVacuumNativeSiteImage, AddSubgroup.coe_zero, AddChar.map_zero_eq_one,
      add_zero, one_mul, torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge]
    change _ * y d * ((τ (M (x + honeycombOffset d)))⁻¹ * (φ * τ (M z)) *
      f (M (x + honeycombOffset d) - M z)) = _
    dsimp only [f]
    rw [hτ, hshift, hcoeff, physicalVacuumFirstChange_nativeLatticeRow_eq_inverse_of_localDecay
      S.family S.member O hO j hR hcont hzero hsum]
    field_simp [hne (M x),hφ,hy d]
    ring
  simp_rw [hsite, ← Finset.mul_sum]
  rw [show (∑ d : Fin 3, (fatPatternSymbolWeight w d.rev : ℂ) *
      normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d.rev - M z)) =
      ∑ d : Fin 3, (fatPatternSymbolWeight w d : ℂ) *
        normalizedFourierInverse m (fatPatternSymbolNeighbor (M x) d - M z) from
      by simp [Fin.sum_univ_three,Fin.rev]; abel]
  rw [hUW, mul_add, inner_smul_left, inner_smul_right, starRingEnd_self_apply, mul_assoc]
  by_cases h : x = z
  · subst z
    simp [hne]
  · have hM : M x ≠ M z := fun he => h (M.injective he)
    simp [h,hM]
    ring

end TiltedIsing.Impl.RG.Packet3


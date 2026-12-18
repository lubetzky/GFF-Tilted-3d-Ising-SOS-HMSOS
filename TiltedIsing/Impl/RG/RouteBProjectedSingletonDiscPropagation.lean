-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import TiltedIsing.Impl.RG.DensityInitialContractions
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact

/-! # A common singleton disc for the physical and locally projected prefixes -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The absolute singleton disc propagates for any prescribed local table
on the physical chart. Both the actual and the projected table use
the same ordinary action, inverse divisor, and shell bounds. -/
theorem physicalPrefix_singletonDiscMass_of_seed_and_ordinary :
    ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData),
      ∀ (X : Item5PrimitivePrefix (physicalKernelChart A false)) {κ ρ c₁ cΓ : ℝ},
    let D := physicalKernelChart A false
    let s := infraredScale D.shell
    0 < κ → κ ≤ cap → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
    ∀ (J : ℕ → JetKernel D.p),
    (∀ j, Nonempty (JetKernelTreeShellControl (X.paired j) κ (s j) c₁ cΓ) ∧
      X.sourcePrepared j [] = (J j).value ∧
      ‖(1 + KernelChart.z (X.state (j+1)).1)⁻¹‖ ≤ 17/16 ∧
      (J j).FiniteAt κ ρ (s j) ∧ (c₁ / cΓ) * ((J j).normAt κ ρ (s j)).toReal ≤ 1/2) →
    ∀ e : Fin 3,
    SourceRGRawExteriorField (X.sourcePrepared 0 [(0,e)]) →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s 0) 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
    ∀ j, SourceRGRawExteriorField (X.sourcePrepared j [(0,e)]) ∧
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s j) 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖ := by
  obtain ⟨cap, hcap, hTrim⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  refine ⟨cap, hcap, ?_⟩
  intro A X κ ρ c₁ cΓ D s hκ hκcap hρ hDegree J hBounds t hSeedExt hSeed j
  have hGram : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  induction j with
  | zero => exact ⟨hSeedExt,hSeed⟩
  | succ j ih =>
    obtain ⟨⟨G⟩, hOrd, hInv, hFinite, hSmall⟩ := hBounds j
    let e : CoefficientRgEdge := (0,t)
    let ζ := 1 + KernelChart.z (X.state (j+1)).1
    let U := X.sourcePrepared j [e]
    let Z := sourceRGRawAdd (sourceRGRawNormalize ζ U)
      (sourceRGRawNormalize ζ (sourceRGRawMarkedContraction (X.paired j) (J j).value U))
    have he : anchor e = 0 := rfl
    have hInv' : ‖ζ⁻¹‖ ≤ 2 := hInv.trans (by norm_num)
    have hRoot : Real.sqrt (‖ζ⁻¹‖ / 2) ≤ 3/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hInv]⟩
    have hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4/5 := by linarith only [hRoot, hGram]
    have hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith only [hRoot, hGram]
    have hField : sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [e]) = Z := by
      rw [orderedField_singleton_eq_carry_add_marked, hOrd]
      funext n a x
      exact mul_add _ _ _
    have hZ : Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s j / 2) 0 z * ‖Z z.1 z.2.1 z.2.2‖) := by
      rw [← hField]
      exact X.orderedField_singleton_halfDiscMass_of_discMass j t G hκ hρ ζ hInv'
        hSelf hBranch (J j) hOrd hFinite hSmall ih.2
    have hZext : SourceRGRawExteriorField Z :=
      sourceRGRawExteriorField.normalize_add ih.1
        (normalizedMarkedContraction_exterior (X.paired j) ζ (J j) ih.1) ζ
    have hBil : sourceBilinearMass κ (s j) (bilinear e Z) < ⊤ := by
      simpa only [ite_false] using sourceBilinearMass_of_incomingContraction G hρ ζ hSelf hBranch
        (J j) hFinite hSmall U ih.2 e he False
    have hScale : s (j+1) = s j / 2 := infraredScale_succ D.shell j
    let R := D.sourceR (j+1) e Z
    let L := sourceLocal e (X.source (j+1) e)
    have hRmass : Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (s (j+1)) 0 z * ‖R z.1 z.2.1 z.2.2‖) := by
      have hZ' : Summable (fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight κ ρ (s (j+1)) 0 z * ‖Z z.1 z.2.1 z.2.2‖) := by
        rw [hScale]
        exact hZ
      simpa only [he, add_zero] using hTrim A hκ hκcap hρ j e Z hZext hBil
        (by simpa only [he, add_zero] using hZ')
    have hLmass := sourceLocal_discMass_summable e (X.source (j+1) e) κ ρ (s (j+1))
    have hNext : X.sourcePrepared (j+1) [e] = sourceRGRawAdd R L := by
      change sourceRGRawAdd (sourceRGRawNormalize ζ (D.sourceR (j+1) e
        (orderedField (X.paired j) (X.sourcePrepared j) [e]))) L = _
      rw [← KernelChart.sourceR_normalize, hField]
    rw [show X.sourcePrepared (j+1) [(0,t)] = _ from hNext]
    have hRext : SourceRGRawExteriorField R := D.sourceR_exteriorField (j+1) e Z hZext
    have hLext : SourceRGRawExteriorField L := sourceLocal_exteriorField e (X.source (j+1) e)
    have hWeight (z : HmsosSampledSourceCoefficient) :
        0 ≤ hmsosSampledSourceDiscWeight κ ρ (s (j+1)) 0 z := by
      have ht : 0 < s (j+1) := hScale.trans_gt (half_pos G.scale_pos)
      unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity
    refine ⟨⟨?_, ?_⟩, (hRmass.add hLmass).of_nonneg_of_le
      (fun z => mul_nonneg (hWeight z) (norm_nonneg _)) ?_⟩
    · intro n a x π
      simp only [sourceRGRawAdd, hRext.1 n a x π, hLext.1 n a x π, mul_add]
    · intro n a x h
      simp only [sourceRGRawAdd, hRext.2 n a x h, hLext.2 n a x h, add_zero]
    · intro z
      simp only [sourceRGRawAdd, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hWeight z)

end TiltedIsing.Impl.RG.Packet3

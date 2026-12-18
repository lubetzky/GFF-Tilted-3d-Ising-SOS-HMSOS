-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed
import TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
import TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.DensityPositiveLagRemainder
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCarrySymmetry

/-! # Disc mass of the restored singleton through the prepared prefix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The normalized untrimmed singleton has disc mass at half the
incoming scale. The carry and signed marked contraction share the same
incoming marked row and outgoing field divisor. -/
theorem Item5PrimitivePrefix.orderedField_singleton_halfDiscMass_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ σ c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (B : JetKernel D.p) (hOrd : X.sourcePrepared j [] = B.value)
    (hB : B.FiniteAt κ ρ σ) (hSmall : c₁ / cΓ * (B.normAt κ ρ σ).toReal ≤ 1 / 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) :
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (σ / 2) 0 z *
        ‖sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])
          z.1 z.2.1 z.2.2‖ := by
  let U := X.sourcePrepared j [(0,e)]
  have hContract := sourceRGRawNormalizedMarkedContraction_halfDiscMass_of_discMass
    G hκ hρ ζ hSelf hBranch B hB hSmall U hDisc
  have hWeight (z : HmsosSampledSourceCoefficient) :
      0 ≤ hmsosSampledSourceDiscWeight κ ρ (σ / 2) 0 z := by
    have ht := half_pos G.scale_pos
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hCarry : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (σ / 2) 0 z *
        ‖sourceRGRawNormalize ζ U z.1 z.2.1 z.2.2‖ := by
    refine (hDisc.mul_left 4).of_nonneg_of_le (fun z => mul_nonneg (hWeight z) (norm_nonneg _)) ?_
    intro z
    simp only [sourceRGRawNormalize, norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hmsosSampledSourceDiscWeight_normalized_half_le hκ.le hρ.le G.scale_pos 0 ζ hζ z)
      (norm_nonneg _)
  rw [orderedField_singleton_eq_carry_add_marked, hOrd]
  refine (hCarry.add hContract).of_nonneg_of_le (fun z => mul_nonneg (hWeight z) (norm_nonneg _)) ?_
  intro z
  simp only [sourceRGRawNormalize, sourceRGRawAdd, mul_add]
  let carry := ζ⁻¹^(z.1/2) * U z.1 z.2.1 z.2.2
  let contraction := ζ⁻¹^(z.1/2) * sourceRGRawMarkedContraction (X.paired j) B.value U z.1 z.2.1 z.2.2
  exact (mul_le_mul_of_nonneg_left (norm_add_le carry contraction) (hWeight z)).trans_eq
    (mul_add _ _ _)

/-- A disc mass for the compact seed propagates on the same restored
singleton. The outgoing normalized carry and contraction enter the
physical Taylor trim together, followed by the prescribed local term. -/
theorem routeBRestoredInitialOrdinaryQuartic_singletonDiscMass_of_seed_and_bulkBounds :
    ∃ cap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (b g : ℝ)
      (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin),
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    ∀ {κ ρ c₁ cΓ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
    (∀ j, 1 + routeBReferenceIncoming D g j ≠ 0) →
    ∀ (J : ℕ → JetKernel D.shell.p),
    (∀ j,
      let s := infraredScale D.shell j
      SourceRGShellBounds D j κ c₁ cΓ (criticalComplexShells D (nativeStepRatio D g) true j) ∧
        X.sourcePrepared j [] = (J j).value ∧
        ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 ∧
        (J j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((J j).normAt κ ρ s).toReal ≤ 1/2) →
    ∀ e : Fin 3,
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell 0) 0 z *
        ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) →
    ∀ j,
      Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 z *
          ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖ := by
  classical
  obtain ⟨cap, hcap, hTrim⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  refine ⟨cap, hcap, ?_⟩
  intro A b g c V hfin D X κ ρ c₁ cΓ hκ hκCap hρ hGram hRatio J hBounds e hSeed j
  let e₀ : CoefficientRgEdge := (0,e)
  have hGram' : Real.sqrt cΓ / ρ ≤ 1/50 := (div_le_iff₀ hρ).mpr (by linarith)
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    obtain ⟨hShell, hOrd, hInv, hFinite, hSmall⟩ := hBounds j
    let s := infraredScale D.shell j
    let t := s / 2
    let ζ := nativeDivisor D g (j+1)
    let U := X.sourcePrepared j [e₀]
    let cov := X.paired j
    let carry := sourceRGRawNormalize ζ U
    let contracted := sourceRGRawNormalize ζ (sourceRGRawMarkedContraction cov (J j).value U)
    let Z := sourceRGRawAdd carry contracted
    have he : anchor e₀ = 0 := rfl
    have hPair : cov = sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) :=
      (routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin j (hRatio j)).1
    obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl cov κ s c₁ cΓ) := hPair ▸ hShell.1.2
    change ‖ζ⁻¹‖ ≤ 17/16 at hInv
    have hBound : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hInv]⟩
    have hSelf : Real.sqrt (‖ζ⁻¹‖/2) + Real.sqrt cΓ / ρ ≤ 4/5 := by linarith only [hBound, hGram']
    have hBranch : Real.sqrt (‖ζ⁻¹‖/2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by linarith only [hBound, hGram']
    have hUext : SourceRGRawExteriorField U := by
      have hLaw := routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A b g c V hfin j
      refine ⟨fun n α x => (hLaw (e₀,[]) n α x).1, fun n α x hn => ?_⟩
      exact (hLaw (e₀,[]) n α x).2 (fun h => hn ((jetKernelOneStep_balanced_iff_charge α).mp h.2.2))
    have hWeight (z : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ t 0 z := by
      have ht : 0 < t := half_pos G.scale_pos
      unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity
    have hField : sourceRGRawNormalize ζ (orderedField cov (X.sourcePrepared j) [e₀]) = Z := by
      rw [orderedField_singleton_eq_carry_add_marked, hOrd]
      funext n a x
      exact mul_add _ _ _
    have hZ : Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖Z z.1 z.2.1 z.2.2‖ := by
      rw [← hField]
      exact X.orderedField_singleton_halfDiscMass_of_discMass j e G hκ hρ ζ (hInv.trans (by norm_num))
        hSelf hBranch (J j) hOrd hFinite hSmall ih
    have hZext : SourceRGRawExteriorField Z :=
      sourceRGRawExteriorField.normalize_add hUext (normalizedMarkedContraction_exterior cov ζ (J j) hUext) ζ
    have hBil : sourceBilinearMass κ s (bilinear e₀ Z) < ⊤ := by
      simpa only [ite_false] using sourceBilinearMass_of_incomingContraction
        G hρ ζ hSelf hBranch (J j) hFinite hSmall U ih e₀ he False
    have hTrimmed := hTrim A hκ hκCap hρ j e₀ Z hZext hBil
      (by simpa only [he, add_zero, infraredScale_succ, t, s] using hZ)
    have hLocal := sourceLocal_discMass_summable e₀ (X.source (j+1) e₀) κ ρ
      (infraredScale D.shell (j+1))
    have hNext : X.sourcePrepared (j+1) [e₀] = sourceRGRawAdd
        ((physicalKernelChart A false).sourceR (j+1) e₀ Z)
        (sourceLocal e₀ (X.source (j+1) e₀)) := by
      change sourceRGRawAdd (sourceRGRawNormalize ζ ((physicalKernelChart A false).sourceR
        (j+1) e₀ (orderedField cov (X.sourcePrepared j) [e₀]))) _ = _
      rw [← KernelChart.sourceR_normalize, hField]
      simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_self, ite_true]
    rw [hNext]
    have hTrimmed' : Summable fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell (j+1)) 0 z *
          ‖(physicalKernelChart A false).sourceR (j+1) e₀ Z z.1 z.2.1 z.2.2‖ := by
      simpa only [he, add_zero] using hTrimmed
    refine (hTrimmed'.add hLocal).of_nonneg_of_le
      (fun z => ?_) (fun z => ?_)
    · exact mul_nonneg (by simpa only [infraredScale_succ, t, s] using hWeight z) (norm_nonneg _)
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
        (by simpa only [infraredScale_succ, t, s] using hWeight z)

end TiltedIsing.Impl.RG.Packet3

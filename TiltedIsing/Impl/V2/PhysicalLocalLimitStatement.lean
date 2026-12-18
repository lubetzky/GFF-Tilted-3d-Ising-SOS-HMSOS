-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Frozen.V2.Defs.LocalGffLimit
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import Mathlib.MeasureTheory.Measure.Tight
import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem

/-! # Physical height transfer in the local Sobolev carrier -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.V2
open TiltedIsing.Impl.RG
open scoped ContDiff

/-- The reference and reconstructed physical fields have the transferred local GFF limit
from Proposition 6.6 [`prop:physical-height-transfer`], with the law and slope premises of the finite-test transfer. -/
def HmsosPhysicalHeightTransferLocalStatement : Prop :=
  ∀ L : StationaryErgodicLozengeLaw,
    HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
    ∀ μd μφ : ProbabilityMeasure (ℤ × ℤ → ℤ),
      (μd : Measure (ℤ × ℤ → ℤ)) = L.measure.map matchingHeight →
      (μφ : Measure (ℤ × ℤ → ℤ)) =
        (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
      (∀ i : Fin 2,
        Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
          (μφ : Measure (ℤ × ℤ → ℤ)) ∧
        (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
          ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
          -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
      ∀ (σd : ℝ)
        (Ld A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
        HmsosPhysicalCoordinateMap L A →
        TiltedIsing.HasGFFScalingLimit μd σd Ld →
        LocalGffLimit μd σd Ld →
        CoefficientRgLogHeightVariance μd (σd ^ 2)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) Ld →
          LocalGffLimit μφ
            (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) ∧
          ∀ Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)),
            (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
              (μφ : Measure (ℤ × ℤ → ℤ)) →
            HmsosStationaryErgodicDisplacement
              ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement) →
            Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
              (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))) →
            LocalGffLimit (Q.map Prod.snd)
              (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld)

local notation "Height" => (ℤ × ℤ → ℤ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Mode" => ((ℤ × ℤ) × Bool)

/-- Each pinned window of the centered rescaled height realizations has tight laws. -/
def PinnedLocalFieldWindowsAreTight (μ : ProbabilityMeasure Height) : Prop :=
  ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ u, ψ u = 1) → (∀ u, 0 ≤ ψ u) →
  ∀ χ, IsWindowCutoff χ → ∀ s : ℝ, 0 < s →
    ∃ X : ℕ+ → Height → LocalField s χ,
      (∀ k h j i, (X k h).coord j i =
        testPairing (μ : Measure Height) k (pinnedMode s ψ χ j i) h) ∧
      (∀ k, Measurable (X k)) ∧
      (letI : MeasurableSpace (lp (fun _ : Mode => ℝ) 2) := borel _
       ∀ j : ℕ, IsTightMeasureSet
         (Set.range fun k => (μ : Measure Height).map (fun h => (X k h).val j)))

/-- Proposed H5.1. Transfer window tightness to the Palm reference law using the fixed
chart, Palm domination and the pinned error vanishing in each window. -/
def HmsosPhysicalReferenceWindowTightnessStatement : Prop :=
  ∀ (L : StationaryErgodicLozengeLaw) (μd μφ : ProbabilityMeasure Height)
    (σd : ℝ) (Ld A : Plane ≃ₗ[ℝ] Plane),
    HmsosDiagonalHeightSecondMoment L →
    (μd : Measure Height) = L.measure.map matchingHeight →
    (μφ : Measure Height) = (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
    HmsosPhysicalCoordinateMap L A → LocalGffLimit μd σd Ld →
    CoefficientRgLogHeightVariance μd (σd ^ 2) (LinearEquiv.refl ℝ Plane) Ld →
    PinnedLocalFieldWindowsAreTight μφ

/-- Proposed H5.2. Assemble window tightness in the closed product carrier and identify
its limit by the joint pinned-mode marginals furnished by the finite-test theorem. -/
def LocalGffLimitOfWindowTightnessStatement : Prop :=
  ∀ (μ : ProbabilityMeasure Height) (σ : ℝ) (B : Plane ≃ₗ[ℝ] Plane),
    PinnedLocalFieldWindowsAreTight μ →
    TiltedIsing.HasGFFScalingLimit μ σ B → LocalGffLimit μ σ B

/-- Proposed H5.3 window estimates. Bessel bounds the unweighted pinned displacement energy
uniformly in scale and the ergodic correction theorem gives its coordinate limits. -/
def HmsosDisplacementWindowEstimateStatement : Prop :=
  ∀ (ν : ProbabilityMeasure Height),
    HmsosStationaryErgodicDisplacement (ν : Measure Height) →
    Integrable (fun R : Height => (R 0 : ℝ) ^ 2) (ν : Measure Height) →
    ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ u, ψ u = 1) → (∀ u, 0 ≤ ψ u) →
    ∀ χ, IsWindowCutoff χ → ∀ j : ℕ,
      let a (k : ℕ+) (i : Mode) (R : Height) :=
        testPairing (ν : Measure Height) k (pinnedMode 0 ψ χ j i) R
      (∀ k i, Measurable (a k i)) ∧
      (∃ C : ℝ, ∀ k, (∫⁻ R, ∑' i, ENNReal.ofReal ((a k i R) ^ 2) ∂(ν : Measure Height))
        ≤ ENNReal.ofReal C) ∧
      ∀ i, TendstoInMeasure (ν : Measure Height) (fun k R => a k i R) atTop (fun _ => 0)

/-- Proposed H5.3 reconstruction under the actual joint law. The finite-test input for
the second marginal comes from the common-lift clause of the v1 transfer theorem. -/
def HmsosCommonLiftLocalLimitOfFidiStatement : Prop :=
  ∀ (μφ : ProbabilityMeasure Height) (σ : ℝ) (B : Plane ≃ₗ[ℝ] Plane),
    (∀ z, Integrable (fun φ : Height => (φ z : ℝ)) (μφ : Measure Height)) →
    LocalGffLimit μφ σ B →
    ∀ Q : ProbabilityMeasure (Height × Height),
      (Q : Measure (Height × Height)).map Prod.fst = (μφ : Measure Height) →
      HmsosStationaryErgodicDisplacement
        ((Q : Measure (Height × Height)).map hmsosTransferDisplacement) →
      Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
        (Q : Measure (Height × Height)) →
      TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd) σ B →
      LocalGffLimit (Q.map Prod.snd) σ B

example (hlocal : HmsosPhysicalHeightTransferLocalStatement) :
    ∀ L : StationaryErgodicLozengeLaw,
      HmsosMixingLozengeLaw L → HmsosDiagonalHeightSecondMoment L →
      ∀ μd μφ : ProbabilityMeasure Height,
        (μd : Measure Height) = L.measure.map matchingHeight →
        (μφ : Measure Height) = (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight →
        (∀ i : Fin 2,
          Integrable (fun φ => ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ))
            (μφ : Measure Height) ∧
          (∫ φ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ) ∂(μφ : Measure Height)) =
            -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2) →
        ∀ (σd : ℝ) (Ld A : Plane ≃ₗ[ℝ] Plane),
          HmsosPhysicalCoordinateMap L A →
          TiltedIsing.HasGFFScalingLimit μd σd Ld → LocalGffLimit μd σd Ld →
          CoefficientRgLogHeightVariance μd (σd ^ 2) (LinearEquiv.refl ℝ Plane) Ld →
          TiltedIsing.HasGFFScalingLimit μφ
              (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) ∧
            LocalGffLimit μφ (σd / lozengeOrientationDensity L 2) (A.symm.trans Ld) := by
  intro L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi hdiag hvar
  exact ⟨(hmsosPhysicalHeightTransferFidi L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA
    hfidi).1, (hlocal L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi hdiag hvar).1⟩

example (htight : HmsosPhysicalReferenceWindowTightnessStatement)
    (hidentify : LocalGffLimitOfWindowTightnessStatement)
    (hreconstruct : HmsosCommonLiftLocalLimitOfFidiStatement) :
    HmsosPhysicalHeightTransferLocalStatement := by
  intro L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi hdiag hvar
  obtain ⟨hrefFidi, hphysicalFidi⟩ :=
    hmsosPhysicalHeightTransferFidi L hmix hmoment μd μφ hμd hμφ hslopes σd Ld A hA hfidi
  have hrefLocal := hidentify μφ _ _
    (htight L μd μφ σd Ld A hmoment hμd hμφ hA hdiag hvar) hrefFidi
  refine ⟨hrefLocal, fun Q hfst hstat hsq => ?_⟩
  have hφInt (z : ℤ × ℤ) : Integrable (fun φ : Height => (φ z : ℝ)) (μφ : Measure Height) := by
    rw [hμφ]
    exact hmsosPalmReferenceHeight_integrable L z
  exact hreconstruct μφ _ _ hφInt hrefLocal Q hfst hstat hsq (hphysicalFidi Q hfst hstat hsq)

end TiltedIsing.Impl.Transfer

end

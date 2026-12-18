-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagUVScalar
public import TiltedIsing.Impl.RG.WitnessMovingProducerSeedDiag
import Mathlib.Tactic

/-! # The diagonal ultraviolet scalar leaf, with the marked family

`Packet6SampledUVScalarOnM` is `Packet6SampledUVScalarOn` (`WitnessMovingProducerSeedDiag.lean`)
with the marked family `m` of the bundle as an additional parameter: the single-slice theorem takes
`marked : RGMarkedEnvelopeBounds A` and its summability clause is proved from the marked envelope
bound (`witnessMovingUnitSpatialKernel_norm_le_of_rates`). The theorem
`packet6SampledUVScalarOnM` proves it from `lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff_diag`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

/-- The statement of `lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff`
on the diagonal slices `F.slice beta` (marked family `m.slice beta`). -/
def Packet6SampledUVScalarOnM
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (c : {x : ℝ // 0 < x}) : Prop :=
    ∃ dFirst > 0, ∀ (E : W → DressedDispersionSourceExactZeroFamily) (s : ℝ),
      0 < s → (∀ w, s ≤ (E w).s₀.val) →
      (∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      ∀ (C₁ : FirstStepFamilyConstants), C₁.scale ≤ dFirst →
      (∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale) →
      ∀ (cut : W → TorusFirstStepCutoff),
      (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
        (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = C₁.scale) →
      (∀ (w : W) (z : DressedSourceParameter (E w).s₀.val (E w).bStar) k,
        physicalDispersionCutoff ((E w).physicalSetup z) k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) ∧
      ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ Cd cd : ℝ, 0 < Cd →
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange) (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (w : W) (z : DressedSourceParameter (E w).s₀.val (E w).bStar)
          {ι : Type*} (K : FirstStepFamilyData ι C₁) (member : ι)
          (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
        K.weights = w.val.toLiquidHoneycombWeights →
        (∀ x, K.covariance.kernel member x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
        let Δuv := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K member 0 i
        let δ := Real.exp (-b * Real.rpow β (2 / 5))
        ‖Δuv‖ ≤ B * δ ∧
        ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
          ∀ y (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y),
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(E w).toFast, z⟩ →
          let out := torusFirstStepImageSiteEquiv T
          let log := S.ultravioletSiteLog β ξ hT (cut w) c.val out
          (∀ U, Summable (fun j => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member (cut w) y c.val out ∧
          ‖grassmannScalarPart (torusFirstStepSiteCount T) (∑' j, log j) -
            (rgTorusVolume T : ℂ) * Δuv‖ ≤ coefficientRgMovingScale Cd cd β

theorem packet6SampledUVScalarOnM
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant)
    (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W) (c : {x : ℝ // 0 < x}) :
    Packet6SampledUVScalarOnM F m hexistence hparity W hW c :=
  lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff_diag F hHpos m
    hexistence hparity W hW c

end

end TiltedIsing.Impl.RG.Weak51


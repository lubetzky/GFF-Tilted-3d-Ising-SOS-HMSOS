-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeFiniteVacuum
public import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
public import TiltedIsing.Impl.Transfer.WitnessMovingMatchedChart
public import TiltedIsing.Impl.RG.WitnessMovingDiagQuantitative
import Mathlib.Tactic

/-! # The finite ultraviolet scalar at the native rate on the diagonal slices (port of `lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Grassmann Dimers Lozenge Filter
open scoped FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The finite ultraviolet scalar remainder pays the native temperature
rate using a torus-size threshold chosen at fixed temperature and before
the member or boundary lift. The bulk ultraviolet density has its own
temperature estimate, with the same scalar in the finite comparison
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff_diag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (c : {x : ℝ // 0 < x}) :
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
            (rgTorusVolume T : ℂ) * Δuv‖ ≤ coefficientRgMovingScale Cd cd β := by
  obtain ⟨dFirst, hdFirst, hFirst⟩ :=
    lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff_diag F hHpos m hexistence hparity
      W hW c.val c.property
  refine ⟨dFirst, hdFirst, ?_⟩
  intro E s hs hfloor hchart C₁ hFirst' hSupport cut hcut
  obtain ⟨cut', _, hCut', _, _, D, _, hD, _, _, B, b, hB, hb, hScalar⟩ :=
    hFirst (fun w => (E w).toFast) s C₁.scale hs C₁.scale_pos hFirst' hchart hfloor hSupport
  have hEq : cut' = cut := by
    funext w
    exact witnessMoving_torusFirstStepCutoff_eq_of_profile (cut' w) (cut w)
      ((hCut' w).1.trans (hcut w).1.symm)
      ((hCut' w).2.2.1.trans (hcut w).2.2.symm)
      ((hCut' w).2.1.trans (hcut w).2.1.symm)
  subst cut'
  refine ⟨fun w z k hk => (hCut' w).2.2.2 z k hk, B, b, hB, hb, ?_⟩
  intro Cd cd hCd
  filter_upwards [hScalar] with β hScalar
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨N, hScalar⟩ := hScalar hβ
  let native := coefficientRgMovingScale Cd cd β
  have hNative : 0 < native := mul_pos hCd (Real.exp_pos _)
  let q := B * Real.exp (-b * Real.rpow β (2 / 5)) / native
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hB.le (Real.exp_pos _).le) hNative.le
  obtain ⟨Nnative, hNnative⟩ := exists_nat_ge (q ^ 2)
  refine ⟨max N Nnative, ?_⟩
  intro ξ hξ Q w z ι K member L packing hW hCov Δuv δ
  have hKer (x : HexCoord) : K.covariance.kernel member x = (D w).covariance.kernel z x :=
    (hCov x).trans ((hD w).2.1 z x).symm
  obtain ⟨hBulk, hFinite⟩ :=
    hScalar ξ hξ Q w z K member L packing (hW.trans (hD w).1.symm) hKer
  refine ⟨hBulk, ?_⟩
  intro T hT hN y hy S hSame out
  have hfamily : S.family = (E w).toFast := congrArg Sigma.fst hSame
  have hCov' (x : HexCoord) :
      (D w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement S.family S.member x :=
    ((hD w).2.1 z x).trans ((congrArg (fun p : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar =>
      dressedSourceFastSpatialMatrixElement p.1 p.2 x) hSame).symm)
  obtain ⟨hLog, hTuple, hError⟩ :=
    hFinite T hT ((le_max_left _ _).trans hN) y hy S hfamily hCov' out c.val
  have hsize : q ^ 2 ≤ (T.scale : ℝ) :=
    hNnative.trans (by exact_mod_cast (le_max_right N Nnative).trans hN)
  have hroot : q ≤ Real.sqrt (T.scale : ℝ) :=
    (Real.le_sqrt hq (by positivity)).2 hsize
  refine ⟨hLog, hTuple, hError.trans ?_⟩
  change B * Real.exp (-b * Real.rpow β (2 / 5)) / (1 + Real.sqrt (T.scale : ℝ)) ≤ native
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_comm native]
  exact (div_le_iff₀ hNative).1 (hroot.trans (le_add_of_nonneg_left zero_le_one))

end

end TiltedIsing.Impl.RG.Weak51


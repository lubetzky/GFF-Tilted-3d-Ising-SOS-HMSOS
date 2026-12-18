-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointSeries
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPairedJets
public import TiltedIsing.Impl.RG.MovingFirstIntegrationQuartic
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointExteriorProfile
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointExteriorColumns
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import Mathlib.Tactic

/-! # The full signed first integration on the prescribed-zero chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge Set TiltedIsing.Impl.Transfer
open scoped BigOperators ComplexConjugate ENNReal Topology

private theorem restrictedExterior_continuous
    {X : Type*} [TopologicalSpace X] (w : X → LiquidHoneycombWeights)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t))
    (f : X → (ℤ × ℤ) → ℂ) (hf : ∀ x, Continuous fun t => f t x)
    (j : FirstTreeExternalKernelType) (x : ℤ × ℤ) :
    Continuous fun t => firstStepFamilyExternalKernelFamily (w t) (f t) j x := by
  cases j with
  | none => exact hf x
  | some R =>
    unfold firstStepFamilyExternalKernelFamily
    apply continuous_finsetSum
    intro r _
    split_ifs
    · have h (j : Fin 3) : Continuous fun t =>
          (coefficientRgLiquidWeightCoordinates (w t) j : ℂ) :=
        Complex.continuous_ofReal.comp ((continuous_apply j).comp hw)
      apply Continuous.mul _ (hf _)
      fin_cases r
      · simpa [coefficientRgLiquidWeightCoordinates] using h 2
      · simpa [coefficientRgLiquidWeightCoordinates] using h 1
      · simpa [coefficientRgLiquidWeightCoordinates] using h 0
    · exact continuous_const

set_option backward.isDefEq.respectTransparency false in
/-- The actual full zero-source signed first-integration coefficients
are continuous on the prescribed-zero density chart. The threshold is
uniform across all coefficients and the slice parameter. The cutoff class
and the exact zeros refer to the same witnesses used for the signed kernel.
See the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFixedZeroJointSignedKernel_uniform_of_externalInputs
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : TemperatureIndexedFamily Ξ) (B : Set OpenDensitySimplex) (hB : IsCompact B)
    (hBne : B.Nonempty) {c : ℝ} (hc : 1 ≤ c) :
    ∃ (r : ℝ) (W : B × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights),
      Continuous (fun t => coefficientRgLiquidWeightCoordinates (W t)) ∧
      ∃ a > 0, ∀ (s : {u : ℝ // 0 < u}) (b : ℝ), s.val ≤ a → 0 < b → b ≤ a →
        ∃ (C : FirstStepFamilyConstants)
          (K : ∀ _ : range W, FirstStepFamilyData (DressedSourceParameter s.val b) C)
          (Z : B × DressedSourceParameter s.val b → Metric.closedBall (0 : ℂ) r)
          (P : B × DressedSourceParameter s.val b → PhysicalDispersionSetup)
          (D : B × DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
          (Cgeo : ℝ), 0 < Cgeo ∧
          (∀ t, (Z t : ℂ) = (s.val : ℂ) * t.2.val.1) ∧
          (∀ t, let G := kasteleynDressedDispersionSourceData (W (t.1, Z t))
            ∃ h : t.2.val ∈ physicalParameterChartDomain G.chart.D (G.chart.p 0)
              (G.chart.simpleZero 0) s, P t = dressedSourceSetupAt G s t.2.val h) ∧
          (∀ t k, k ∈ momentumSquare →
            (physicalDressedDispersion (P t) k = 0 ↔
              k = coefficientRgOrientedFermiMomentum t.1 ∨
              k = -coefficientRgOrientedFermiMomentum t.1)) ∧
          (∀ t, (D t).shell.dStar = s ∧
            (D t).shell.p 0 = coefficientRgOrientedFermiMomentum t.1 ∧
            (∀ k, (D t).shell.D k = physicalDressedDispersion (P t) k) ∧
            (∀ q, linearDispersion (D t).shell 0 q = physicalDispersionLinearPlus (P t) q) ∧
            (∀ q, (D t).A q = physicalDispersionCoordinateMap (P t) q) ∧
            (∀ q, (D t).shell.chi q = (P t).chi q)) ∧
          (∀ t j, j ≤ 3 → ∀ k ∈ momentumSquare,
            coefficientRgLiquidWeightRatioDistance (W (t.1, Z t)) t.1 +
              CoefficientRgDressedDispersionC3Deviation (P t) t.1 j k ≤
                Cgeo * physicalChartParameterNorm t.2.val) ∧
          (∀ t, let i : range W := ⟨W (t.1, Z t), mem_range_self (t.1, Z t)⟩
            (K i).weights = i.val ∧
            (∀ x, (K i).covariance.kernel t.2 x =
              normalizedFourierInverse (movingFastCovarianceSymbol (P t)) x) ∧
            ∀ k, (K i).externalMultiplier t.2 k =
              firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
          ∃ (A : {v : ℝ // 0 < v}) (Cd cd J : ℝ), 0 < Cd ∧ 0 < cd ∧ 0 < J ∧
          ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
            ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
            ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) (L : ℕ+)
              (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
              let V (t : B × DressedSourceParameter s.val b) :=
                let i : range W := ⟨W (t.1, Z t), mem_range_self (t.1, Z t)⟩
                movingFirstStepSignedKernel Q (K i) L T 1 sites t.2
              let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5))
              let p (t : B × DressedSourceParameter s.val b) := coefficientRgOrientedFermiMomentum t.1
              let σ := fun t => movingFirstStepPhysicalPairSymbol (V t) (p t)
              let v := fun t => movingFirstStepPhysicalPairSlope (V t) (p t)
              let quartic := fun t => ∑' x : RGAnchoredPositionTuple 3,
                initialEndpoint_fermiKernel (V t) (fun ω => if ω = 0 then -p t else p t)
                  4 rgLocalQuarticLabels x.val
              (∀ S, Continuous fun t => V t S) ∧
              (∀ t, anchoredKernelNorm (V t) A ⟨c, zero_lt_one.trans_le hc⟩ ≤ ENNReal.ofReal d) ∧
              (∀ t S, conj (V t S) = V t S) ∧
              Continuous σ ∧ Continuous v ∧ Continuous quartic ∧
              ∀ t, ‖σ t‖ ≤ J * d ∧ ‖v t‖ ≤ J * d ∧ ‖quartic t‖ ≤ J * d := by
  classical
  obtain ⟨r, W, hW, a, ha, hclass⟩ := coefficientRgFixedZeroFastRows_uniform_of_isCompact B hB (zero_le_one.trans hc)
  refine ⟨r, W, hW, a, ha, ?_⟩
  intro s b hs hb hsmall
  obtain ⟨C, K, P₀, E₀, a₀, hspatial, ⟨envelope, henv⟩,
    ⟨row, hrow₀, hrow, hrowK⟩, hExtChart,
    Z, P, D, Cgeo, hCgeo, hZ, hP, hzero, hD, hbudget, hphysical, hReal, hcont⟩ := hclass s b hs hb hsmall
  let X := B × Metric.closedBall (0 : ℂ) r
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : FirstCountableTopology OpenDensitySimplex := by unfold OpenDensitySimplex; infer_instance
  let : CompactSpace X := by dsimp [X]; infer_instance
  let : FirstCountableTopology X := by dsimp [X]; infer_instance
  have hWeightCompact : IsCompact (coefficientRgLiquidWeightCoordinates '' range W) := by
    rw [← range_comp]
    exact isCompact_range hW
  let U : CoefficientRgCompactLiquidWeightSet := ⟨range W, hWeightCompact⟩
  let Y := DressedSourceParameter s.val b
  let t₀ : B := ⟨hBne.choose, hBne.choose_spec⟩
  let y₀ : Y := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg hb.le s.property.le⟩
  let iW (t : X) : U.weights := ⟨W t, mem_range_self t⟩
  let q := 2 * C.scale
  have hq : 0 < q := by dsimp [q]; positivity [C.scale_pos]
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith [C.scale_le_half]
  let f (t : X) : HexCoord → ℂ := firstIntegrationExternalKernel (W t) firstParametersProfile.toFun q 0
  have hf (i : U.weights) (y : Y) (x : HexCoord) :
      (K i).externalKernel y x = firstIntegrationExternalKernel i.val firstParametersProfile.toFun q 0 x := by
    rw [(K i).external_fourier, funext ((hExtChart i).2.2.2 y)]
    symm
    simpa only [Fin.val_zero, pow_zero, one_mul] using
      firstStepFamily_periodicExternal_fourier i.val firstParametersProfile.support hq
        (hExtChart i).2.1 0 x
  obtain ⟨m, hm₀, hm, hmcol⟩ :=
    coefficientRgExternalKernelFamily_weighted_majorant_of_ordinary W f C.externalExponent_pos.le
      row hrow₀ hrow (fun t x => by simpa only [hf] using hrowK (iW t) y₀ x)
  have hfc (x : HexCoord) : Continuous fun t => f t x :=
    coefficientRgExternalRows_continuous_of_weightCoordinates U W hW
      (fun t => mem_range_self t) hq (fun t => (hExtChart (iW t)).2.1) 0 x
  obtain ⟨M, hM₀, hM, hprofile⟩ := coefficientRgExternalCommonProfile_majorant_of_compact
    W f C.externalExponent m hm₀ hm hmcol (restrictedExterior_continuous W hW f hfc)
    (fun t j hj => coefficientRgExternalKernelFamily_nonzero_of_separation (W t)
      firstParametersProfile hq hq₁ (hExtChart (iW t)).2.1 (hExtChart (iW t)).2.2.1 j hj)
  let idx (t : B × Y) : U.weights := iW (t.1, Z t)
  have hWc : Continuous fun t : B × Y => coefficientRgLiquidWeightCoordinates (K (idx t)).weights := by
    have hZc : Continuous Z := by
      apply continuous_induced_rng.mpr
      change Continuous fun t : B × Y => (Z t : ℂ)
      have hprod : Continuous fun t : B × Y => (s.val : ℂ) * t.2.val.1 :=
        continuous_const.mul ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
      exact hprod.congr (fun t => (hZ t).symm)
    exact (hW.comp (continuous_fst.prodMk hZc)).congr
      (fun t => congrArg coefficientRgLiquidWeightCoordinates (hExtChart (idx t)).1.symm)
  have hcontinuous := coefficientRgFirstStepSignedKernel_continuous_uniform_of_commonRows
    hexistence hparity K F (hspatial.unitDegree hc) (idx (t₀, y₀))
    (fun i => (henv i).trans (henv _).symm) M hM hM₀
    (fun i y x => by
      rw [(hExtChart i).1, show (K i).externalKernel y =
          firstIntegrationExternalKernel i.val firstParametersProfile.toFun q 0 from funext (hf i y)]
      obtain ⟨t, ht⟩ := i.property
      rw [← ht]
      exact hprofile t x)
    idx Prod.snd hWc (fun x => (hcont x).1) (fun x => (hcont x).2.1)
  obtain ⟨A, Cd, cd, hCd, hcd, hrate⟩ :=
    coefficientRgMovingFirstStep_anchoredRate_uniform_of_spatialInputs
      hexistence hparity K F (zero_lt_one.trans_le hc) hspatial
  let degree : {x : ℝ // 0 < x} := ⟨c, zero_lt_one.trans_le hc⟩
  obtain ⟨Jq, hJq, hquad⟩ := movingFirstStep_physicalPairedJets_of_anchoredNorm A degree
  obtain ⟨Jfour, hJfour, hquartic⟩ := movingFirstStep_quarticReadout_of_anchoredNorm A degree
  refine ⟨C, K, Z, P, D, Cgeo, hCgeo, hZ, hP, hzero, hD, hbudget, hphysical, A, Cd, cd, max Jq Jfour, hCd, hcd,
    hJq.trans_le (le_max_left _ _), ?_⟩
  let p (t : B × Y) := coefficientRgOrientedFermiMomentum t.1
  have hpc : Continuous p := by
    have hρ (i : Fin 3) : Continuous fun t : B × Y => t.1.val.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))
    change Continuous fun t : B × Y =>
      (Real.pi * (1 - t.1.val.val 0), -Real.pi * (1 - t.1.val.val 1))
    exact (continuous_const.mul (continuous_const.sub (hρ 0))).prodMk
      (continuous_const.mul (continuous_const.sub (hρ 1)))
  filter_upwards [hcontinuous, hrate] with β hβcontinuous hβrate
  intro hβ ξ hξ Q L T sites
  let V (t : B × Y) := movingFirstStepSignedKernel Q (K (idx t)) L T 1 sites t.2
  let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hV (S) : Continuous fun t => V t S := hβcontinuous hβ ξ hξ Q L T sites S
  have hbound (t : B × Y) : anchoredKernelNorm (V t) A degree ≤ ENNReal.ofReal d :=
    hβrate hβ ξ hξ Q (idx t) t.2 L T sites
  obtain ⟨hσ, hv, hqbound⟩ := hquad V p hV hpc d hd hbound
  obtain ⟨hfour, hfourbound⟩ :=
    hquartic V (fun t ω => if ω = 0 then -p t else p t) hV
      (fun ω => by by_cases hω : ω = 0 <;> simp only [hω, ite_true, ite_false]
                   <;> first | exact hpc.neg | exact hpc) d hd hbound
  refine ⟨hV, hbound, ?_, hσ, hv, hfour, fun t => ?_⟩
  · intro t
    have hExt (x : HexCoord) :
        conj ((K (idx t)).externalKernel t.2 x) = (K (idx t)).externalKernel t.2 x := by
      rw [(K (idx t)).external_fourier, funext ((hExtChart (idx t)).2.2.2 t.2)]
      exact movingFirstStepExternalKernel_real (idx t).val
        (by positivity [C.scale_pos]) (hExtChart (idx t)).2.1 x
    exact movingFirstStepSignedKernel_real_of_kernels Q (K (idx t)) t.2
      (hReal t) hExt L T 1 sites
  · exact ⟨(hqbound t).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd),
      (hqbound t).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd),
      (hfourbound t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)⟩

end TiltedIsing.Impl.RG

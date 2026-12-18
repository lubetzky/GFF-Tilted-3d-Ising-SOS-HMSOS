-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkJointSelectionRevised
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedNormalization
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSourceUVReadout
import TiltedIsing.Impl.Transfer.HmsosLastModeFramedSourceUVDisc
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFramePreflight
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledJointNormalization
import TiltedIsing.Impl.Transfer.HmsosSampledUniformShellBudget
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # Framed normalization at the consumer-driven sampled bulk choice -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set Grassmann
open scoped Classical Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A uniform first-step support multiplier and a shape bound give 
calculi whose vacuum degree is chosen before the small outer scale. The
same choice pays the initial trim degree reserve and applies to the causal
shells at every physical stop (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
private theorem sampledShellBudget_of_supportBound_and_stopFloor
    (B H κMax activity stopFloor : ℝ) (hB : 0 < B) (hH : 0 < H) (hκMax : 0 < κMax)
    (hActivity : 0 < activity) :
    letI := lastMode_commonF54SamplingKernel
    ∃ I lo cPlanar η S : ℝ, ∃ C Cvac : JetFlowConstants,
      1 ≤ I ∧ 0 < lo ∧ stopFloor ≤ lo ∧ 0 < cPlanar ∧ 0 < η ∧ 0 < S ∧ C.κ ≤ κMax ∧
      C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      JetFlowCalculusBounds C ∧ JetFlowCalculusBounds Cvac ∧
      4 * Cvac.ρ * Real.sqrt S ≤ activity ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        4 * Cvac.ρ * Real.sqrt F.s₀.val ≤ activity ∧
        ∀ (y : DressedSourceParameter F.s₀.val F.bStar) (D : AdaptedInfraredCutoffData),
          S2PhysicalChart F y D →
          Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo ∧
          ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
          ∀ history : SourceCriticalHistory,
            let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
            let g := criticalCausalShells (criticalHalfCutoff D)
              (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
              R.z R.Z false
            let ζ j := 1 + (R.z (j + 1) : ℂ)
            (∀ j, |R.z (j + 1)| ≤ η) →
              LastModeSampledF54ShellBudget D g ζ H lo C ∧
              (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
              ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧
                SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j) := by
  obtain ⟨I₀, M, η₀, S₀, κ, c₁, cΓ, hI₀, hM, hη₀, hS₀, hκ, hc₁, hcΓ, bounds⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound B hB
  let e := Complex.equivRealProdCLM
  let I := 1 + ‖e.symm.toContinuousLinearMap‖ * I₀ * ‖e.toContinuousLinearMap‖
  have hI : 1 ≤ I := le_add_of_nonneg_right (by positivity)
  let lo := max (Real.sqrt 2 * M * ((2 * Real.pi) * H)) stopFloor
  have hlo : 0 < lo := (by positivity : 0 < Real.sqrt 2 * M * ((2 * Real.pi) * H)).trans_le
    (le_max_left _ _)
  obtain ⟨η₁, C, Cvac, hη₁, hCalc, hGram, hκMax', hκVac, _, hρ, hCalcVac, budget⟩ :=
    lastMode_sampledF54ShellBudget_of_planarBounds H lo I κ c₁ cΓ κMax
      hH hlo hI hκ hc₁ hcΓ hκMax
  let A := activity / (4 * Cvac.ρ)
  have hA : 0 < A := div_pos hActivity
    (mul_pos (by norm_num) (zero_lt_one.trans_le Cvac.rho_ge_one))
  let S := min S₀ (A ^ 2)
  have hS : 0 < S := lt_min hS₀ (by positivity)
  have hReserve : 4 * Cvac.ρ * Real.sqrt S ≤ activity := by
    have hsqrt := Real.sqrt_le_sqrt (min_le_right S₀ (A ^ 2))
    rw [Real.sqrt_sq hA.le] at hsqrt
    exact (mul_le_mul_of_nonneg_left hsqrt (by positivity [Cvac.rho_ge_one])).trans_eq
      (mul_div_cancel₀ _ (by positivity [Cvac.rho_ge_one]))
  let η := min η₀ η₁
  refine ⟨I, lo, cΓ, η, S, C, Cvac, hI, hlo, le_max_right _ _, hcΓ, lt_min hη₀ hη₁, hS,
    hκMax', hGram, hκVac, hρ, hCalc, hCalcVac, hReserve, ?_⟩
  intro w F hw hSupport hs
  refine ⟨(mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
    (by positivity [Cvac.rho_ge_one])).trans hReserve, ?_⟩
  intro y D hChart
  obtain ⟨hInv₀, hForward, hShell⟩ := bounds w F hw hSupport (hs.trans (min_le_left _ _)) y D hChart
  have hInv : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    unfold jetAdaptedMomentumInverse
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    change ‖e.symm.toContinuousLinearMap‖ *
      ‖D.A.symm.toContinuousLinearMap.comp e.toContinuousLinearMap‖ ≤ I
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv₀ (norm_nonneg _))
      (norm_nonneg _)).trans ?_
    simp only [I, mul_assoc]
    linarith
  have hMap : Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ lo :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hForward (Real.sqrt_nonneg _))
      (by positivity)).trans (le_max_left _ _)
  refine ⟨hMap, hInv, ?_⟩
  intro history R g ζ hz
  have hRatio (j : ℕ) : |R.z j| ≤ η₀ := by
    cases j with
    | zero => rw [R.z_zero, abs_zero]; exact hη₀.le
    | succ j => exact (hz j).trans (min_le_left _ _)
  have hPlanar (j : ℕ) : SourceRGShellBounds D j κ c₁ cΓ (g j) :=
    hShell R.z R.Z R.z_zero R.Z_zero (fun k => (R.step k).2) j (fun k _ => hRatio k)
  have hNorm (j : ℕ) : ‖ζ j - 1‖ ≤ η₁ := by
    dsimp only [ζ]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact (hz j).trans (min_le_right _ _)
  exact budget D g ζ hInv (lastMode_outerShell_chartRadius_lt_pi D 0) hNorm hPlanar

/-- The common stop and error constants for the selected normalization. -/
structure HmsosSampledStoppedNormalizationData where
  lo : {r : ℝ // 0 < r}
  C : JetFlowConstants
  Cr : ℝ
  Cu : ℝ
  pressure : {p : ℝ // 0 < p}
  uvRadius : {r : ℝ // 0 < r}
  uvRate : {r : ℝ // 0 < r}
  uvBound : Finset CoefficientRgEdge → {r : ℝ // 0 < r}
  uvSize : ℝ → Finset CoefficientRgEdge → ℕ

/-- The chosen support disc also pays the ultraviolet scalar estimate.
The estimate uses the native signed planar readout as its input. Its
cutoff is fixed before slope, weight, torus and twist (eq. (5.40) [`eq:finite-source-shell-difference`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def HmsosSampledNormalizationUVScalarAt
    [LinearOrder FieldOccurrence]
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : ℝ × ℝ}
    (hξ : ξ ∈ D.parameterRange) {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m) (v : U)
    {MP : CoefficientRgMatchedFlowParameters} {w : LiquidHoneycombWeights}
    (Q : HmsosCanonicalPhysicalBulkAt D β hβ ξ hξ MP w)
    (M : LastModeSampledNormalizationMember (F.exactZero v))
    (r : Finset CoefficientRgEdge → {x : ℝ // 0 < x})
    (data : HmsosSampledStoppedNormalizationData) : Prop :=
  (∀ E, (r E).val ≤ data.uvRadius.val / ((E.card : ℝ) + 1)) ∧
  ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ D.tori),
    data.uvSize β E ≤ (T.scale : ℕ) →
    ∀ y, IsUnitTwist y → ∀ (stop : LastModeMovingCoordinates T y),
    (⟨stop.family, stop.member⟩ : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar) = ⟨(F.exactZero v).toFast, M.param⟩ →
    ∀ (split : RGCoefficientSplitCertificate D β hβ ξ hξ) {n : ℕ}
      (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
      (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (A : CoefficientRgFiniteSource E), ‖A‖ ≤ (r E).val →
      let part := coefficientRgFirstStepUltravioletSource Q.kernel E A
      HasSum (hmsosMovingFirstStepSourceSummand split (F.family v) L packing F.sites M.param E A ∅) part →
      let marks := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
      let V a := lastModeSampledSourceSpatialInput D β ξ hT (F.cut v) y MP.c.val out marks a
      let cov := witnessMovingPhysicalSiteCovariance T stop.family stop.member y
      let log a := ∑' j, firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (externalCovarianceFunctional cov) (V a)) j
      ‖grassmannScalarPart n (log (torusFirstStepProjectSources T E A) - log 0) - part‖ ≤
        (data.uvBound E).val * Real.exp (-data.uvRate.val * Real.sqrt (T.scale : ℝ))

/-- The normalization consumer prepares the physical cutoff and both
stopped calculi on the compact data. A prescribed lower stop floor can
be included before the outer scale, so the same stop can serve a finite
source estimate (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
@[expose] noncomputable def hmsosSampledNormalizationConsumer_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet)
    (stopFloor : ℝ) : HmsosSampledBulkConsumer K hK W where
  Data := HmsosSampledStoppedNormalizationData
  common F MP ord data :=
    letI := ord
    stopFloor ≤ data.lo.val ∧
      HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) _ F.exactZero data.lo.val
        (fun _ hβ _ hξ v M =>
          LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites M)
        data.C (coefficientRgMovingScale MP.Cd MP.cd) data.Cr data.Cu ∧
      (∀ w ∈ pressureWeightCoordinates '' W.weights, data.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      MP.c.val * lastMode_ultravioletExteriorCost F.constants * Real.sqrt F.constants.scale ≤
        data.pressure.val / 128 ∧
      2 * data.C.ρ * Real.sqrt F.s.val ≤ MP.c.val
  P := fun {_ _ _} F {β} {hβ} {_} {hξ} {MP} {w} hw Q M r data =>
    letI := Q.ord
    (∃ N₀ : ℕ, HmsosSampledStoppedReadoutWithFrameAt hβ hξ (pressureWeightCoordinates w)
      M N₀ data.lo.val data.C (coefficientRgMovingScale MP.Cd MP.cd β) data.Cr data.Cu) ∧
    HmsosSampledNormalizationUVScalarAt hβ hξ F
      ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q M r data
  prepare := by
    intro ord A
    letI := ord
    let U := pressureWeightCoordinates '' W.weights
    have hU : IsCompact U := hmsosCanonicalSampledWeights_compact W
    let activity : {r : ℝ // 0 < r} := ⟨1, one_pos⟩
    let H := ((FH K hK).slice 0).shapeConstant
    have hH : 0 < H := ((FH K hK).slice 0).shapeConstant_pos
    let N := hmsosSampledNormalizationFrameNumerics
      hexistence hparity K hK U hU activity A.extExponent A.extBound.val A.extBound.property
    have preflight := (hmsosSampledNormalizationFrame_prepare_of_externalInputs_and_calculus
      hexistence hparity K hK U hU activity A.extExponent A.extBound.val A.extBound.property).choose_spec
    obtain ⟨κCap, hκCap, spatial⟩ :=
      N.exists_spatialCap A.row.property A.exterior.property A.support.property
    obtain ⟨I, lo, cPlanar, η, sCap, C, Cv, hI, hlo, hLoFloor, hcPlanar, hη, hsCap,
      hCκ, hGram, hCvκ, hρ, hC, hCv, _, shell⟩ :=
      sampledShellBudget_of_supportBound_and_stopFloor
        A.support.val H κCap activity.val stopFloor A.support.property hH hκCap activity.property
    let B : LastModeSampledFrameCalculus H :=
      ⟨lo, I, cPlanar, η, C, Cv, hlo, hI, hcPlanar, hη, hC, hCv, hCvκ, hρ, hGram⟩
    let caps : HmsosSampledBulkConsumerCaps :=
      ⟨⟨sCap, hsCap⟩, B.degreeCeiling.val, ⟨κCap, hκCap⟩, ⟨1, one_pos⟩,
        N.cutoff, N.cutoff, activity, 0⟩
    refine ⟨caps, fun F hf => ?_⟩
    let S : HmsosSampledNormalizationFirstStep U N.cutoff.val A.extExponent A.extBound.val :=
      { F with scale_le := hf.outer_le }
    obtain ⟨G, _, hSpatial, read⟩ := preflight B S
    have hκ : G.flow.κ ≤ G.spatialCap.val :=
      hSpatial _ (spatial S.s_le_one C.κ_pos.le hCκ hf.row_le hf.exterior_le hf.support_eq.ge)
    have hSupports : B.Supports S.exactZero S.s :=
      B.supports_of_physicalShells S.exactZero S.s (fun v => congrArg Subtype.val (S.s_eq v))
        S.chart_eq (by
          intro v y D hChart
          have hSupport := S.support_le v
          rw [S.s_eq v, hf.support_eq] at hSupport
          have hSupport := le_of_mul_le_mul_right hSupport S.s.property
          exact (shell v.val.toLiquidHoneycombWeights (S.exactZero v).toFast (S.chart_eq v)
            hSupport ((congrArg Subtype.val (S.s_eq v)).trans_le hf.scale_le)).2 y D hChart)
    refine ⟨G.trimRate.val / 2, half_pos G.trimRate.property, fun MP hm => ?_⟩
    have hActivity : MP.c = activity := Subtype.ext hm.activity_eq
    have hDegree : 4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val := by
      have hReserve := hm.degree_reserve
      rw [div_eq_mul_inv] at hReserve
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.degree_le (by norm_num))
        (Real.sqrt_nonneg _)).trans hReserve
    have hRate := (hm.rate_le.trans (min_le_right _ _)).trans_lt (half_lt_self G.trimRate.property)
    obtain ⟨Cr, Cu, _, _, hRead⟩ := read hκ hSupports MP hActivity hDegree hRate
    let uvCap := hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK U hU
      MP.c A.extExponent A.extBound.val A.extBound.property B
    have hUVCap : S.constants.scale ≤ uvCap.val := by
      have he : uvCap.val = N.cutoff.val := by
        dsimp only [uvCap]
        rw [hActivity]
        rfl
      rw [he]
      exact S.scale_le
    let Suv : HmsosSampledNormalizationFirstStep U uvCap.val A.extExponent A.extBound.val :=
      { S with scale_le := hUVCap }
    obtain ⟨rUV, cUV, CUV, hrUV, hcUV, hCUV, hUV⟩ :=
      hmsosLastModeFramedUVDisc_atFirstStep_of_bulkReadout hexistence hparity K hK U hU
        A.extExponent A.extBound.val A.extBound.property B MP Suv
    obtain ⟨βUV, hUVAt⟩ := eventually_atTop.mp hUV
    classical
    let uvSize (β : ℝ) (E : Finset CoefficientRgEdge) : ℕ :=
      if h : βUV ≤ β ∧ β ∈ ((FH K hK).slice β).betaRange then
        (hUVAt β h.1 h.2 E).choose else 0
    let data : HmsosSampledStoppedNormalizationData :=
      ⟨⟨lo, hlo⟩, C, Cr, Cu, G.pressure, ⟨rUV, hrUV⟩, ⟨cUV, hcUV⟩, fun E => ⟨CUV E, hCUV E⟩, uvSize⟩
    let radiusCap (E : Finset CoefficientRgEdge) : {x : ℝ // 0 < x} :=
      ⟨rUV / ((E.card : ℝ) + 1), div_pos hrUV (by positivity)⟩
    have hRead' : HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) U F.exactZero lo
        (fun _ hβ _ hξ v M =>
          LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites M)
        C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := hRead
    obtain ⟨βRead, hReadAt⟩ := eventually_atTop.mp hRead'
    have hFrameDegree : 2 * C.ρ * Real.sqrt F.s.val ≤ MP.c.val := by
      have hDegree' : 4 * B.degreeCeiling.val * Real.sqrt F.s.val ≤ activity.val := by
        simpa only [hActivity] using hDegree
      have h : (5 / 2 : ℝ) * C.ρ * Real.sqrt F.s.val < activity.val :=
        G.flowDegreeReserve F.s.property hDegree'
      have hCoeff : 2 * C.ρ ≤ (5 / 2 : ℝ) * C.ρ := by linarith only [C.rho_ge_one]
      rw [hActivity]
      exact (mul_le_mul_of_nonneg_right hCoeff (Real.sqrt_nonneg _)).trans h.le
    have hExterior : MP.c.val * lastMode_ultravioletExteriorCost F.constants *
        Real.sqrt F.constants.scale ≤ G.pressure.val / 128 := by
      rw [hActivity]
      exact G.exteriorCost_le
    refine ⟨data, radiusCap, ⟨hLoFloor, hRead', G.pressure_le, hExterior, hFrameDegree⟩, max βRead βUV,
      fun r hr β hβRead hβ ξ hξ w hw Q hOrd h => ?_⟩
    let v : U := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let Ready (order : LinearOrder FieldOccurrence) : Prop :=
      letI := order
      LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites h.choose
    have hReady : Ready ord := Eq.mp (congrArg Ready hOrd) h.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hβRead' : max βRead βUV ≤ β := (le_max_right _ _).trans hβRead
    obtain ⟨N₀, hN₀⟩ := hReadAt β ((le_max_left _ _).trans hβRead') hβ
    refine ⟨⟨N₀, hN₀ ξ hξ v h.choose hReady⟩, ?_⟩
    let Read (order : LinearOrder FieldOccurrence) :=
      letI := order
      HmsosSampledNormalizationUVScalarAt hβ hξ F v Q h.choose r data
    have hScalar : Read ord := by
      refine ⟨hr, ?_⟩
      intro E T hT hSize y hy stop hSame split n out L packing a ha _part hSum
      have hβUV : βUV ≤ β := (le_max_right _ _).trans hβRead'
      let hUVrow := hUVAt β hβUV hβ E
      have hSizeUV : hUVrow.choose ≤ (T.scale : ℕ) := by
        have he : data.uvSize β E = hUVrow.choose := by
          dsimp only [data, uvSize, hUVrow]
          rw [dite_eq_left (And.intro hβUV hβ)]
        rwa [he] at hSize
      exact hUVrow.choose_spec ξ hξ split v h.choose T hT hSizeUV y hy stop hSame out L packing
        Q.kernel a (ha.trans (hr E)) hSum
    exact Eq.mp (congrArg Read hOrd.symm) hScalar

/-- The physical bulk family carrying the stopped normalization and
both bulk source calculi on one matched first step. -/
@[expose] noncomputable def hmsosCanonicalBulkInputWithJointSourcesV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet)
    (stopFloor : ℝ := 0) : HmsosCanonicalPhysicalBulkFamily K hK W :=
  Classical.choose (hmsosCanonicalSampledBulkJointV2_of_externalInputs_and_S2
    hBrouwer hS2 hexistence hparity K hK W
    (hmsosSampledNormalizationConsumer_of_externalInputs hexistence hparity K hK W stopFloor))

/-- The bulk, disc and stopped certificates at the exact choice. -/
theorem hmsosCanonicalBulkInputWithJointSourcesV2_certificates_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet)
    (stopFloor : ℝ := 0) :
    let B := hmsosCanonicalBulkInputWithJointSourcesV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W stopFloor
    HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkOneSource B ∧
      HmsosCanonicalSampledBulkDiscControl B ∧ HmsosCanonicalSampledBulkFixedMark B ∧
      (hmsosSampledNormalizationConsumer_of_externalInputs hexistence hparity K hK W stopFloor).Certifies B :=
  Classical.choose_spec (hmsosCanonicalSampledBulkJointV2_of_externalInputs_and_S2
    hBrouwer hS2 hexistence hparity K hK W
    (hmsosSampledNormalizationConsumer_of_externalInputs hexistence hparity K hK W stopFloor))

set_option backward.isDefEq.respectTransparency false in
/-- On the joint selector's compact first step, transport the framed
partition bounds to the dispersion of the actual bulk point. The scalar
uses the same ultraviolet, quadratic and sampled vacuum contributions as
the shared stop. The size cutoff includes the bounds for the retained datum
and the support-dependent source cutoff (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The size floor may be prescribed by a
finite-source consumer before selecting the shared stop. -/
theorem hmsosCanonicalJointNormalizationV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet) (stopFloor : ℝ := 0) :
    let B := hmsosCanonicalBulkInputWithJointSourcesV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W stopFloor
    ∃ (cap extExponent extBound : ℝ)
      (F : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights)
        cap extExponent extBound) (ord : LinearOrder FieldOccurrence),
      B.MP.s₀ = F.s ∧ B.MP.bStar = F.b.val ∧
      ∃ (hAt : ∀ β hlarge hβ ξ hξ w hw,
          let Q := B.bulk β hlarge hβ ξ hξ w hw
          Q.ord = ord ∧
            HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q),
        letI := ord
        ∃ (lo : ℝ) (C : JetFlowConstants) (Cr Cu : ℝ),
          0 < lo ∧ stopFloor ≤ lo ∧
          HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) _ F.exactZero lo
            (fun _ hβ _ hξ v M =>
              LastModeRealizedSampledMemberAt hβ hξ (F.family v) B.MP F.s.val F.sites M)
            C (coefficientRgMovingScale B.MP.Cd B.MP.cd) Cr Cu ∧
          ∀ (Nframe : ℕ) (Nsource : ℝ → Finset CoefficientRgEdge → ℕ),
          ∃ (Δ : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℂ) (c C₀ β₁ : ℝ),
            0 < c ∧ 0 < C₀ ∧
            ∀ β (hlarge : B.β₀ ≤ β), β₁ ≤ β →
              ∀ hβ : β ∈ ((FH K hK).slice β).betaRange,
              ∃ N₀ : ℕ,
                let Ncan (E : Finset CoefficientRgEdge) := max (max N₀ Nframe) (Nsource β E)
                ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w (hw : w ∈ W.weights),
                  let Q := B.bulk β hlarge hβ ξ hξ w hw
                  let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
                  let M := (hAt β hlarge hβ ξ hξ w hw).2.choose
                  Q.dispersion = rgDressedFourierDispersion ((F.exactZero v).physicalSetup M.param) ∧
                  Δ β ξ w = lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ
                    M.ultravioletScalar ∧
                  HmsosSampledStoppedReadoutWithFrameAt hβ
                    (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ lo C
                    (coefficientRgMovingScale B.MP.Cd B.MP.cd β) Cr Cu ∧
                  ∀ T (hT : T ∈ ((FH K hK).slice β).tori), Ncan ∅ ≤ (T.scale : ℕ) →
                    let normalization := hmsosCanonicalSourceNormalization T Q.dispersion (Δ β ξ w)
                    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
                      interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w P
                    c * normalization ≤ Z ∧ Z ≤ C₀ * normalization := by
  classical
  intro B
  obtain ⟨cap, extExponent, extBound, F, ord, hs, hb, hAt, data, ⟨hFloor, hFrame, _⟩, _, _⟩ :=
    (hmsosCanonicalBulkInputWithJointSourcesV2_certificates_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W stopFloor).2.2.2.2
  refine ⟨cap, extExponent, extBound, F, ord, hs, hb, hAt,
    data.lo.val, data.C, data.Cr, data.Cu, data.lo.property, hFloor, hFrame, ?_⟩
  letI := ord
  let C := data.C
  intro Nframe Nsource
  obtain ⟨c, C₀, hc, hC₀, hNorm⟩ := hmsosSampledStoppedNormalizationFor_of_framedReadouts
    K hK (hmsosCanonicalSampledWeights_compact W) F B.MP hparity data.lo.property hFrame
  obtain ⟨β₁, hNorm⟩ := eventually_atTop.1 hNorm
  let Δ (β : ℝ) (ξ : ℝ × ℝ) (w : LiquidHoneycombWeights) : ℂ :=
    if h : B.β₀ ≤ β ∧ β ∈ ((FH K hK).slice β).betaRange ∧
        ξ ∈ (FH K hK).parameterRange ∧ w ∈ W.weights then
      let M := (hAt β h.1 h.2.1 ξ h.2.2.1 w h.2.2.2).2.choose
      lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
    else 0
  refine ⟨Δ, c, C₀, β₁, hc, hC₀, ?_⟩
  intro β hlarge hβ₁ hβ
  let hN := hNorm β hβ₁ hβ
  refine ⟨hN.choose, ?_⟩
  intro Ncan ξ hξ w hw Q v M
  have hOrd : Q.ord = ord := (hAt β hlarge hβ ξ hξ w hw).1
  have hMember := (hAt β hlarge hβ ξ hξ w hw).2.choose_spec
  obtain ⟨_, _, _, hRealized, hChart, _, _, _⟩ := hMember
  let Ready (order : LinearOrder FieldOccurrence) : Prop :=
    letI := order
    LastModeRealizedSampledMemberAt hβ
      (coefficientRgMemSliceParameterRange (FH K hK) hξ β) (F.family v)
      B.MP F.s.val F.sites M
  have hReady : Ready ord := Eq.mp (congrArg Ready hOrd) hRealized
  have hD := hmsosCanonicalSampledDispersion_eq_of_frameChart Q M hChart
  have hΔ : Δ β ξ w =
      lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar :=
    dite_eq_left ⟨hlarge, hβ, hξ, hw⟩
  have hData := hN.choose_spec ξ _ v M hReady
  refine ⟨hD, hΔ, hData.1, ?_⟩
  intro T hT hSize normalization Z
  have hSize' : hN.choose ≤ (T.scale : ℕ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hSize
  have hBound := hData.2 T hT hSize'
  have hw' : v.val.toLiquidHoneycombWeights = w := by
    cases w
    rfl
  simpa only [normalization, Z, hD, hΔ, hw'] using hBound

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkJointSelection
public import TiltedIsing.Impl.Transfer.HmsosSampledBulkFixedMarkReserve
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkJointSelection
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkTaylorSelection
import all TiltedIsing.Impl.Transfer.HmsosSampledPhysicalSelection
import TiltedIsing.Impl.Transfer.HmsosSampledBulkShellPreflight
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightReadoutContinuity
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import TiltedIsing.Impl.Transfer.HmsosSampledCutoffGeometry
import TiltedIsing.Impl.Transfer.HmsosSampledFixedWeightSeed
import TiltedIsing.Impl.Transfer.HmsosSampledFramedTwoHistory
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTuneAt
import TiltedIsing.Impl.Transfer.HmsosSampledFixedZeroSelection
import TiltedIsing.Impl.Transfer.HmsosSampledSelectedTuningChart
import TiltedIsing.Impl.Transfer.HmsosSampledTuningCalculus
import TiltedIsing.Impl.Transfer.HmsosSampledTuningReference
import TiltedIsing.Impl.Transfer.HmsosSampledFastChart
import TiltedIsing.Impl.Transfer.HmsosSampledSignedChart
import TiltedIsing.Impl.Transfer.HmsosSampledTuningFrameWeights
import TiltedIsing.Impl.Transfer.HmsosSampledTuningAnchor
import TiltedIsing.Impl.Transfer.LastModeF54SampledSelectedRows
import TiltedIsing.Impl.Transfer.LastModeMatchedExactZeroSetup
import TiltedIsing.Impl.RG.CoefficientRgSampledTuningAnnulus
import TiltedIsing.Impl.RG.CoefficientRgSampledUniformSmallOuterShells
import TiltedIsing.Impl.Lozenge.PlaneFlip
import Mathlib.Order.Prod.Lex.Basic
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePreflight
import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer
import Mathlib.Tactic

/-! # Consumer-driven selection of the physical sampled bulk family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set
open scoped ENNReal NNReal Topology

/-- Numerical inputs of the compact first-step constructor, available before
the outer scale, matched flow and inverse temperature are selected. -/
structure HmsosSampledBulkCompactBounds where
  extExponent : ℝ
  extBound : {x : ℝ // 0 < x}
  support : {x : ℝ // 0 < x}
  row : {x : ℝ // 0 < x}
  exterior : {x : ℝ // 0 < x}
  pressure : {x : ℝ // 0 < x}

/-- Additional numerical reserves requested before the compact first step. -/
structure HmsosSampledBulkConsumerCaps where
  scale : {x : ℝ // 0 < x}
  degree : ℝ
  spatial : {x : ℝ // 0 < x}
  rate : {x : ℝ // 0 < x}
  dFirst : {x : ℝ // 0 < x}
  dOuter : {x : ℝ // 0 < x}
  exteriorActivity : {x : ℝ // 0 < x}
  beta : ℝ

/-- The first step spends the consumer's scale and exterior reserves and
retains the dimensionless row estimates from compact geometry. -/
structure HmsosSampledBulkConsumerCaps.FirstStepGuards
    (caps : HmsosSampledBulkConsumerCaps) (A : HmsosSampledBulkCompactBounds)
    {U : Set NormalizedLiquidWeight} {d : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d A.extExponent A.extBound.val) : Prop where
  scale_le : F.s.val ≤ caps.scale.val
  first_le : F.constants.scale ≤ caps.dFirst.val
  outer_le : F.constants.scale ≤ caps.dOuter.val
  support_eq : F.constants.scale = A.support.val * F.s.val
  row_le : A.row.val * Real.sqrt F.s.val ≤ F.constants.rowExponent
  exterior_le : A.exterior.val * Real.sqrt F.s.val ≤ F.constants.externalExponent
  cost_le : firstStepFamilyExternalCostConstant F.constants
    (2 * Real.exp 1 * caps.exteriorActivity.val) * Real.sqrt F.constants.scale ≤ A.pressure.val / 32

/-- The shared matched tuple pays the reserves before any member is chosen. -/
structure HmsosSampledBulkConsumerCaps.MatchedGuards
    (caps : HmsosSampledBulkConsumerCaps)
    {U : Set NormalizedLiquidWeight} {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep U d e m)
    (MP : CoefficientRgMatchedFlowParameters) (selectedRate : ℝ) : Prop where
  scale_eq : MP.s₀ = F.s
  slope_eq : MP.bStar = F.b.val
  activity_eq : MP.c.val = 1
  spatial_le : MP.κ ≤ caps.spatial.val
  degree_le : caps.degree ≤ MP.ε⁻¹
  degree_reserve : 4 / MP.ε * Real.sqrt F.s.val ≤ MP.c.val
  rate_le : MP.cd ≤ min caps.rate.val selectedRate

/-- A consumer supplies compact preflight caps and a guarded proof on the
actual matched point and its attached frame. The support radius cap and common certificate data
are fixed before the pointwise inverse-temperature quantifier. The
selected-rate refinement precedes the matched tuple and permits estimates
whose native rate depends on the common first step. -/
structure HmsosSampledBulkConsumer
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet) where
  Data : Type
  common : ∀ {d e m : ℝ},
    HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights) d e m →
    CoefficientRgMatchedFlowParameters → LinearOrder FieldOccurrence → Data → Prop
  P : ∀ {d e m : ℝ} (F : HmsosSampledNormalizationFirstStep
      (pressureWeightCoordinates '' W.weights) d e m)
    {β : ℝ} {hβ : β ∈ ((FH K hK).slice β).betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ ((FH K hK).slice β).parameterRange}
    {MP : CoefficientRgMatchedFlowParameters} {w : LiquidHoneycombWeights} (hw : w ∈ W.weights),
    HmsosCanonicalPhysicalBulkAt ((FH K hK).slice β) β hβ ξ hξ MP w →
    LastModeSampledNormalizationMember (F.exactZero ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩) →
    (Finset CoefficientRgEdge → {x : ℝ // 0 < x}) → Data → Prop
  prepare : ∀ (ord : LinearOrder FieldOccurrence) (A : HmsosSampledBulkCompactBounds),
    ∃ caps : HmsosSampledBulkConsumerCaps,
    ∀ {d : ℝ} (F : HmsosSampledNormalizationFirstStep
      (pressureWeightCoordinates '' W.weights) d A.extExponent A.extBound.val),
      caps.FirstStepGuards A F →
    ∃ selectedRate > (0 : ℝ), ∀ MP, caps.MatchedGuards F MP selectedRate →
    ∃ (data : Data) (radiusCap : (Finset CoefficientRgEdge → {x : ℝ // 0 < x})), common F MP ord data ∧
    ∃ βRead : ℝ, ∀ r : (Finset CoefficientRgEdge → {x : ℝ // 0 < x}), (∀ E, (r E).val ≤ (radiusCap E).val) →
      ∀ β : ℝ, max caps.beta βRead ≤ β →
      ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange) ξ
        (hξ : ξ ∈ ((FH K hK).slice β).parameterRange) w (hw : w ∈ W.weights)
        (Q : HmsosCanonicalPhysicalBulkAt ((FH K hK).slice β) β hβ ξ hξ MP w),
        Q.ord = ord →
        ∀ h : HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q,
          P F hw Q h.choose r data

/-- Absolute signed first-step readout on the literal native parameter,
split certificate and packing retained by the normalization frame. -/
@[expose] def HmsosCanonicalSampledBulkNativeSourceAt
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (F : HmsosSampledNormalizationFirstStep U cap extExponent extBound) (v : U)
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ D.parameterRange} {MP : CoefficientRgMatchedFlowParameters} {w : LiquidHoneycombWeights}
    (Q : HmsosCanonicalPhysicalBulkAt D β hβ ξ hξ MP w)
    (frame : HmsosCanonicalSampledBulkFrameAt F v Q) (r : Finset CoefficientRgEdge → ℝ) : Prop :=
  letI := Q.ord
  let M := frame.choose
  let split := frame.choose_spec.choose
  let L := frame.choose_spec.choose_spec.choose
  let packing := frame.choose_spec.choose_spec.choose_spec.choose
  ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E), ‖A‖ ≤ r E →
    ∀ V : Finset FieldOccurrence,
      HasSum (hmsosMovingFirstStepSourceSummand split (F.family v) L packing F.sites M.param E A V)
        (coefficientRgFirstStepSourcePart Q.kernel A V)

/-- The consumer certificate on the very frame retained at each chosen
bulk point, with common data preceding all member quantifiers. -/
@[expose] def HmsosSampledBulkConsumer.Certifies
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (consumer : HmsosSampledBulkConsumer K hK W) (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ (d e m : ℝ) (F : HmsosSampledNormalizationFirstStep
      (pressureWeightCoordinates '' W.weights) d e m) (ord : LinearOrder FieldOccurrence),
    B.MP.s₀ = F.s ∧ B.MP.bStar = F.b.val ∧
    ∃ (hAt : ∀ β hlarge hβ ξ hξ w hw,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
      (data : consumer.Data), consumer.common F B.MP ord data ∧
      (∀ β hlarge hβ ξ hξ w hw,
        HmsosCanonicalSampledBulkNativeSourceAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
          (B.bulk β hlarge hβ ξ hξ w hw) (hAt β hlarge hβ ξ hξ w hw).2 B.r) ∧
      ∀ β hlarge hβ ξ hξ w hw,
        consumer.P F hw (B.bulk β hlarge hβ ξ hξ w hw) (hAt β hlarge hβ ξ hξ w hw).2.choose
          (fun E => ⟨B.r E, B.r_pos E⟩) data

set_option backward.isDefEq.respectTransparency false in
/-- Combine two consumers before choosing a common first step and matched
member. Each certificate reads the same frame retained by the selector. -/
@[expose] def HmsosSampledBulkConsumer.and
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (left right : HmsosSampledBulkConsumer K hK W) : HmsosSampledBulkConsumer K hK W where
  Data := left.Data × right.Data
  common F MP ord data := left.common F MP ord data.1 ∧ right.common F MP ord data.2
  P := fun {_ _ _} F {_ _ _ _ _ _} hw Q M radius data =>
    left.P F hw Q M radius data.1 ∧ right.P F hw Q M radius data.2
  prepare := by
    intro ord A
    obtain ⟨L, hLeft⟩ := left.prepare ord A
    obtain ⟨R, hRight⟩ := right.prepare ord A
    let infPos (a b : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} :=
      ⟨min a.val b.val, lt_min a.property b.property⟩
    let upper : {x : ℝ // 0 < x} :=
      ⟨max L.exteriorActivity.val R.exteriorActivity.val,
        L.exteriorActivity.property.trans_le (le_max_left _ _)⟩
    let caps : HmsosSampledBulkConsumerCaps :=
      ⟨infPos L.scale R.scale, max L.degree R.degree, infPos L.spatial R.spatial,
        infPos L.rate R.rate, infPos L.dFirst R.dFirst, infPos L.dOuter R.dOuter,
        upper, max L.beta R.beta⟩
    refine ⟨caps, fun F hF => ?_⟩
    have cost {a : ℝ} (ha : a ≤ upper.val) :
        firstStepFamilyExternalCostConstant F.constants (2 * Real.exp 1 * a) *
          Real.sqrt F.constants.scale ≤ A.pressure.val / 32 :=
      (mul_le_mul_of_nonneg_right
        (firstStepFamilyExternalCostConstant_mono F.constants
          (mul_le_mul_of_nonneg_left ha (by positivity))) (Real.sqrt_nonneg _)).trans hF.cost_le
    obtain ⟨rL, hrL, leftAt⟩ := hLeft F
      ⟨hF.scale_le.trans (min_le_left _ _), hF.first_le.trans (min_le_left _ _),
        hF.outer_le.trans (min_le_left _ _), hF.support_eq, hF.row_le, hF.exterior_le,
        cost (le_max_left _ _)⟩
    obtain ⟨rR, hrR, rightAt⟩ := hRight F
      ⟨hF.scale_le.trans (min_le_right _ _), hF.first_le.trans (min_le_right _ _),
        hF.outer_le.trans (min_le_right _ _), hF.support_eq, hF.row_le, hF.exterior_le,
        cost (le_max_right _ _)⟩
    refine ⟨min rL rR, lt_min hrL hrR, fun MP hM => ?_⟩
    have hRate : MP.cd ≤ min L.rate.val R.rate.val :=
      hM.rate_le.trans (min_le_left _ _)
    have hSelectedRate : MP.cd ≤ min rL rR := hM.rate_le.trans (min_le_right _ _)
    obtain ⟨dataL, radiusL, hcL, βL, hL⟩ := leftAt MP
      ⟨hM.scale_eq, hM.slope_eq, hM.activity_eq, hM.spatial_le.trans (min_le_left _ _),
        (le_max_left _ _).trans hM.degree_le, hM.degree_reserve,
        le_min (hRate.trans (min_le_left _ _)) (hSelectedRate.trans (min_le_left _ _))⟩
    obtain ⟨dataR, radiusR, hcR, βR, hR⟩ := rightAt MP
      ⟨hM.scale_eq, hM.slope_eq, hM.activity_eq, hM.spatial_le.trans (min_le_right _ _),
        (le_max_right _ _).trans hM.degree_le, hM.degree_reserve,
        le_min (hRate.trans (min_le_right _ _)) (hSelectedRate.trans (min_le_right _ _))⟩
    refine ⟨(dataL, dataR), fun E => infPos (radiusL E) (radiusR E), ⟨hcL, hcR⟩, max βL βR, ?_⟩
    intro r hr β hβ hb ξ hξ w hw Q ho h
    have hLeftβ : max L.beta βL ≤ β := max_le
      ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
      ((le_max_left _ _).trans ((le_max_right _ _).trans hβ))
    have hRightβ : max R.beta βR ≤ β := max_le
      ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hβ))
    exact ⟨hL r (fun E => (hr E).trans (min_le_left _ _)) β hLeftβ hb ξ hξ w hw Q ho h,
      hR r (fun E => (hr E).trans (min_le_right _ _)) β hRightβ hb ξ hξ w hw Q ho h⟩

/-- Recover the first certificate, preserving the selected frame witness. -/
theorem HmsosSampledBulkConsumer.Certifies.left
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {left right : HmsosSampledBulkConsumer K hK W} {B : HmsosCanonicalPhysicalBulkFamily K hK W}
    (h : (left.and right).Certifies B) : left.Certifies B := by
  obtain ⟨d, e, m, F, ord, hs, hb, hAt, data, hCommon, hSource, hP⟩ := h
  exact ⟨d, e, m, F, ord, hs, hb, hAt, data.1, hCommon.1, hSource,
    fun β hlarge hβ ξ hξ w hw => (hP β hlarge hβ ξ hξ w hw).1⟩

/-- Recover the second certificate, preserving the selected frame witness. -/
theorem HmsosSampledBulkConsumer.Certifies.right
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {left right : HmsosSampledBulkConsumer K hK W} {B : HmsosCanonicalPhysicalBulkFamily K hK W}
    (h : (left.and right).Certifies B) : right.Certifies B := by
  obtain ⟨d, e, m, F, ord, hs, hb, hAt, data, hCommon, hSource, hP⟩ := h
  exact ⟨d, e, m, F, ord, hs, hb, hAt, data.2, hCommon.2, hSource,
    fun β hlarge hβ ξ hξ w hw => (hP β hlarge hβ ξ hξ w hw).2⟩

/-- The planar mass and stricter degree weight for the stopped finite
mixed comparison, on a packed disc strictly containing the comparison disc. -/
@[expose] def HmsosCanonicalSampledBulkFixedMark
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ A : HmsosSampledFixedMarkReserve, (∀ E, B.r E < (A.radius E : ℝ)) ∧
    ∀ β hlarge hβ ξ hξ w hw,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      letI := Q.ord
      A.At Q.cutoff Q.matched.normalizedShells Q.matched.prescribedHistory
        Q.matched.initialInteraction Q.kernel

private def HmsosSampledPhysicalBulkRunningTaylorWithFixedMarkAt
    [LinearOrder FieldOccurrence] (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (C c : ℝ) (r : Finset CoefficientRgEdge → ℝ) (A : HmsosSampledFixedMarkReserve) : Prop :=
  let F := FH K hK
  ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.slice β).betaRange) ξ (hξ : ξ ∈ (F.slice β).parameterRange) (v : U),
    let Kf := S.familyAt v MP.s₀ MP.bStar hs.symm hb.symm
    ∀ (D : AdaptedInfraredCutoffData) (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ),
      O.IsMatchedFlowMember MP (F.slice β) β hβ ξ hξ v.val.toLiquidHoneycombWeights →
      O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ v.val.toLiquidHoneycombWeights
        MP.s₀ MP.bStar MP.a MP.c MP.r S.constants Kf →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
        (y : DressedSourceParameter MP.s₀.val MP.bStar)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (hp : ∀ ω ω', ω ≠ ω' →
          2 * MP.r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
        (hnorm : anchoredKernelNorm (movingFirstStepSignedKernel Q Kf L M 1 S.sites y)
          MP.a MP.c ≠ ⊤),
        (∃ (hbStar : 0 < MP.bStar)
          (V : DressedSourceWitness (kasteleynDressedDispersionSourceData v.val.toLiquidHoneycombWeights))
          (hsFast : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith _ V))
          (hbFast : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith _ V)),
          let fast := kasteleynMovingFastFamilyOf v.val.toLiquidHoneycombWeights V
            MP.s₀ MP.bStar hbStar hsFast hbFast
          S2PhysicalChart fast y D ∧
            ∀ x, Kf.covariance.kernel y x = dressedSourceFastSpatialMatrixElement fast y x) →
        O.InitialFromCompensated (movingFirstStepPhysicalInteraction Q L M Kf y S.sites
          MP.a MP.c MP.r D.shell.p hp hnorm).toJetKernel MP.s₀.val y.val →
        let kernel := movingFirstStepBulkKernel Q Kf L M S.sites y
        let G (j : ℕ) (E : Finset CoefficientRgEdge) := sourceRGSourceOnlyScaleTerm D
          O.toProduction.normalizedShells O.toProduction.prescribedHistory
          O.initialInteraction (F := E) (coefficientRgFirstStepSourceField kernel D.shell.p) j
        (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j E) p 0 (ENNReal.ofReal (r E))) ∧
        (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤
          C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
        (∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤ C ^ 2 *
          ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
            ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
            Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))) ∧
        A.At D O.toProduction.normalizedShells O.toProduction.prescribedHistory
          O.initialInteraction kernel

private def SampledBulkJointAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {d e m : ℝ} (F : HmsosSampledNormalizationFirstStep
      (pressureWeightCoordinates '' W.weights) d e m)
    (MP : CoefficientRgMatchedFlowParameters) (order : LinearOrder FieldOccurrence)
    (βMin : ℝ) (radiusCap : (Finset CoefficientRgEdge → {x : ℝ // 0 < x}))
    (κSource ρSource Kflow Cflow rflow : ℝ) : Prop :=
  ∃ B : HmsosCanonicalPhysicalBulkFamily K hK W,
    B.MP = MP ∧ βMin ≤ B.β₀ ∧ (∀ E, B.r E ≤ (radiusCap E).val) ∧
    HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkDiscControl B ∧
    HmsosCanonicalSampledBulkFixedMark B ∧
    (∀ β hlarge hβ ξ hξ w hw,
      let P := B.bulk β hlarge hβ ξ hξ w hw
      letI := P.ord
      SampledBulkOneSourceAt P.cutoff P.matched P.kernel κSource ρSource Kflow Cflow rflow) ∧
    ∃ hAt : ∀ β hlarge hβ ξ hξ w hw,
        let P := B.bulk β hlarge hβ ξ hξ w hw
        P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ P,
      ∀ β hlarge hβ ξ hξ w hw,
        HmsosCanonicalSampledBulkNativeSourceAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
          (B.bulk β hlarge hβ ξ hξ w hw) (hAt β hlarge hβ ξ hξ w hw).2 B.r

private theorem sampledBulk_nativeSource_reindex
    [LinearOrder FieldOccurrence]
    {s₁ s₂ : {x : ℝ // 0 < x}} {b₁ b₂ : ℝ} (hs : s₁ = s₂) (hb : b₁ = b₂)
    {C : FirstStepFamilyConstants}
    {K₁ : FirstStepFamilyData (DressedSourceParameter s₁.val b₁) C}
    {K₂ : FirstStepFamilyData (DressedSourceParameter s₂.val b₂) C}
    (hK : HEq K₁ K₂)
    {y₁ : DressedSourceParameter s₁.val b₁} {y₂ : DressedSourceParameter s₂.val b₂}
    (hy : y₁.val = y₂.val)
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ D.parameterRange}
    (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (V : Finset FieldOccurrence)
    (h : HasSum (hmsosMovingFirstStepSourceSummand split K₁ L packing sites y₁ E A V)
      (coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel split K₁ L packing sites y₁) A V)) :
    HasSum (hmsosMovingFirstStepSourceSummand split K₂ L packing sites y₂ E A V)
      (coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel split K₂ L packing sites y₂) A V) := by
  subst s₂ b₂
  cases hK
  have hy' : y₁ = y₂ := Subtype.ext hy
  subst y₂
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly of the bulk family on the sampled members.
The ultraviolet disc comes from the positive pressure margin on the
selected first step. The response uses one common constant and keeps
the exact compensated chart, signed first-step kernel, and prescribed
history of each member (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_physicalTaylor
    [order : LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (βMin : ℝ) (radiusCap : (Finset CoefficientRgEdge → {x : ℝ // 0 < x}))
    (hWeights : pressureWeightCoordinates '' W.weights ⊆ U)
    {κSource ρSource Kflow Cflow rflow : ℝ}
    (hOneSource : SampledBulkNativeOneSourceRows K hK S MP hWeights
      κSource ρSource Kflow Cflow rflow)
    (hBase : HmsosI103SampledMembersAt K hK S MP hs hb)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ v : U, p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32)
    {C c : ℝ} {r : Finset CoefficientRgEdge → ℝ}
    (hC : 0 < C) (hc : 0 < c) (hr : ∀ E, 0 < r E)
    (A : HmsosSampledFixedMarkReserve) (hPacked : ∀ E, r E ≤ (A.radius E : ℝ))
    (hTaylor : HmsosSampledPhysicalBulkRunningTaylorWithFixedMarkAt K hK S MP hs hb C c r A) :
    SampledBulkJointAt (K := K) (hK := hK) (sampledFirstStep_restrict S hWeights) MP order
      βMin radiusCap κSource ρSource Kflow Cflow rflow := by
  classical
  let F := FH K hK
  obtain ⟨R, hR, hUV⟩ := hmsosSampledBulkSourceSummands_of_pressureMargin_and_externalInputs
    F hexistence hparity S MP hs hb hp hfloor hcost
  obtain ⟨Cu, cu, Ru, hCu, hcu, hRu, hUVTaylor⟩ :=
    hmsosSampledBulkUltravioletTaylor_of_pressureMargin_and_externalInputs
      F hexistence hparity S MP hs hb hp hfloor hcost
  let C' := max C Cu
  let c' := min c cu
  have hC' : 0 < C' := hC.trans_le (le_max_left _ _)
  have hc' : 0 < c' := lt_min hc hcu
  obtain ⟨Cr, hCr, hResponse⟩ := hmsosCanonicalSampledBulkUniformResponse_of_physicalTaylorOn hC' hc'
  let r' (E : Finset CoefficientRgEdge) := min (r E) (min R Ru)
  let radius (E : Finset CoefficientRgEdge) := min (r' E) (1 / (2 * C' * ((E.card : ℝ) + 1)))
  let rB (E : Finset CoefficientRgEdge) :=
    min (min (radius E / 2) (1 / (2 * Cr * ((E.card : ℝ) + 1)))) ((radiusCap E).val / 2)
  have hr' (E) : 0 < r' E := lt_min (hr E) (lt_min hR hRu)
  have hRadius (E : Finset CoefficientRgEdge) : 0 < radius E := lt_min (hr' E) (by positivity)
  have hrB (E : Finset CoefficientRgEdge) : 0 < rB E :=
    lt_min (lt_min (half_pos (hRadius E)) (by positivity)) (half_pos (radiusCap E).property)
  have hrCap (E : Finset CoefficientRgEdge) : rB E ≤ (radiusCap E).val :=
    (min_le_right _ _).trans (half_le_self (radiusCap E).property.le)
  have hrHalf (E : Finset CoefficientRgEdge) : rB E ≤ radius E / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hrOpen (E : Finset CoefficientRgEdge) : rB E < radius E :=
    (hrHalf E).trans_lt (half_lt_self (hRadius E))
  have hrB' (E : Finset CoefficientRgEdge) : rB E ≤ r' E :=
    (hrOpen E).le.trans (min_le_left _ _)
  have hDisc (E : Finset CoefficientRgEdge) : (E.card : ℝ) * Cr * rB E ≤ 1 / 2 := by
    have hDen : 0 < 2 * Cr * ((E.card : ℝ) + 1) := by positivity
    calc
      _ ≤ (E.card : ℝ) * Cr * (1 / (2 * Cr * ((E.card : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
      _ ≤ _ := by
        rw [mul_one_div, div_le_iff₀ hDen]
        nlinarith only [hCr]
  have hrR (E : Finset CoefficientRgEdge) : radius E ≤ R :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrU (E) : r' E ≤ Ru := (min_le_right _ _).trans (min_le_right _ _)
  have hexp {a : ℝ} (ha : c' ≤ a) (x : ℝ) : Real.exp (-a * Real.sqrt x) ≤
      Real.exp (-c' * Real.sqrt x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (Real.sqrt_nonneg _))
  unfold HmsosI103SampledMembersAt at hBase
  unfold HmsosSampledPhysicalBulkRunningTaylorWithFixedMarkAt at hTaylor
  unfold SampledBulkNativeOneSourceRows at hOneSource
  obtain ⟨threshold, hThreshold⟩ := eventually_atTop.mp
    (hBase.and (hTaylor.and (hUV.and (hUVTaylor.and hOneSource))))
  let β₀ := max (max 1 threshold) βMin
  let S' := sampledFirstStep_restrict S hWeights
  have hAt (β : ℝ) (hlarge : β₀ ≤ β) (hβ : β ∈ (F.slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) (hw : w ∈ W.weights) :
      ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ
          (coefficientRgMemSliceParameterRange F hξ β) MP w,
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        (∀ E, (P.response.sourceFunctional E).radius = radius E) ∧
        (∀ E, (P.response.sourceFunctional E).smallerRadius = rB E) ∧
        (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
          P.matched.normalizedShells P.matched.prescribedHistory
          P.matched.initialInteraction P.kernel C' c' r') ∧
        P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S' ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ P ∧
        (letI := P.ord
         SampledBulkOneSourceAt P.cutoff P.matched P.kernel κSource ρSource Kflow Cflow rflow) ∧
        (∀ E, (P.response.sourceFunctional E).tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹) ∧
        (letI := P.ord
         A.At P.cutoff P.matched.normalizedShells P.matched.prescribedHistory
           P.matched.initialInteraction P.kernel) := by
    let v : U := ⟨pressureWeightCoordinates w, hWeights ⟨w, hw, rfl⟩⟩
    have hv : v.val.toLiquidHoneycombWeights = w := by cases w; rfl
    let Kf := S.familyAt v MP.s₀ MP.bStar hs.symm hb.symm
    let hξ' := coefficientRgMemSliceParameterRange F hξ β
    obtain ⟨hMember, hT, hSource, hUT, hFlow⟩ := hThreshold β ((le_max_right _ _).trans ((le_max_left _ _).trans hlarge))
    obtain ⟨D, _, _, O, hO, _, hTie⟩ := hMember hβ ξ hξ' v
    obtain ⟨hbStar, witness, hsFast, hbFast, L, M, y, hOne, hScale, hMargin, hW, hFast, hExt,
      hOuter, hCenters, hD, hLinear, hA, hChi, hSep, hInit⟩ := hTie
    obtain ⟨Q⟩ := propFermionInputCoefficientSplitting (F.slice β) β hβ ξ hξ'
    obtain ⟨hNorm, hV⟩ := hInit Q S.sites
    have hTie' : O.TiedToMatchedMemberAt (F.slice β) β hβ ξ hξ' v.val.toLiquidHoneycombWeights
        MP.s₀ MP.bStar MP.a MP.c MP.r S.constants Kf :=
      ⟨hbStar, witness, hsFast, hbFast, L, M, y, hOne, hScale, hMargin, hW, hFast, hExt,
        hOuter, hCenters, hD, hLinear, hA, hChi, hSep, hInit⟩
    let kernel := movingFirstStepBulkKernel Q Kf L M S.sites y
    let O' := O.toProduction
    let fast := kasteleynMovingFastFamilyOf v.val.toLiquidHoneycombWeights witness
      MP.s₀ MP.bStar hbStar hsFast hbFast
    have hChart : S2PhysicalChart fast y D :=
      ⟨Subtype.ext hOuter, hCenters.symm, hD, hLinear, hA, hChi⟩
    obtain ⟨hg, hPoint, hMerge, hMarks⟩ := hT hβ ξ hξ' v D O hO hTie' L M y Q hSep hNorm
      ⟨hbStar, witness, hsFast, hbFast, hChart, hFast y⟩ hV
    obtain ⟨hu, hUVPoint⟩ := hUT hβ ξ hξ' Q v y L M
    have hOuterScale : infraredScale D.shell 0 = MP.s₀.val := by simp [infraredScale, hOuter]
    have hTaylor' : CoefficientRgSourceShellPhysicalTaylorOn D O'.normalizedShells
        O'.prescribedHistory O'.initialInteraction kernel C' c' r' := by
      refine ⟨hr', ?_, ?_, ?_, ?_, ?_⟩
      · intro E
        obtain ⟨P, hP⟩ := hu E
        exact ⟨P, hP.mono (ENNReal.ofReal_pos.mpr (hr' E)) (ENNReal.ofReal_le_ofReal (hrU E))⟩
      · intro j E
        obtain ⟨P, hP⟩ := hg j E
        exact ⟨P, hP.mono (ENNReal.ofReal_pos.mpr (hr' E))
          (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
      · intro j m e
        refine (hPoint j m e).trans (mul_le_mul ?_ (hexp (min_le_left _ _) _) (by positivity)
          (by positivity))
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_left _ _) _) (by positivity)
      · intro m e
        rw [hOuterScale]
        exact (hUVPoint m e).trans (mul_le_mul (pow_le_pow_left₀ hCu.le (le_max_right _ _) _)
          (hexp (min_le_right _ _) _) (by positivity) (by positivity))
      · intro j e
        refine (hMerge j e).trans (mul_le_mul (pow_le_pow_left₀ hC.le (le_max_left _ _) _) ?_
          (Finset.sum_nonneg fun k _ => by positivity) (by positivity))
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hexp (min_le_left _ _) _) (by positivity)
    obtain ⟨B₀, hBC, hBs, hBr, hBu, hBg⟩ := hResponse Q Kf L M S.sites y D O'.normalizedShells
      O'.prescribedHistory O'.initialInteraction r' hTaylor'
    choose T hTC hTr _ _ using fun E =>
      coefficientRgSourceTaylorControl_of_physicalTaylorOn hC' hc'.le hTaylor' E
    have hTrad (E : Finset CoefficientRgEdge) : (T E).radius = radius E := by
      rw [CoefficientRgSourceTaylorControl.radius, hTC E, hTr E]
    let tailFunctional (E : Finset CoefficientRgEdge) : CoefficientRgFiniteSourceFunctional E :=
      let f := B₀.sourceFunctional E
      let t := (T E).functional
      { f with
        smallerRadius := rB E
        smallerRadius_pos := hrB E
        smallerRadius_lt := (hrOpen E).trans_eq (hBr E).symm
        tailConstant := t.tailConstant
        tailConstant_pos := t.tailConstant_pos
        infrared_tail := by
          intro a ha j
          have ha' : ‖a‖ < radius E := ha.trans_lt (hrOpen E)
          have hEq : f.limit a = t.limit a := by
            rw [f.series_eq a (by rwa [hBr E]), t.series_eq a (by
              change ‖a‖ < (T E).radius
              rwa [hTrad E])]
            rw [hBu E, hBg E]
            rfl
          have ht : ‖a‖ ≤ t.smallerRadius := by
            change ‖a‖ ≤ (T E).radius / 2
            rw [hTrad E]
            exact ha.trans (hrHalf E)
          have htail := t.infrared_tail a ht j
          change ‖f.limit a - _‖ ≤ _
          rw [hEq, hBu E, hBg E]
          exact htail }
    let B : HmsosCanonicalAnalyticBulkResponse :=
      { B₀ with sourceFunctional := tailFunctional }
    let E := S.exactZero v
    have hsE : MP.s₀ = E.s₀ := hs.trans (S.s_eq v).symm
    have hbE : MP.bStar = E.bStar := hb.trans (S.b_eq v).symm
    let z : DressedSourceParameter E.s₀.val E.bStar :=
      ⟨y.val, by rw [← hsE, ← hbE]; exact y.property⟩
    have hV' : O.initialInteraction = coefficientRgCompensatedInitialInteraction
        (movingFirstStepPhysicalInteraction Q L M Kf y S.sites MP.a MP.c MP.r D.shell.p
          hSep hNorm).toJetKernel (infraredScale D.shell 0) y.val := by
      rw [hOuterScale]
      exact hV
    have hKf : HEq Kf (S.family v) := S.familyAt_heq v MP.s₀ MP.bStar hs.symm hb.symm
    obtain ⟨hNativeNorm, hNativeV, hNativeKernel⟩ := sampledBulk_reindexEndpoint hsE hbE
      hKf (y₁ := y) (y₂ := z) rfl Q L M S.sites D MP.a MP.c MP.r hSep O.initialInteraction hNorm hV'
    obtain ⟨M₀, hM₀, hParam, hChart₀, hHistory₀, hInteraction₀⟩ :=
      lastMode_realizedSampledMemberAt_of_physicalFastChart Q L M v.val.toLiquidHoneycombWeights
        MP E (S.chart_eq v) hsE.symm fast rfl hsE y z rfl (S.family v) S.sites D O.initialInteraction
        O.flow.history hSep hNativeNorm hNativeV hChart (tunedHistoryAt_of_sampledMatchedMember MP O hO)
    have hData : fast.source.toDressedDispersionSourceData = E.source.toDressedDispersionSourceData := by
      have sameData (F₁ F₂ : DressedDispersionSourceData) (he : F₁.chart = F₂.chart) : F₁ = F₂ := by
        cases F₁
        cases F₂
        cases he
        rfl
      exact sameData _ _ (S.chart_eq v).symm
    have hSetup : sourceFastSetup fast y = sourceFastSetup E.toFast z :=
      lastMode_sourceFastSetup_eq_exactZero_of_data fast E y z hData hsE rfl
    have hNativeChart : S2PhysicalChart E.toFast z D := by
      refine ⟨hChart.1.trans hsE, ?_, ?_, ?_, ?_, ?_⟩
      · exact hChart.2.1.trans (congrArg
          (fun P ν => Complex.equivRealProd (physicalDispersionPoint P ν)) hSetup)
      · simpa only [hSetup] using hChart.2.2.1
      · simpa only [hSetup] using hChart.2.2.2.1
      · simpa only [hSetup] using hChart.2.2.2.2.1
      · simpa only [hSetup] using hChart.2.2.2.2.2
    have hFlow' : SampledBulkOneSourceAt D O' kernel κSource ρSource Kflow Cflow rflow := by
      change SampledBulkOneSourceAt D O' (movingFirstStepBulkKernel Q Kf L M S.sites y)
        κSource ρSource Kflow Cflow rflow
      rw [hNativeKernel]
      exact hFlow hβ ξ hξ' ⟨w, hw⟩ Q z L M D O' hNativeChart
        ((O.isMatchedFlowMember_toProduction_iff MP _ β hβ ξ hξ'
          v.val.toLiquidHoneycombWeights).mpr hO)
    have hM : LastModeRealizedSampledMemberAt hβ hξ' (S.family v) MP S.s.val S.sites M₀ :=
      (S.s_eq v) ▸ hM₀
    have hPhys : ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP
        v.val.toLiquidHoneycombWeights, P.response = B ∧
          (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
            P.matched.normalizedShells P.matched.prescribedHistory
            P.matched.initialInteraction P.kernel C' c' r') ∧
          P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S v P ∧
          (letI := P.ord
           SampledBulkOneSourceAt P.cutoff P.matched P.kernel κSource ρSource Kflow Cflow rflow) ∧
        (∀ E, (P.response.sourceFunctional E).tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹) ∧
        (letI := P.ord
         A.At P.cutoff P.matched.normalizedShells P.matched.prescribedHistory
           P.matched.initialInteraction P.kernel) := by
      refine ⟨{
        response := B
        cutoff := D
        matched := O'
        ord := order
        member := (O.isMatchedFlowMember_toProduction_iff MP (F.slice β) β hβ ξ hξ'
          v.val.toLiquidHoneycombWeights).mpr hO
        dispersion := rgDressedFourierDispersion (sourceFastSetup fast y)
        dispersion_eq := fun k => (rgDressedFourierDispersion_projection _ k).trans (hD k).symm
        kernel := kernel
        physical := ?_
        ultraviolet_eq := hBu
        shell_eq := hBg }, rfl, hTaylor', rfl, ?_, hFlow', (fun _ => rfl), hMarks⟩
      · refine ⟨S.constants, Kf, hbStar, witness, hsFast, hbFast, L, M, S.sites, y, hOne, hScale,
        hMargin, hW, hFast, hExt, hOuter, hCenters, hD, hLinear, hA, hChi, hSep, ?_⟩
        intro Q'
        obtain ⟨hNorm', hV'⟩ := hInit Q' S.sites
        refine ⟨hNorm', hV', fun E a ha V => ?_⟩
        exact hSource hβ ξ hξ' Q' Q v y L M E a
          (ha.trans_le ((hBr E).le.trans (hrR E))) V
      · exact ⟨M₀, Q, L, M, hM, hChart₀, hHistory₀, hInteraction₀, hParam.symm ▸ hNativeKernel⟩
    obtain ⟨P, hP, hPTaylor, hOrder, hPFrame, hPOne, hPTail, hPMarks⟩ := hPhys
    have hBs' : B.s₀ = MP.s₀.val := hBs.trans hOuterScale
    have hExists (w' : LiquidHoneycombWeights) (he : v.val.toLiquidHoneycombWeights = w') :
        ∃ P : HmsosCanonicalPhysicalBulkAt (F.slice β) β hβ ξ hξ' MP w',
        P.response.C = Cr ∧ P.response.s₀ = MP.s₀.val ∧
        (∀ E, (P.response.sourceFunctional E).radius = radius E) ∧
        (∀ E, (P.response.sourceFunctional E).smallerRadius = rB E) ∧
        (letI := P.ord; CoefficientRgSourceShellPhysicalTaylorOn P.cutoff
          P.matched.normalizedShells P.matched.prescribedHistory
          P.matched.initialInteraction P.kernel C' c' r') ∧
        P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S v P ∧
          (letI := P.ord
           SampledBulkOneSourceAt P.cutoff P.matched P.kernel κSource ρSource Kflow Cflow rflow) ∧
        (∀ E, (P.response.sourceFunctional E).tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹) ∧
        (letI := P.ord
         A.At P.cutoff P.matched.normalizedShells P.matched.prescribedHistory
           P.matched.initialInteraction P.kernel) := by
      subst w'
      exact ⟨P, hP ▸ hBC, hP ▸ hBs', fun E => hP ▸ hBr E, fun E => hP ▸ rfl, hPTaylor, hOrder, hPFrame, hPOne, hPTail, hPMarks⟩
    exact hExists w hv
  let bulk β hlarge hβ ξ hξ w hw := Classical.choose (hAt β hlarge hβ ξ hξ w hw)
  let B : HmsosCanonicalPhysicalBulkFamily K hK W := {
    MP := MP
    Cr := Cr
    s₀ := MP.s₀.val
    Cr_pos := hCr
    s₀_pos := MP.s₀.property
    r := rB
    r_pos := hrB
    β₀ := β₀
    β₀_pos := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    bulk := bulk
    uniform := fun β hlarge hβ ξ hξ w hw => by
      obtain ⟨hbc, hbs, hbr, hsmall, _⟩ := Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
      exact ⟨hbc.le, hbs.ge, fun E => (hrOpen E).le.trans (hbr E).ge⟩ }
  have hFrameAt β hlarge hβ ξ hξ w hw :
      let P := B.bulk β hlarge hβ ξ hξ w hw
      P.ord = order ∧ HmsosCanonicalSampledBulkFrameAt S'
        ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ P := by
    obtain ⟨_, _, _, _, _, hOrder, hFrame, _⟩ :=
      Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact ⟨hOrder, hFrame⟩
  refine ⟨B, rfl, le_max_right _ _, hrCap, ⟨C', c', r', hC', hc', hrB', ?_⟩, ?_, ?_, ?_, hFrameAt, ?_⟩
  · intro β hlarge hβ ξ hξ w hw
    obtain ⟨_, _, _, hsmall, hTaylor, _⟩ := Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact ⟨hTaylor, fun E => (hsmall E).ge⟩
  · intro β hlarge hβ ξ hξ w hw E
    obtain ⟨hC, _, _, _, _, _, _, _, hTail, _⟩ :=
      Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact ⟨hTail E, hC.symm ▸ hDisc E⟩
  · refine ⟨A, fun E => (hrOpen E).trans_le
      ((min_le_left _ _).trans ((min_le_left _ _).trans (hPacked E))), ?_⟩
    intro β hlarge hβ ξ hξ w hw
    obtain ⟨_, _, _, _, _, _, _, _, _, hMarks⟩ :=
      Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact hMarks
  · intro β hlarge hβ ξ hξ w hw
    obtain ⟨_, _, _, _, _, _, _, hOne, _⟩ :=
      Classical.choose_spec (hAt β hlarge hβ ξ hξ w hw)
    exact hOne
  · intro β hlarge hβ ξ hξ w hw
    let P := B.bulk β hlarge hβ ξ hξ w hw
    let u : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let v : U := ⟨u.val, hWeights u.property⟩
    have h := hFrameAt β hlarge hβ ξ hξ w hw
    let frame := h.2
    intro E a ha V
    let M := frame.choose
    let split := frame.choose_spec.choose
    let L := frame.choose_spec.choose_spec.choose
    let packing := frame.choose_spec.choose_spec.choose_spec.choose
    have hKernel := frame.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    let Read (ord : LinearOrder FieldOccurrence) :=
      letI := ord
      HasSum (hmsosMovingFirstStepSourceSummand split (S.family v) L packing S.sites M.param E a V)
        (coefficientRgFirstStepSourcePart P.kernel a V)
    change Read P.ord
    apply Eq.mp (congrArg Read h.1.symm)
    have hsE : MP.s₀ = (S.exactZero v).s₀ := hs.trans (S.s_eq v).symm
    have hbE : MP.bStar = (S.exactZero v).bStar := hb.trans (S.b_eq v).symm
    let y : DressedSourceParameter MP.s₀.val MP.bStar :=
      ⟨M.param.val, by rw [hsE, hbE]; exact M.param.property⟩
    have hSourceAt := (hThreshold β ((le_max_right _ _).trans ((le_max_left _ _).trans hlarge))).2.2.1
    have hAmp : ‖a‖ < R := (ha.trans_lt (hrOpen E)).trans_le (hrR E)
    have hSum := hSourceAt hβ ξ (coefficientRgMemSliceParameterRange F hξ β)
      split split v y L packing E a hAmp V
    have hNative := sampledBulk_nativeSource_reindex hsE hbE
      (S.familyAt_heq v MP.s₀ MP.bStar hs.symm hb.symm) (y₂ := M.param) rfl split L packing
        S.sites E a V hSum
    let KernelEq (ord : LinearOrder FieldOccurrence) :=
      letI := ord
      P.kernel = movingFirstStepBulkKernel split (S.family v) L packing S.sites M.param
    have hKernel' : KernelEq order := Eq.mp (congrArg KernelEq h.1) hKernel
    change P.kernel = movingFirstStepBulkKernel split (S.family v) L packing S.sites M.param at hKernel'
    change HasSum _ (coefficientRgFirstStepSourcePart P.kernel a V)
    rw [hKernel']
    exact hNative

/-- At the selected first step, the ordinary shell bounds, pinned shell
bounds and initial trim give the analytic bulk response and covariance
on the compact sampled family (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_shellBounds
    [order : LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    (βMin : ℝ) (radiusCap : (Finset CoefficientRgEdge → {x : ℝ // 0 < x}))
    (hWeights : pressureWeightCoordinates '' W.weights ⊆ U)
    {κSource ρSource Kflow Cflow rflow : ℝ}
    (hOneSource : SampledBulkNativeOneSourceRows K hK S MP hWeights
      κSource ρSource Kflow Cflow rflow)
    (hBase : HmsosI103SampledMembersAt K hK S MP hs hb)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ v : U, p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (Cpoint : ℝ) (hCpoint : 0 < Cpoint)
    (hs₁ : MP.s₀.val ≤ 1) (hDegree : 2 * C.ρ * Real.sqrt MP.s₀.val < 1)
    (hShell : HmsosSampledBulkShellBoundsAt K hK S MP hs hb C Cpoint) :
    SampledBulkJointAt (K := K) (hK := hK) (sampledFirstStep_restrict S hWeights) MP order
      βMin radiusCap κSource ρSource Kflow Cflow rflow := by
  obtain ⟨C₀, c, r, A, hC₀, hc, hr, hPacked, hBound⟩ :=
    hmsosSampledBulkPointwiseTaylorWithFixedMark_of_pressureMargin_and_initialTrim (FH K hK)
      hexistence hparity S MP hs hb hp hfloor hcost C hcalc Cpoint hCpoint hs₁ hDegree
  apply hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_physicalTaylor
    hexistence hparity S MP hs hb βMin radiusCap hWeights hOneSource hBase hp hfloor hcost hC₀ hc hr A hPacked
  unfold HmsosSampledPhysicalBulkRunningTaylorWithFixedMarkAt
  unfold HmsosSampledBulkShellBoundsAt at hShell
  filter_upwards [hBound, hShell] with β hTaylor hShell
  intro hβ ξ hξ w Kf D O hMember hTie L M y Q hSep hNorm hChart hInitial
  have hScale : infraredScale D.shell 0 = MP.s₀.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOuter, _⟩ := hTie
    simp only [infraredScale, pow_zero, div_one, hOuter]
  obtain ⟨hShell, hTrim, hPoint⟩ :=
    hShell hβ ξ hξ w D O hMember hTie L M y Q hSep hNorm hChart hInitial
  exact hTaylor hβ ξ hξ w y L M Q D O hScale hMember hShell hTrim hPoint

/-- The compact canonical bulk family at a sampled tuple selected
with the common support, cutoff and endpoint reserves. The numerical
guards precede the sampled tuple. Both source radii and responses are
then uniform in the matched members (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_endpointReserves
    [order : LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (support κEndpoint : ℝ) (hSupport : 0 < support) (hEndpoint : 0 < κEndpoint) :
    ∃ sCap ρ : ℝ, 0 < sCap ∧ 0 < ρ ∧
      ∀ {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
        {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
        (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
        (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val),
      S.constants.scale ≤ support * S.s.val →
      MP.s₀.val ≤ sCap → κEndpoint ≤ MP.κ → Real.sqrt 2 * ρ ≤ MP.ε⁻¹ →
      ∀ (βMin : ℝ) (radiusCap : (Finset CoefficientRgEdge → {x : ℝ // 0 < x})) (hWeights : pressureWeightCoordinates '' W.weights ⊆ U),
      ∀ {κSource ρSource Kflow Cflow rflow : ℝ},
      SampledBulkNativeOneSourceRows K hK S MP hWeights κSource ρSource Kflow Cflow rflow →
      HmsosI103SampledMembersAt K hK S MP hs hb →
      ∀ p : ℝ, 0 < p → (∀ v : U, p ≤ freeDimerPressure v.val.toLiquidHoneycombWeights) →
      firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
        Real.sqrt S.constants.scale ≤ p / 32 →
      SampledBulkJointAt (K := K) (hK := hK) (sampledFirstStep_restrict S hWeights) MP order
      βMin radiusCap κSource ρSource Kflow Cflow rflow := by
  obtain ⟨sCap, C, Cpoint, hsCap, hPoint, hCalc, hPreflight⟩ :=
    hmsosSampledBulkShellBoundsAt_of_support_and_endpointReserves support κEndpoint hSupport hEndpoint
  refine ⟨sCap, C.ρ, hsCap, zero_lt_one.trans_le C.rho_ge_one, ?_⟩
  intro K hK W U cap extExponent extBound S MP hs hb hSupportS hScale hκ hρ
    βMin radiusCap hWeights κSource ρSource Kflow Cflow rflow hOneSource hBase p hp hFloor hCost
  obtain ⟨hs₁, hDegree, hShell⟩ := hPreflight K hK S MP hs hb hSupportS hScale hκ hρ
  exact hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_shellBounds
    hexistence hparity S MP hs hb βMin radiusCap hWeights hOneSource hBase hp hFloor hCost C hCalc Cpoint hPoint hs₁ hDegree hShell

set_option backward.isDefEq.respectTransparency false in
/-- The bulk input of the canonical-law reduction on the ordinary sampled
members (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). The compact
geometry fixes the spatial, degree and rate reserves of both source
calculi before selecting the first step. The same member supplies the
analytic response and the single-edge flow (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosCanonicalSampledBulkJointV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Wbulk : CoefficientRgCompactLiquidWeightSet) (consumer : HmsosSampledBulkConsumer K hK Wbulk) :
    ∃ B : HmsosCanonicalPhysicalBulkFamily K hK Wbulk,
      HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkOneSource B ∧
      HmsosCanonicalSampledBulkDiscControl B ∧ HmsosCanonicalSampledBulkFixedMark B ∧ consumer.Certifies B := by
  let order : LinearOrder FieldOccurrence :=
    inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))
  let extra := pressureWeightCoordinates '' Wbulk.weights
  have hExtra : IsCompact extra := hmsosCanonicalSampledWeights_compact Wbulk
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let packing : Dimers.PlaneHoneycombMatching := planeMatchingOfEquiv (Equiv.refl HexCoord)
    (fun p => (honeycomb_adj_black_iff p (whiteVertex p)).mpr ⟨2, by simp [honeycombNeighborCoord]⟩)
  let q : OpenDensitySimplex := ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_succ]⟩
  let Q : Set OpenDensitySimplex := {q}
  have hQ : IsCompact Q := isCompact_singleton
  let q₀ : Q := ⟨q, Set.mem_singleton q⟩
  obtain ⟨Liq, W, hW, hExtraW, hWliq, _, u₀, _, hu₀, _, chart⟩ :=
    hmsosI103SampledFixedZeroChart_of_compactDensities Q hQ extra hExtra
  let i : W → Liq.weights := fun w => ⟨w.val.toLiquidHoneycombWeights, hWliq w⟩
  obtain ⟨extExponent, extBound, support, exterior, pressure, hExtBound, hSupport, hExterior,
    hP, hPressure, geometry⟩ := hmsosI103SampledCutoffGeometry_with_tuningRows_of_compactWeights Liq i
      (fun _ => rfl) sites
  obtain ⟨row, hRow, installRows⟩ := hmsosSampledNormalization_fastEnvelope_uniform_scaled W hW support hSupport
  obtain ⟨κTree, sTree, ηTree, hκTree, hsTree, hηTree, treeCalc⟩ :=
    hmsosI103SampledTuningCalculus_of_supportBound support hSupport
  let A₀ : HmsosSampledBulkCompactBounds :=
    ⟨extExponent, ⟨extBound, hExtBound⟩, ⟨support, hSupport⟩, ⟨row, hRow⟩,
      ⟨exterior, hExterior⟩, ⟨pressure, hP⟩⟩
  obtain ⟨caps, prepareConsumer⟩ := consumer.prepare order A₀
  obtain ⟨κ, _, hκ, _, spatial⟩ :=
    hmsosI103SampledTuningWeights_of_scaledRows hRow hExterior hP (lt_min hκTree caps.spatial.property)
  have hκConsumer : κ.val ≤ caps.spatial.val := hκ.trans (min_le_right _ _)
  have hκTree' : κ.val ≤ κTree := hκ.trans (min_le_left _ _)
  obtain ⟨CT, hCTκ, hCT, ordinaryShells⟩ := treeCalc κ hκTree'
  obtain ⟨KT, εdeg, sTwo, C, hsTwo, hC, hKTκ, _, _, two⟩ :=
    i103SelectedTuningTwoHistory_of_S2 hS2 support hSupport κ
  obtain ⟨CR, sRef, rRef, Lref, mRef, dRef, hsRef, hrRef, hLref, hmRef, hdRef, hCR, reference⟩ :=
    hmsosI103SampledTuningReference_of_supportBound support hSupport
  obtain ⟨sTune, hsTune, tune⟩ := hmsosI103SampledBrouwerMembers_of_selectedChartEstimates hBrouwer hC hLref True
  obtain ⟨I₀, M₀, _, sPlanar, _, _, _, hI₀, hM₀, _, hsPlanar, _, _, _, planar⟩ :=
    coefficientRgSampledPhysicalShells_of_supportBound support hSupport
  obtain ⟨G₀, sTaylor, hG₀, hsTaylor, hGTaylor, taylor⟩ :=
    coefficientRgSampledTuningAnnulus_quadraticBound_of_coordinateBounds hI₀ hM₀
  obtain ⟨sFast, hsFast, fast⟩ := hmsosI103SampledFastMultiplier_bound_of_compactWeights Liq
  obtain ⟨m, hm, hBare⟩ := hmsosI103BarePlusMargin_of_compactWeights Liq
  let activity : {u : ℝ // 0 < u} := ⟨1, one_pos⟩
  have hcOne : 1 ≤ activity.val := le_rfl
  obtain ⟨sBulk, ρBulk, hsBulk, _, hBulk⟩ :=
    hmsosCanonicalSampledBulkJointV2_of_sampledMembers_and_endpointReserves
      hexistence hparity support κ.val hSupport κ.property
  let κUV := hmsosSampledOneSourceSpatialCap row exterior pressure
  have hκUV : 0 < κUV := hmsosSampledOneSourceSpatialCap_pos hRow hExterior hP
  obtain ⟨CS, _, sSource, rate, _, _, hsSource, hRate, _, _, source⟩ :=
    hmsosSampledOneSourcePreflight_of_compactGeometry hexistence hparity K hK Wbulk
      support κ.val κUV row exterior pressure hSupport κ.property hκUV hRow hExterior hP
  let bulkDegree := max (max (Real.sqrt 2 * ρBulk) (Real.sqrt 2 * CS.ρ)) (max 2 caps.degree)
  have hBulkDegree : 1 < bulkDegree := (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨R, εframe, sDegree, hεR, hsDegree, hBulkR, _, hCTR, hεdeg, _, hDegreeCap⟩ :=
    hmsosI103SampledCommonDegree_of_calculi CT CT εdeg hBulkDegree activity.property
  have hInvR : εframe.val⁻¹ = R.val := by rw [hεR, inv_inv]
  let exteriorActivity : {u : ℝ // 0 < u} := ⟨max (max 1 CS.ρ) caps.exteriorActivity.val,
    caps.exteriorActivity.property.trans_le (le_max_right _ _)⟩
  obtain ⟨u, hu, chooseGeometry⟩ := geometry exteriorActivity κ (dFirst := min 1 caps.dFirst.val)
    (dOuter := min 1 caps.dOuter.val) (lt_min one_pos caps.dFirst.property) (lt_min one_pos caps.dOuter.property) (cost := 0) le_rfl
  let chartCap := m / (2 * (3 * support + 1))
  have hChartCap : 0 < chartCap := by dsimp [chartCap]; positivity
  let upstream := min (min sTwo sRef) (min sTune (min sTree (min sPlanar sTaylor)))
  let downstream := min (min sBulk sDegree) (min sFast (min u₀ (min chartCap (1 / 4))))
  let receivingCap := min (min sSource caps.scale.val) downstream
  let s : {u : ℝ // 0 < u} := ⟨min u (min upstream receivingCap),
    lt_min hu (lt_min (lt_min (lt_min hsTwo hsRef) (lt_min hsTune (lt_min hsTree (lt_min hsPlanar hsTaylor))))
      (lt_min (lt_min hsSource caps.scale.property)
        (lt_min (lt_min hsBulk hsDegree) (lt_min hsFast (lt_min hu₀ (lt_min hChartCap (by norm_num)))))))⟩
  have hsUp : s.val ≤ upstream := (min_le_right _ _).trans (min_le_left _ _)
  have hsReceive : s.val ≤ receivingCap := (min_le_right _ _).trans (min_le_right _ _)
  have hsDown : s.val ≤ downstream := hsReceive.trans (min_le_right _ _)
  have hsQuarter : s.val ≤ 1 / 4 := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hsOne : s.val ≤ 1 := hsQuarter.trans (by norm_num)
  have hs₀ : s.val ≤ u₀ := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hFastS : s.val ≤ sFast := hsDown.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨S₀, D, hs, hb, _, _, hFirstCaps, hScale, hExtScale, hCostStrong, hPhys, hScaleW,
    hSeparation, hExteriorRow, _⟩ := chooseGeometry s s (min_le_left _ _) (min_le_left _ _)
  obtain ⟨_, mass, env, _, hMass, hEnv, hSum, hBound, hDom⟩ := installRows S₀ hScale.le
  let S := S₀.withFastEnvelope (mul_pos hRow (Real.sqrt_pos.2 S₀.s.property))
    hMass env hEnv hSum hBound (fun w z => (hDom w z).2.1) (fun w z => (hDom w z).2.2)
  have hS : S.s = s := hs
  have hB : S.b = s := hb
  have hSupportS : S.constants.scale = support * S.s.val := hScale
  have hCostSource : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * max 1 CS.ρ) *
      Real.sqrt S.constants.scale ≤ pressure / 32 :=
    (mul_le_mul_of_nonneg_right
      (firstStepFamilyExternalCostConstant_mono S.constants
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      (Real.sqrt_nonneg _)).trans hCostStrong
  have hCost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ pressure / 32 :=
    (mul_le_mul_of_nonneg_right
      (firstStepFamilyExternalCostConstant_mono S.constants
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      (Real.sqrt_nonneg _)).trans hCostSource
  obtain ⟨dev, v, hdev, hv, hchart⟩ := chart S (hS.symm ▸ hs₀) (hB.symm ▸ hs₀)
  obtain ⟨A, _, _, hCutoff⟩ := hmsosI103SampledTuningChart_of_selectedCutoffs S D hPhys dev hdev v hv hchart
  have hMargin (w : W) := hBare w.val.toLiquidHoneycombWeights (hWliq w)
  have hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m := by
    rw [hSupportS, mul_div_cancel_right₀ _ S.s.property.ne', hS, hB]
    have hsc : s.val ≤ chartCap := hsDown.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hsc' := (le_div_iff₀ (by positivity : 0 < 2 * (3 * support + 1))).mp hsc
    have hss := mul_le_of_le_one_left s.property.le hsOne
    have h := mul_le_mul_of_nonneg_left hss (show 0 ≤ 3 * support + 1 by positivity)
    nlinarith only [hsc', h, hm]
  have hπ : S.constants.scale < Real.pi := S.constants.scale_le_half.trans_lt (by linarith only [Real.pi_gt_three])
  obtain ⟨_, _, hFast⟩ := fast S hWliq (hS.symm ▸ hFastS) (hB.symm ▸ hFastS)
  have hRows := A.fastRows_continuous_of_bareMargin_and_multiplierBound hMargin hSmall hπ hFast
  let w₀ := A.weight (q₀, ⟨0, by simpa [physicalChartParameterNorm] using mul_nonneg S.b.property.le S.s.property.le⟩)
  have hEnv' (w : W) : (S.family w).envelope = (S.family w₀).envelope := rfl
  have hSigned := A.signedKernel_continuous_of_commonRows (FH K hK) hexistence hparity hW w₀ hcOne hP
    hPressure hCost hEnv' hSeparation hExteriorRow hRows
  have hRowAt : row * Real.sqrt S.s.val ≤ S.constants.rowExponent := le_rfl
  have hExtAt : exterior * Real.sqrt S.s.val ≤ S.constants.externalExponent := hExtScale.ge
  obtain ⟨a, reserve, hReserve, haEdge, haOne, haPressure, haSpatial⟩ := spatial S.s S.s_le_one
  have hDegreeAt : 4 / εframe.val * Real.sqrt S.s.val ≤ activity.val := by
    rw [hεR, div_inv_eq_mul, hS]
    exact hDegreeCap _ (hsDown.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hEdge : 0 < min row exterior * Real.sqrt S.s.val :=
    mul_pos (lt_min hRow hExterior) (Real.sqrt_pos.2 S.s.property)
  obtain ⟨CdSeed, cdSeed, hCdSeed, hcdSeed, anchor⟩ := hmsosI103SampledAnchoredRate_of_selectedRows (FH K hK)
    hexistence hparity S a activity hP hEdge hReserve hPressure hCost
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans hRowAt)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans hExtAt)
    haEdge haOne haPressure
  have hSupportW (w : W) : firstStepFamilyMovingSupportConstant (S.exactZero w).source ≤ support := by
    apply le_of_mul_le_mul_right _ S.s.property
    have h := S.support_le w
    rw [S.s_eq w, hSupportS] at h
    exact h
  let liftWeight (w : Wbulk.weights) : W :=
    ⟨pressureWeightCoordinates w.val, hExtraW ⟨w.val, w.property, rfl⟩⟩
  have hLiftWeight (w : Wbulk.weights) : (liftWeight w).val.toLiquidHoneycombWeights = w.val := by
    obtain ⟨w, hw⟩ := w
    cases w
    rfl
  let fastNative (w : Wbulk.weights) := (S.exactZero (liftWeight w)).toFast
  let KNative (w : Wbulk.weights) := S.family (liftWeight w)
  have hNativeWeight (w : Wbulk.weights) : (KNative w).weights = w.val :=
    (S.weights_eq (liftWeight w)).trans (hLiftWeight w)
  have hBoundary (w : Wbulk.weights) : 2 * S.constants.scale <
      firstIntegrationBoundaryScale (KNative w).weights := by
    rw [show (KNative w).weights = (liftWeight w).val.toLiquidHoneycombWeights from S.weights_eq (liftWeight w)]
    have hBound : S.constants.scale ≤
        firstIntegrationBoundaryScale (liftWeight w).val.toLiquidHoneycombWeights / 4 :=
      (hSeparation (liftWeight w)).1
    linarith only [hBound, S.constants.scale_pos]
  let ABase := HmsosI103SampledPhysicalChartAt.ofFixedWeights S D hPhys
  have hsTwoS := hS.symm ▸ hsUp.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨rTwo, hrTwo, hTwo⟩ := two S A.physical q₀ hsTwoS hSupportS.le
  obtain ⟨rBase, hrBase, hTwoBase⟩ := two S ABase w₀ hsTwoS hSupportS.le
  have hsRefS := hS.symm ▸ hsUp.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hRef := reference S A.physical hsRefS hSupportS.le
  have hRefBase := reference S ABase hsRefS hSupportS.le
  have hsTreeS := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hOrd := ordinaryShells S A.physical hsTreeS hSupportS.le
  have hOrdBase := ordinaryShells S ABase hsTreeS hSupportS.le
  let rAct := min (min rTwo rBase) rRef
  have hrAct : 0 < rAct := lt_min (lt_min hrTwo hrBase) hrRef
  have hTwo' : HmsosI103SampledPhysicalTwoHistoryAt A.physical KT εdeg rAct C := by
    intro p U hp δ hδ hδK hEnd U' V ε ρ hε hεr hρ
    exact hTwo p U hp δ hδ hδK hEnd ε ρ hε (hεr.trans ((min_le_left _ _).trans (min_le_left _ _))) hρ
  have hTwoBase' : HmsosI103SampledPhysicalTwoHistoryAt ABase KT εdeg rAct C := by
    intro p U hp δ hδ hδK hEnd U' V ε ρ hε hεr hρ
    exact hTwoBase p U hp δ hδ hδK hEnd ε ρ hε (hεr.trans ((min_le_left _ _).trans (min_le_right _ _))) hρ
  have htaylorS : S.s.val ≤ sTaylor := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hTaylorCap : G₀ * S.s.val ≤ 1 / 8 := (mul_le_mul_of_nonneg_left htaylorS hG₀.le).trans hGTaylor
  have hPlanarS : S.s.val ≤ sPlanar := hS.symm ▸ hsUp.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hTaylorNative (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) := by
    let E := (S.exactZero w).toFast
    have he : E.s₀ = S.s := S.s_eq w
    have hb₁ : E.bStar ≤ 1 := (S.b_eq w).trans_le (hB.symm ▸ hsOne)
    have hP := planar w.val.toLiquidHoneycombWeights E (S.chart_eq w) (hSupportW w)
      (he.symm ▸ hPlanarS) y (D w y) (hPhys w y)
    exact taylor w.val.toLiquidHoneycombWeights E (S.chart_eq w) hb₁ (he.symm ▸ htaylorS)
      y (D w y) (hPhys w y) hP.2.1 hP.1
  have hTaylor (p : Q × DressedSourceParameter S.s.val S.b.val)
      (k : ℕ) (ν : Fin 2) (q : ℝ × ℝ) (hq : q ∈ adaptedInfraredMomentumAnnulus (A.cutoff p) k) :
      ‖localDispersion (A.cutoff p).shell ν q - linearDispersion (A.cutoff p).shell ν q‖ ≤
        G₀ * infraredScale (A.cutoff p).shell k ^ 2 := by
    rw [hCutoff p] at hq ⊢
    exact hTaylorNative (A.weight p) (A.parameter p) k ν q hq
  let commonParameter (w : W) (y : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar) :
      DressedSourceParameter S.s.val S.b.val :=
    ⟨y.val, by simpa only [S.s_eq w, S.b_eq w] using y.property⟩
  have hNative := hmsosSampledFixedWeightReadouts_of_seedNorm_and_shellBounds S D hPhys hπ CT CR
    hCT hCR hdRef hmRef
    (fun w y => (hRefBase.2.1 (w, commonParameter w y)).1)
    (fun w y => (hRefBase.2.1 (w, commonParameter w y)).2)
    (fun w y => hRefBase.1 (w, commonParameter w y)) hG₀.le hTaylorCap hTaylorNative
  obtain ⟨rReadBase, hrReadBase, hReadBase⟩ :=
    hmsosI103SampledFixedWeightReadouts_reindex S D hPhys CT hNative
  have hSignedBase := hmsosI103SampledSignedContinuous_fixedWeights (FH K hK) hexistence hparity
    S hcOne hP hPressure hCost
  let F := sampledFirstStep_restrict S hExtraW
  have hConsumerStep : caps.FirstStepGuards A₀ F := by
    refine ⟨hS.symm ▸ hsReceive.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hFirstCaps.trans (min_le_right _ _), S.scale_le.trans (min_le_right _ _),
      hSupportS, hRowAt, hExtAt, ?_⟩
    exact (mul_le_mul_of_nonneg_right
      (firstStepFamilyExternalCostConstant_mono S.constants
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      (Real.sqrt_nonneg _)).trans hCostStrong
  obtain ⟨selectedRate, hSelectedRate, certify⟩ := prepareConsumer F hConsumerStep
  let cdReceive := min (min cdSeed rate) (min caps.rate.val selectedRate)
  have hcdReceive : 0 < cdReceive :=
    lt_min (lt_min hcdSeed hRate) (lt_min caps.rate.property hSelectedRate)
  obtain ⟨MP, _, hMPs, hMPb, _, _, hMPc, hMPκ, hMPε, _, hMPRate, _, hMembers⟩ :=
    tune K hK hQ q₀ A D hPhys 1 packing a activity hcOne εdeg εframe CT CR KT
      (hS.symm ▸ hsUp.trans ((min_le_right _ _).trans (min_le_left _ _))) hCT hCR hεdeg
      (hCTκ.symm ▸ hKTκ) (by rw [hInvR]; exact hCTR) hDegreeAt hReserve hηTree hrAct hCdSeed hcdSeed
      hCdSeed hcdReceive (hCTκ.symm ▸ haSpatial) hMargin hSmall hπ hG₀.le hTaylorCap hTaylor
      (fun w => (hSeparation w).1) hScaleW (fun w => hCost.trans (div_le_div_of_nonneg_right (hPressure w) (by norm_num))) hTwo'
      hRef.1 (fun v l e he heAct => hRef.2.2 v l e he (heAct.trans (min_le_right _ _))) hOrd
      rReadBase hrReadBase (fun _ => hReadBase) hTwoBase'
      (fun v l e he heAct => hRefBase.2.2 v l e he (heAct.trans (min_le_right _ _))) hOrdBase (by
        filter_upwards [hSigned, hSignedBase, anchor] with β hSigned hSignedBase hAnchor
        intro hb ξ hξ split
        exact ⟨hSigned hb ξ hξ split 1 packing, hSignedBase hb ξ hξ split 1 packing, hAnchor hb ξ hξ split 1 packing⟩)
  have hScaleBulk : MP.s₀.val ≤ sBulk := by
    rw [hMPs, hS]
    exact hsDown.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hWeightBulk : κ.val ≤ MP.κ := (hMPκ.trans hCTκ).ge
  have hDegreeBulk : Real.sqrt 2 * ρBulk ≤ MP.ε⁻¹ := by
    rw [hMPε, hInvR]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hBulkR)
  have hDegreeSource : Real.sqrt 2 * CS.ρ ≤ MP.ε⁻¹ := by
    rw [hMPε, hInvR]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hBulkR)
  have hScaleSource : MP.s₀.val ≤ sSource := by
    rw [hMPs, hS]
    exact hsReceive.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨Kflow, Cflow, rflow, _, hFlow⟩ := source S.s fastNative KNative S.s_le_one
    (fun w => S.s_eq (liftWeight w)) hNativeWeight
    (fun w => (S.chart_eq (liftWeight w)).trans (congrArg kasteleynFamilyChart (hLiftWeight w)))
    (fun w => hSupportW (liftWeight w)) hBoundary (fun w => (S.weights_eq (liftWeight w)).symm ▸ hPressure (liftWeight w))
    hRowAt hExtAt hCostSource MP hMPs hScaleSource hWeightBulk hDegreeSource
    (hMPRate.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hNative : SampledBulkNativeOneSourceRows K hK S MP hExtraW CS.κ CS.ρ Kflow Cflow rflow := by
    unfold SampledBulkNativeOneSourceRows
    filter_upwards [hFlow] with β hFlow
    intro hβ ξ hξ w Q _ z L M D O hChart hMember
    have hMu : (sourceFastSetup (fastNative w) z).mu = kasteleynSymbol (KNative w).weights := by
      rw [show (KNative w).weights = (liftWeight w).val.toLiquidHoneycombWeights from S.weights_eq (liftWeight w)]
      funext q
      change (S.exactZero (liftWeight w)).source.chart.D.μ (physicalPlaneToComplex q) = _
      simpa only [S.chart_eq (liftWeight w), kasteleynFamilyChart] using
        kasteleynBareDispersion_plane (liftWeight w).val.toLiquidHoneycombWeights q
    have hProfile (k : ℝ × ℝ) : (KNative w).externalMultiplier z k =
        firstStepFamilyPeriodicExternal (KNative w).weights firstParametersProfile.toFun
          (2 * S.constants.scale) k := by
      rw [show (KNative w).weights = (liftWeight w).val.toLiquidHoneycombWeights from S.weights_eq (liftWeight w)]
      exact S.exterior_eq (liftWeight w) z k
    exact hFlow hβ ξ hξ Q w z (S.covariance_eq (liftWeight w) z) hMu hProfile L M S.sites D O hChart
      ((S.weights_eq (liftWeight w)).symm ▸ hMember)
  have hConsumerMatched : caps.MatchedGuards F MP selectedRate := by
    refine ⟨hMPs, hMPb, congrArg Subtype.val hMPc, (hMPκ.trans hCTκ).le.trans hκConsumer,
      ?_, ?_, hMPRate.trans (min_le_right _ _)⟩
    · rw [hMPε, hInvR]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hBulkR)
    · rw [hMPε, hMPc]
      exact hDegreeAt
  obtain ⟨data, radiusCap, hCommon, βRead, hRead⟩ := certify MP hConsumerMatched
  obtain ⟨B, hMP, hβMin, hRadiusCap, hTaylor, hDisc, hFixedMark, hOneSource, hAt, hNativeSource⟩ :=
    hBulk S MP hMPs hMPb hSupportS.le hScaleBulk hWeightBulk hDegreeBulk
      (max caps.beta βRead) radiusCap hExtraW hNative (hMembers trivial) pressure hP hPressure hCost
  refine ⟨B, hTaylor, ⟨CS.κ, CS.ρ, Kflow, Cflow, rflow, hOneSource⟩, hDisc, hFixedMark,
    _, _, _, F, order, (congrArg CoefficientRgMatchedFlowParameters.s₀ hMP).trans hMPs,
    (congrArg CoefficientRgMatchedFlowParameters.bStar hMP).trans hMPb,
    hAt, data, hMP.symm ▸ hCommon, hNativeSource, ?_⟩
  intro β hlarge hβ ξ hξ w hw
  have h := hRead (fun E => ⟨B.r E, B.r_pos E⟩) hRadiusCap β (hβMin.trans hlarge) hβ ξ (coefficientRgMemSliceParameterRange (FH K hK) hξ β) w hw
  rw [← hMP] at h
  exact h _ (hAt β hlarge hβ ξ hξ w hw).1 (hAt β hlarge hβ ξ hξ w hw).2

end TiltedIsing.Impl.Transfer

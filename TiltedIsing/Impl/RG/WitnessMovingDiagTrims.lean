-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledTrimSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberTrim
public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeTailRate
public import TiltedIsing.Impl.Transfer.LastModeF54SampledEndpointDegree
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
public import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
public import TiltedIsing.Impl.RG.FirstStepFamilyDomination
public import TiltedIsing.Impl.RG.FirstSourcesSizeReserve
public import TiltedIsing.Impl.RG.WitnessMovingDiagSpatialReserve
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
import Mathlib.Tactic

/-! # The signed anchor and the initial trims with spatial reserve on the diagonal slices (port of `...SampledTrimSpatialReserve`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology BigOperators

noncomputable section

/-- Uniform anchored bound for the signed first-integration kernel when
only the exterior cutoff radius varies in the numerical class. Its
spatial exponent and temperature threshold precede the radius and
weight (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingSignedAnchor_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ), 0 < B ∧ 0 < rate ∧ a.val = lastMode_planarSpatialReserve p C ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
        p ≤ freeDimerPressure D.weights → C.scale ≤ Cf.scale →
        Cf.ordinaryMass = C.ordinaryMass → Cf.rowExponent = C.rowExponent →
        Cf.rowMass = C.rowMass → Cf.externalExponent = C.externalExponent →
        Cf.externalMass = C.externalMass →
        firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
          Real.sqrt Cf.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
      anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, hReserve, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_with_spatialReserve_diag F hexistence hparity
      p hp C c.val c.property.le
  refine ⟨⟨a, ha⟩, B, rate, hB, hrate, hReserve, ?_⟩
  filter_upwards [hmark] with β hmark
  intro hβ ξ hξ Q ι Cf D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost member sites L' packing
  let M := matching D.weights
  rw [← lastMode_movingSignedKernel_eq_of_patchChoice Q L L' M packing D member 1 sites]
  refine movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L M D member sites
    ⟨a, ha⟩ c _ ENNReal.ofReal_ne_top ?_
  intro n root
  let site := firstTreeWindowSite sites n
  let colour (j : Fin (2 * n)) := (firstTreeWindowOutput sites n j).1
  have hout : (fun j => (colour j, firstTreeOutputCoordinate site j)) = firstTreeWindowOutput sites n :=
    funext fun j => Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val site i)
      (fun j => (colour j, firstTreeOutputCoordinate site j)) a root
  have hf : (fun i => firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val
        (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a root) = f := by
    funext i
    dsimp only [f, site]
    rw [hout]
  change (∑' i, _) ≤ _
  rw [show (∑' i, firstTreeMarkedPolynomialNorm
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) c.val
        (firstTreeWindowSite sites n) i) (firstTreeWindowOutput sites n) a root) = _ from congrArg tsum hf]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (Real.exp (12 * a * firstSourceTupleSize i)) * f i := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply le_mul_of_one_le_left bot_le
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    _ ≤ _ := hmark hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost member n site
      (sites.injective.comp Fin.val_injective) colour root

set_option backward.isDefEq.respectTransparency false in
/-- The compensated initial trim at a whole exterior cutoff interval.
The degree and spatial reserves and temperature threshold are fixed before
the member. The local compensation is that of the signed first step.
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledInitialTrim_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p C₀ ∧
    ∀ (C : JetFlowConstants), @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ →
      ∀ (lo hi η Cd b : ℝ), 0 < lo → hi ≤ 1 → 0 < η → 0 < Cd → 0 < b → b < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
        p ≤ freeDimerPressure D.weights → C₀.scale ≤ Cf.scale →
        Cf.ordinaryMass = C₀.ordinaryMass → Cf.rowExponent = C₀.rowExponent →
        Cf.rowMass = C₀.rowMass → Cf.externalExponent = C₀.externalExponent →
        Cf.externalMass = C₀.externalMass →
        firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
          Real.sqrt Cf.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (a₁ c₁ radius : {x : ℝ // 0 < x})
        (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a₁ c₁ ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites a₁ c₁ radius P.shell.p hsep hK
      let V := coefficientRgCompensatedInitialInteraction W.toJetKernel s y
      let δ := Cd * Real.exp (-b * Real.rpow β (2 / 5))
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) := by
  obtain ⟨a, B, rate, hB, hrate, hReserve, hanchor⟩ :=
    lastMode_movingSignedAnchor_with_spatialReserve_diag F hexistence hparity p hp C₀ c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C hcalc ε hρε lo hi η Cd b hlo hhi hη hCd _hb hbrate hdegree hmargin
  let K := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (lo ^ 2)⁻¹
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hsmall : ∀ᶠ β : ℝ in atTop,
      K * B * Real.exp (-(rate - b) * Real.rpow β (2 / 5)) < Cd :=
    (firstBulkRate_tendsto_zero (K * B) (rate - b) (sub_pos.mpr hbrate)).eventually (gt_mem_nhds hCd)
  filter_upwards [hanchor, hsmall] with β hanchor hsmall
  intro hβ ξ hξ Q ι Cf D hpD hcutoffFloor hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y s hslo hshi a₁ c₁ radius hsep hK W V δ
  have hs := hlo.trans_le hslo
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hκs : 2 * C.κ * Real.sqrt s + η ≤ a.val := by
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshi)
      (show 0 ≤ 2 * C.κ by positivity [C.κ_pos])
    linarith only [h, hmargin]
  have hdegrees := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshi)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) ε.property.1.le)).trans hdegree
  have hcoeff := lastMode_sampledEndpointNorm_le_of_scaledDegree
    (movingFirstStepSignedKernel Q D L packing 1 sites member)
    P.shell.p ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ η a c (hshi.trans hhi) hη hκs hdegrees
  have hscale : (s ^ 2)⁻¹ ≤ (lo ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hlo.le hslo 2)
  have hfactor : 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹ ≤ K :=
    mul_le_mul_of_nonneg_left hscale (by positivity)
  have hδ : K * (B * Real.exp (-rate * Real.rpow β (2 / 5))) ≤ δ := by
    rw [show -rate * Real.rpow β (2 / 5) =
      -(rate - b) * Real.rpow β (2 / 5) + -b * Real.rpow β (2 / 5) by ring, Real.exp_add]
    change K * (B * (_ * _)) ≤ Cd * _
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall.le (Real.exp_pos _).le
  have hw : conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ W.kernel ≤
      ENNReal.ofReal δ := by
    change conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (movingFirstStepSignedKernel Q D L packing 1 sites member) P.shell.p) ≤ ENNReal.ofReal δ
    rw [coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]
    refine hcoeff.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor)
      (hanchor hβ ξ hξ Q D hpD hcutoffFloor hOrd hRowExp hRowMass hExtExp hExtMass hcost
        member sites L packing)).trans ?_)
    rw [← ENNReal.ofReal_mul hK₀]
    exact ENNReal.ofReal_le_ofReal hδ
  have hfin : W.toJetKernel.FiniteAt C.κ C.ρ s :=
    ((normAt_le_initialMomentNorm W.toJetKernel C.κ C.ρ s hs.le).trans
      ((W.initialMomentNorm_le_endpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ C.ρ hρ.le hρε).trans
        hw)).trans_lt ENNReal.ofReal_lt_top
  exact ⟨hfin, hfin.add (JetKernel.localize_finiteAt P.shell.p C.κ C.ρ s
    (coefficientRgCompensatingJet y)) hs.le,
    lastMode_compensatedInitialTrim_le_of_endpoint C hcalc P W
      (coefficientRgCompensatingJet y) ε δ hρε hfin hw⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both trims at the same compensated member are uniform over the
exterior cutoff interval. The calculus reserves and temperature threshold
precede the physical radius and member (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMemberInitialTrims_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p Cf ∧
    ∀ (C Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = C.κ →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (lo hi η : ℝ),
        0 < lo → hi ≤ 1 → 0 < η → MP.cd < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁),
        p ≤ freeDimerPressure D.weights → Cf.scale ≤ C₁.scale →
        C₁.ordinaryMass = Cf.ordinaryMass → C₁.rowExponent = Cf.rowExponent →
        C₁.rowMass = Cf.rowMass → C₁.externalExponent = Cf.externalExponent →
        C₁.externalMass = Cf.externalMass →
        firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * c.val) *
          Real.sqrt C₁.scale ≤ p / 32 →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (hsep : ∀ ν ν', ν ≠ ν' →
        2 * MP.r.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member)
          MP.a MP.c ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites
        MP.a MP.c MP.r P.shell.p hsep hK
      ∀ (V : JetKernel P.shell.p), V = coefficientRgCompensatedInitialInteraction W.toJetKernel s y →
      let δ := coefficientRgMovingScale MP.Cd MP.cd β
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
          ENNReal.ofReal (3 * Cvac.cS * δ) := by
  obtain ⟨a, rate, hrate, hReserve, htrim⟩ :=
    lastMode_sampledInitialTrim_with_spatialReserve_diag F hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin
  have hmarginVac : 2 * Cvac.κ * Real.sqrt hi + η ≤ a.val := by rwa [hκ]
  filter_upwards [htrim C hC ε hρε lo hi η MP.Cd MP.cd
      hlo hhi hη MP.Cd_pos MP.cd_pos hrate' hdegree hmargin,
    htrim Cvac hCvac ε hρvac lo hi η MP.Cd MP.cd
      hlo hhi hη MP.Cd_pos MP.cd_pos hrate' hdegree hmarginVac] with β htrim htrimVac
  intro hβ ξ hξ Q ι C₁ D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y s hslo hshi hsep hK W V hV δ
  have h := htrim hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y hslo hshi MP.a MP.c MP.r hsep hK
  have hv := htrimVac hβ ξ hξ Q D hpD hscale hOrd hRowExp hRowMass hExtExp hExtMass hcost
    member sites L packing P y hslo hshi MP.a MP.c MP.r hsep hK
  subst V
  exact ⟨h.1, h.2.1, h.2.2, hv.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Both input trims use the same first-step data, packing, exact
compensation and moving scale of the common matched-flow parameter
record. The temperature threshold precedes the physical member
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMemberInitialTrims_with_spatialReserve_atCutoff_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x})
    (hcost : firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
      Real.sqrt Cf.scale ≤ p / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧ a.val = lastMode_planarSpatialReserve p Cf ∧
    ∀ (C Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = C.κ →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (lo hi η : ℝ),
        0 < lo → hi ≤ 1 → 0 < η → MP.cd < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι Cf), p ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
        (P : AdaptedInfraredCutoffData) (y : PhysicalChartParameter),
      let s := infraredScale P.shell 0
      lo ≤ s → s ≤ hi →
      ∀ (hsep : ∀ ν ν', ν ≠ ν' →
        2 * MP.r.val < momentumTorusDistance (P.shell.p ν) (P.shell.p ν'))
        (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member)
          MP.a MP.c ≠ ⊤),
      let W := movingFirstStepPhysicalInteraction Q L packing D member sites
        MP.a MP.c MP.r P.shell.p hsep hK
      ∀ (V : JetKernel P.shell.p), V = coefficientRgCompensatedInitialInteraction W.toJetKernel s y →
      let δ := coefficientRgMovingScale MP.Cd MP.cd β
      W.toJetKernel.FiniteAt C.κ C.ρ s ∧ V.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt C.κ C.ρ s ≤
          ENNReal.ofReal (3 * C.cS * δ) ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
          ENNReal.ofReal (3 * Cvac.cS * δ) := by
  obtain ⟨a, rate, hrate, hReserve, h⟩ :=
    lastMode_sampledMemberInitialTrims_with_spatialReserve_diag F hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, hReserve, ?_⟩
  intro C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin
  filter_upwards [h C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin]
    with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hcost

end

end TiltedIsing.Impl.RG.Weak51


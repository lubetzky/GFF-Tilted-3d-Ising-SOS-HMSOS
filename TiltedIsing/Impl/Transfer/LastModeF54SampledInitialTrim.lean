-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarReserve
import TiltedIsing.Impl.Transfer.LastModeF54SampledEndpointDegree
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
import Mathlib.Tactic

/-! # Uniform initial trim for the compensated sampled interaction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped Classical ENNReal Topology

/-- Uniform anchored bound for the signed first-integration kernel when
only the exterior cutoff radius varies in the numerical class. Its
spatial exponent and temperature threshold precede the radius and
weight (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingSignedAnchor_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ), 0 < B ∧ 0 < rate ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
  obtain ⟨L, matching, a, B, rate, ha, hB, hrate, hmark⟩ :=
    lastMode_movingPlanarMarked_sizeMoment_uniform_of_cutoffFloor A hexistence hparity
      p hp C c.val c.property.le
  refine ⟨⟨a, ha⟩, B, rate, hB, hrate, ?_⟩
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

/-- The uniform planar size moment bounds the actual signed moving endpoint
at any packing. The spatial rate and temperature threshold are common to
all first-step data above the pressure floor (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingSignedAnchor_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x})
    (hcost : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) *
      Real.sqrt C.scale ≤ p / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (B rate : ℝ), 0 < B ∧ 0 < rate ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C), p ≤ freeDimerPressure D.weights →
      ∀ (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
      anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≤
        ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5))) := by
  obtain ⟨a, B, rate, hB, hrate, h⟩ :=
    lastMode_movingSignedAnchor_uniform_of_cutoffFloor A hexistence hparity p hp C c
  refine ⟨a, B, rate, hB, hrate, ?_⟩
  filter_upwards [h] with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hcost

set_option backward.isDefEq.respectTransparency false in
/-- The compensated initial trim at a whole exterior cutoff interval.
The degree and spatial reserves and temperature threshold are fixed before
the member. The local compensation is that of the signed first step.
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledInitialTrim_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (C₀ : FirstStepFamilyConstants) (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧
    ∀ (C : JetFlowConstants), @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ →
      ∀ (lo hi η Cd b : ℝ), 0 < lo → hi ≤ 1 → 0 < η → 0 < Cd → 0 < b → b < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
  obtain ⟨a, B, rate, hB, hrate, hanchor⟩ :=
    lastMode_movingSignedAnchor_uniform_of_cutoffFloor A hexistence hparity p hp C₀ c
  refine ⟨a, rate, hrate, ?_⟩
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
/-- Fix the degree, spatial margin, and physical scale interval before
temperature. The actual compensated seed has the trim bound in each
calculus whose degree norm fits that margin. The localized correction is
the same as in the finite signed seed, and its trim vanishes
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledInitialTrim_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x})
    (hcost : firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
      Real.sqrt Cf.scale ≤ p / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧
    ∀ (C : JetFlowConstants), @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C →
      ∀ (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ →
      ∀ (lo hi η Cd b : ℝ), 0 < lo → hi ≤ 1 → 0 < η → 0 < Cd → 0 < b → b < rate →
        4 / ε.val * Real.sqrt hi ≤ c.val →
        2 * C.κ * Real.sqrt hi + η ≤ a.val →
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι Cf), p ≤ freeDimerPressure D.weights →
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
  obtain ⟨a, rate, hrate, h⟩ :=
    lastMode_sampledInitialTrim_uniform_of_cutoffFloor A hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, ?_⟩
  intro C hcalc ε hρε lo hi η Cd b hlo hhi hη hCd hb hbrate hdegree hmargin
  filter_upwards [h C hcalc ε hρε lo hi η Cd b hlo hhi hη hCd hb hbrate hdegree hmargin] with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hcost

end TiltedIsing.Impl.Transfer

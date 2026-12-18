-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledInitialTrim
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren

/-! # Both initial trim weights at one compensated sampled member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- Both trims at the same compensated member are uniform over the
exterior cutoff interval. The calculus reserves and temperature threshold
precede the physical radius and member (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_sampledMemberInitialTrims_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x}) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧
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
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
  obtain ⟨a, rate, hrate, htrim⟩ :=
    lastMode_sampledInitialTrim_uniform_of_cutoffFloor A hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, ?_⟩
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
theorem lastMode_sampledMemberInitialTrims_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (A : RGAdmissible Ξ) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput)
    (p : ℝ) (hp : 0 < p) (Cf : FirstStepFamilyConstants)
    (c : {x : ℝ // 0 < x})
    (hcost : firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
      Real.sqrt Cf.scale ≤ p / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧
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
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
  obtain ⟨a, rate, hrate, h⟩ :=
    lastMode_sampledMemberInitialTrims_uniform_of_cutoffFloor A hexistence hparity p hp Cf c
  refine ⟨a, rate, hrate, ?_⟩
  intro C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin
  filter_upwards [h C Cvac hC hCvac hκ ε hρε hρvac MP lo hi η hlo hhi hη hrate' hdegree hmargin]
    with β h
  intro hβ ξ hξ Q ι D hpD
  exact h hβ ξ hξ Q D hpD le_rfl rfl rfl rfl rfl rfl hcost

end TiltedIsing.Impl.Transfer

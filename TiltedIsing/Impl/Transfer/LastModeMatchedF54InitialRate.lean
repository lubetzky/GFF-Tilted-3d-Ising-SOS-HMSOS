-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMatchedIndexedInitial
public import TiltedIsing.Impl.Transfer.LastModeMatchedOuterCompensation
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkNorm
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration

/-! # Initialization of the matched interaction on the active slice -/

public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Dimers
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- The estimate uses the quantitative anchored reserves of the signed
kernel. The reconstruction of the actual matched input may have used
different weights to prove moment summability. Its values and endpoint
norm are evaluated directly on that input (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem LastModeMatchedDispersion.f54InitialBudget_of_sourceTie_and_endpoint
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (hsetup : M.physical = sourceFastSetup F z)
    {ι : Type*} {Cf : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι Cf) (member : ι)
    (L : ℕ+) (packing : PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (a₀ c₀ radius : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
      momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
    (hK₀ : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member)
      a₀ c₀ ≠ ⊤)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (ε : ConditionalRGDegreeParameter) (hρε : C.ρ ≤ ε.val⁻¹) (q : ℝ) :
    let s := infraredScale M.infrared.shell 0
    let W := movingFirstStepPhysicalInteraction Q L packing D member sites a₀ c₀ radius
      M.infrared.shell.p hp hK₀
    M.bulk.InitialFromCompensated W.toJetKernel F.s₀.val z.val →
    conditionalRGInfraredEndpointNorm ε
      ⟨s, div_pos M.infrared.shell.dStar.property (by positivity)⟩ ⟨C.κ, C.κ_pos⟩
      (initialEndpoint_fermiKernel (movingFirstStepSignedKernel Q D L packing 1 sites member)
        M.infrared.shell.p) ≤ ENNReal.ofReal q →
    W.toJetKernel.FiniteAt C.κ C.ρ s ∧ M.bulk.initialInteraction.FiniteAt C.κ C.ρ s ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ M.bulk.initialInteraction M.infrared.shell 0).normAt
      C.κ C.ρ s ≤ ENNReal.ofReal (3 * C.cS * q) := by
  intro s W htie hbudget
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hW : conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ W.kernel ≤
      ENNReal.ofReal q := by
    change conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (movingFirstStepSignedKernel Q D L packing 1 sites member) M.infrared.shell.p) ≤ ENNReal.ofReal q
    rwa [coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]
  have hfin : W.toJetKernel.FiniteAt C.κ C.ρ s :=
    ((normAt_le_initialMomentNorm W.toJetKernel C.κ C.ρ s hs.le).trans
      ((W.initialMomentNorm_le_endpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ C.ρ hρ.le hρε).trans
        hW)).trans_lt ENNReal.ofReal_lt_top
  have heq := M.initialInteraction_eq_outerCompensation_of_sourceTie F z hsetup W.toJetKernel htie
  have hlocal := JetKernel.localize_finiteAt M.infrared.shell.p C.κ C.ρ s
    (coefficientRgCompensatingJet M.physical.y)
  refine ⟨hfin, heq.symm ▸ hfin.add hlocal hs.le, ?_⟩
  rw [heq]
  exact lastMode_compensatedInitialTrim_le_of_endpoint C hcalc M.infrared W
    (coefficientRgCompensatingJet M.physical.y) ε q hρε hfin hW

set_option backward.isDefEq.respectTransparency false in
/-- For a fixed moving cutoff family, the quantitative input bound works on
every active coefficient slice and every member of that family. The 
radii can be chosen after the spatial reserve and before temperature. A
positive decay exponent strictly below the rooted rate absorbs the
conversion constant from the anchored norm (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_f54InitialRate_of_indexedMargin
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (A : TemperatureIndexedFamily Ξ) (F : DressedDispersionSourceFastFamily)
    {Cf : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) Cf)
    (c : {x : ℝ // 0 < x}) (hs₁ : F.s₀.val ≤ 1)
    (hsmall : firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * c.val) *
      Real.sqrt Cf.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (a : {x : ℝ // 0 < x}) (rate : ℝ), 0 < rate ∧
      ∀ (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
      (ε : ConditionalRGDegreeParameter), C.ρ ≤ ε.val⁻¹ → 4 / ε.val ≤ c.val →
      ∀ η > 0, 2 * C.κ * Real.sqrt F.s₀.val + η ≤ a.val →
      ∀ Cd > 0, ∀ b > 0, b < rate →
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (A.slice β).betaRange)
        (ξ : Ξ) (hξ : ξ ∈ (A.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (A.slice β) β hβ ξ hξ)
        (z : DressedSourceParameter F.s₀.val F.bStar)
        (L : ℕ+) (packing : PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
        {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
        (M : LastModeMatchedDispersion β w Dk δ),
        M.physical = sourceFastSetup F z →
        ∀ (a₀ c₀ radius : {x : ℝ // 0 < x})
        (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
          momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
        (hK₀ : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites z) a₀ c₀ ≠ ⊤),
        let W := movingFirstStepPhysicalInteraction Q L packing D z sites a₀ c₀ radius
          M.infrared.shell.p hp hK₀
        M.bulk.InitialFromCompensated W.toJetKernel F.s₀.val z.val →
        let s := infraredScale M.infrared.shell 0
        let d := Cd * Real.exp (-b * Real.rpow β (2 / 5))
        W.toJetKernel.FiniteAt C.κ C.ρ s ∧ M.bulk.initialInteraction.FiniteAt C.κ C.ρ s ∧
        (@JetKernel.trim lastMode_commonF54SamplingKernel _ M.bulk.initialInteraction M.infrared.shell 0).normAt
          C.κ C.ρ s ≤ ENNReal.ofReal (3 * C.cS * d) := by
  obtain ⟨a, B, rate, hB, hr, hbound⟩ :=
    lastMode_movingSignedAnchor_of_indexedMargin hexistence hparity D A c hsmall
  refine ⟨a, rate, hr, ?_⟩
  intro C hcalc ε hρε hc η hη hmargin Cd hCd b _hb hbr
  let K := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (F.s₀.val ^ 2)⁻¹
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsmall' : ∀ᶠ β : ℝ in atTop,
      K * B * Real.exp (-(rate - b) * Real.rpow β (2 / 5)) < Cd :=
    (firstBulkRate_tendsto_zero (K * B) (rate - b) (sub_pos.mpr hbr)).eventually (gt_mem_nhds hCd)
  filter_upwards [hbound, hsmall'] with β hbound hsmall'
  intro hβ ξ hξ Q z L packing sites w Dk δ M hsetup a₀ c₀ radius hp hK₀ W htie s d
  have hscale : s = F.s₀.val := by
    change infraredScale M.infrared.shell 0 = F.s₀.val
    rw [M.outer_scale_eq, hsetup]
    rfl
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hε := initialEndpoint_norm_le (movingFirstStepSignedKernel Q D L packing 1 sites z)
    M.infrared.shell.p ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ η a c
    (by simpa only [hscale] using hs₁) hη (by simpa only [hscale] using hmargin) hc
  have hb := hbound hβ ξ hξ Q z sites L packing
  have hd : K * (B * Real.exp (-rate * Real.rpow β (2 / 5))) ≤ d := by
    have he : -rate * Real.rpow β (2 / 5) =
        -(rate - b) * Real.rpow β (2 / 5) + -b * Real.rpow β (2 / 5) := by ring
    dsimp only [d]
    rw [he, Real.exp_add, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall'.le (Real.exp_pos _).le
  refine M.f54InitialBudget_of_sourceTie_and_endpoint Q F z hsetup D z L packing sites a₀ c₀ radius
    hp hK₀ C hcalc ε hρε d htie ?_
  apply hε.trans
  change ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹) *
    anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites z) a c ≤ ENNReal.ofReal d
  rw [hscale]
  exact (mul_le_mul_right hb (ENNReal.ofReal K)).trans
    ((ENNReal.ofReal_mul hK).symm.le.trans (ENNReal.ofReal_le_ofReal hd))

end TiltedIsing.Impl.Transfer

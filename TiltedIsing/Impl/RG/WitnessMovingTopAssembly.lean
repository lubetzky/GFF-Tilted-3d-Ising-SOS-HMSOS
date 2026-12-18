-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingTop
public import TiltedIsing.Impl.RG.WitnessMovingTopMembers
import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
import TiltedIsing.Impl.Transfer.HmsosWitnessTailVacuumDegree
import Mathlib.Tactic

/-! # The top assembly (conditional on `Packet6MatchedMembersOnSlopes`), see `WitnessMovingTop` -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

/-- A compact set of normalized liquid weights is a compact liquid weight set, with its inclusion. -/
theorem packet6_compactLiq (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ (Liq : CoefficientRgCompactLiquidWeightSet) (i : K → Liq.weights),
      ∀ w : K, (i w).val = w.val.toLiquidHoneycombWeights := by
  have hcont : Continuous (fun w : NormalizedLiquidWeight =>
      coefficientRgLiquidWeightCoordinates w.toLiquidHoneycombWeights) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_fst.comp continuous_subtype_val :
        Continuous fun w : NormalizedLiquidWeight => w.val.1)
    · exact (continuous_fst.comp (continuous_snd.comp continuous_subtype_val) :
        Continuous fun w : NormalizedLiquidWeight => w.val.2.1)
    · exact (continuous_snd.comp (continuous_snd.comp continuous_subtype_val) :
        Continuous fun w : NormalizedLiquidWeight => w.val.2.2)
  refine ⟨⟨(fun w : NormalizedLiquidWeight => w.toLiquidHoneycombWeights) '' K, ?_⟩,
    fun w => ⟨w.val.toLiquidHoneycombWeights, w.val, w.property, rfl⟩, fun w => rfl⟩
  rw [Set.image_image]
  exact hK.image hcont

set_option backward.isDefEq.respectTransparency false in
/-- PROVEN UNDER FURTHER ASSUMPTIONS (the hypothesis `hMatch`, the matching hypothesis for every small first step). -/
theorem packet6_movingCardsAtWitnessDiag_of_matchedMembers
    [LinearOrder FieldOccurrence] (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hMatch : ∃ ε : ConditionalRGDegreeParameter, ∃ u : ℝ, 0 < u ∧
      ∀ {cap extExponent extBound : ℝ}
        (S : HmsosSampledNormalizationFirstStep K cap extExponent extBound),
        S.s.val ≤ u → S.b.val ≤ u →
        Packet6MatchedMembersOnSlopes F K S ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩) :
    Packet6MovingCardsAtWitnessOnSlopesDiag F m K := by
  obtain ⟨ε, u₀, hu₀, hmatch⟩ := hMatch
  let activity : {x : ℝ // 0 < x} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
  have hc : 0 < activity.val := activity.property
  obtain ⟨Liq, i, hi⟩ := packet6_compactLiq K hK
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let H := max 1 F.D.shapeConstant
  have hH : 0 < H := lt_max_of_lt_left one_pos
  obtain ⟨extExponent, extBound, support, extLower, hExt, hSupport, hExtLower, prepare⟩ :=
    hmsosI103SampledFirstStep_of_compactCutoffs F.D Liq i hi ε (ρ := 0) le_rfl
      (inv_pos.mpr ε.property.1).le hexistence hparity sites
  obtain ⟨dCommon, p, extRate, hdCommon, hp, hExtRate, seedAll⟩ :=
    packet6MovingMarkedSeedOn_of_diagonalLeaves_maxShape F.D hexistence hparity K hK activity
      extExponent extBound hExt m
  obtain ⟨η, hη, scaled⟩ := packet6_scaledFirstStep K hK support hSupport
  obtain ⟨capW, hcapW, κ₀, hκ₀, hshared⟩ :=
    packet6_cardAndWitness_sharedExponent_of_localizedSeed_plus F m K hK hexistence hparity
      activity.val hc support η hSupport hη
  obtain ⟨capCut, hcapCut, hcutEq⟩ :=
    generalFamilyPressureCutoff_eq_capped_of_smallRadius K hK activity.val hc
  let κBudget : ℝ := min (min (η / 16) (extLower / 16))
    (min (min (extRate * Real.sqrt support / 4) (1 / 16)) (p / 384))
  have hκBudget : 0 < κBudget := by
    have := Real.sqrt_pos.2 hSupport
    positivity
  let κCap : ℝ := min κ₀ κBudget
  have hκCap : 0 < κCap := lt_min hκ₀ hκBudget
  obtain ⟨I, lo, cPlanar, ηf, scaleCap, C, Cvac, hI, hlo, hPlanar, hηf, hScaleCap, hκC, hGram,
    hκVac, hDegree, hCalc, hCalcVac, hReserve, shells⟩ :=
    hmsosI103SampledShellBudget_of_supportBound support H κCap (4 / ε.val) hSupport hH hκCap
      (div_pos (by norm_num) ε.property.1)
  let B : LastModeSampledFrameCalculus H :=
    ⟨lo, I, cPlanar, ηf, C, Cvac, hlo, hI, hPlanar, hηf, hCalc, hCalcVac, hκVac, hDegree, hGram⟩
  have hBκ : B.flow.κ ≤ κ₀ := hκC.trans (min_le_left _ _)
  have hBκBudget : B.flow.κ ≤ κBudget := hκC.trans (min_le_right _ _)
  obtain ⟨B', hloB, hκB', hcΓ, hsup, hB'⟩ := hshared B hBκ
  refine ⟨activity.val, hc, fun cap hcap => ?_⟩
  let dOuter := min cap (min capW capCut)
  have hdOuter : 0 < dOuter := lt_min hcap (lt_min hcapW hcapCut)
  obtain ⟨uc, huc, select⟩ :=
    prepare (dFirst := dCommon) (dOuter := dOuter) (cost := 0) hdCommon hdOuter le_rfl
  have hρv : 0 < B'.vacuum.ρ := zero_lt_one.trans_le B'.vacuum.rho_ge_one
  let reserveS : ℝ := (activity.val / (4 * B'.vacuum.ρ)) ^ 2
  have hreserveS : 0 < reserveS := by positivity
  let sPos : {x : ℝ // 0 < x} := ⟨min uc (min scaleCap (min u₀ reserveS)),
    lt_min huc (lt_min hScaleCap (lt_min hu₀ hreserveS))⟩
  have hsu : sPos.val ≤ uc := min_le_left _ _
  have hsCap : sPos.val ≤ scaleCap := (min_le_right _ _).trans (min_le_left _ _)
  have hsU : sPos.val ≤ u₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsRes : sPos.val ≤ reserveS :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨S₀, _, _, _, _, hs₀, hb₀, hsites₀, hFirst, hScale₀, hExtScale₀, _, _, _⟩ :=
    select sPos sPos hsu hsu
  have hscale₀ : S₀.constants.scale ≤ support * S₀.s.val := by rw [hs₀]; exact hScale₀.le
  obtain ⟨S, hSs, hSb, hSsites, hSscale, hSext, hSrow, Cfast, Mrow, hCfast, hMrow, hfast, hrow⟩ :=
    scaled S₀ hscale₀
  have hS_s : S.s = sPos := hSs.trans hs₀
  have hS_b : S.b = sPos := hSb.trans hb₀
  have hS_scale : S.constants.scale = support * S.s.val := by rw [hSscale, hScale₀, hS_s]
  have hS_ext : S.constants.externalExponent = extLower * Real.sqrt S.s.val := by
    rw [hSext, hExtScale₀, hS_s]
  have hS_row : S.constants.rowExponent = η * Real.sqrt S.s.val := by rw [hSrow, hSs]
  have hrow' : ∀ (w : K) z, Summable (fun x => firstIntegrationSpatialWeight
        (η * Real.sqrt S.s.val) x *
        ‖dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm (η * Real.sqrt S.s.val)
        (dressedSourceFastSpatialMatrixElement (S.exactZero w).toFast z) ≤ Mrow := by
    intro w z
    rw [hSs]
    exact hrow w z
  have hSsU : S.s.val ≤ u₀ := by rw [hS_s]; exact hsU
  have hSbU : S.b.val ≤ u₀ := by rw [hS_b]; exact hsU
  have hscaleE : ∀ w, (S.exactZero w).s₀.val = S.s.val := fun w => congrArg Subtype.val (S.s_eq w)
  have hd : 0 < S.constants.scale := S.constants.scale_pos
  have hdOuter' : S.constants.scale ≤ dOuter := S.scale_le
  have hdcap : S.constants.scale ≤ cap := hdOuter'.trans (min_le_left _ _)
  have hdW : S.constants.scale ≤ capW := hdOuter'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdCut : S.constants.scale ≤ capCut :=
    hdOuter'.trans ((min_le_right _ _).trans (min_le_right _ _))
  let E := S.exactZero
  let cut : K → TorusFirstStepCutoff := fun w =>
    generalFamilyPressureCutoff activity.val S.constants.scale hc hd w.val.toLiquidHoneycombWeights
  have hcut' : ∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = S.constants.scale := by
    intro w
    obtain ⟨heq, hrad⟩ := hcutEq w S.constants.scale hd hdCut
    obtain ⟨h1, h2, -⟩ :=
      witnessFirstStepCappedCutoff_spec w.val.toLiquidHoneycombWeights S.constants.scale hd
    have heq' : cut w = witnessFirstStepCappedCutoff w.val.toLiquidHoneycombWeights
        S.constants.scale hd := heq
    refine ⟨?_, ?_, hrad⟩
    · rw [heq']; exact h1
    · rw [heq']; exact h2
  have hCommon : S.constants.scale ≤ dCommon := by rw [hSscale]; exact hFirst
  obtain ⟨trimRate, κSeed, hTrimRate, hκSeed, hbudget, hseed⟩ :=
    seedAll E S.s hscaleE S.chart_eq cut S.constants hcut' S.externalExponent_le S.externalMass_le
      Cfast (η * Real.sqrt S.s.val) Mrow hCfast (mul_pos hη (Real.sqrt_pos.2 S.s.property)) hMrow
      hfast hrow' S.sites hCommon S.support_le
  obtain ⟨MP, hMPs, hMPb, hMPc, hMPcd, hreal⟩ :=
    packet6_realizedMembers_of_matchedMembers F K S activity (hmatch S hSsU hSbU) trimRate hTrimRate
  have hs1 : S.s.val ≤ 1 := S.s_le_one
  have hκspatial : B'.flow.κ ≤ κSeed :=
    hbudget _ (packet6_spatialBudget_of_scaledStep S.constants p extRate η extLower support S.s.val
      B'.flow.κ S.s.property hs1 B'.flow.κ_pos.le hSupport.le hS_row hS_ext hS_scale
      (by rw [hκB']; exact hBκBudget))
  have hdegS : 4 * B'.vacuum.ρ * Real.sqrt S.s.val ≤ activity.val := by
    have h1 : Real.sqrt S.s.val ≤ activity.val / (4 * B'.vacuum.ρ) := by
      calc Real.sqrt S.s.val ≤ Real.sqrt reserveS := Real.sqrt_le_sqrt (by rw [hS_s]; exact hsRes)
        _ = activity.val / (4 * B'.vacuum.ρ) := Real.sqrt_sq (by positivity)
    calc 4 * B'.vacuum.ρ * Real.sqrt S.s.val
        ≤ 4 * B'.vacuum.ρ * (activity.val / (4 * B'.vacuum.ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = activity.val := by field_simp
  have hρv1 : 1 < B'.vacuum.ρ := by linarith [B'.degree_le, B'.flow.rho_ge_one]
  let ε' : ConditionalRGDegreeParameter :=
    ⟨B'.vacuum.ρ⁻¹, inv_pos.mpr hρv, inv_lt_one_of_one_lt₀ hρv1⟩
  have hρε' : B'.vacuum.ρ ≤ ε'.val⁻¹ := by
    change B'.vacuum.ρ ≤ (B'.vacuum.ρ⁻¹)⁻¹
    rw [inv_inv]
  have hdeg4 : 4 / ε'.val * Real.sqrt S.s.val ≤ MP.c.val := by
    rw [hMPc]
    change 4 / B'.vacuum.ρ⁻¹ * Real.sqrt S.s.val ≤ activity.val
    rw [div_inv_eq_mul]
    exact hdegS
  obtain ⟨uvRate, amplitude, hRate, hAmp, hSeedFinal⟩ :=
    hseed B' hκspatial MP hMPc ε' hρε' hdeg4 hs1 hMPcd S.family S.weights_eq S.covariance_eq
      S.exterior_eq
  have hSupB : B.Supports E S.s :=
    B.supports_of_physicalShells E S.s hscaleE S.chart_eq (fun w y D hD => by
      have hB1 : firstStepFamilyMovingSupportConstant (S.exactZero w).source ≤ support := by
        have h := S.support_le w
        rw [hscaleE w, hS_scale] at h
        exact le_of_mul_le_mul_right h S.s.property
      have hB2 : (S.exactZero w).s₀.val ≤ scaleCap := by rw [hscaleE w, hS_s]; exact hsCap
      exact (shells w.val.toLiquidHoneycombWeights (S.exactZero w).toFast (S.chart_eq w) hB1 hB2).2
        y D hD)
  have hB'sup : B'.Supports E S.s := hsup E S.s hSupB
  let Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop :=
    fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M
  have hbE : ∀ w, 0 ≤ (E w).bStar := fun w => by rw [S.b_eq w]; exact S.b.property.le
  obtain ⟨z, Dsp, Δ, hDsp, hsel⟩ := packet6_top_members F K E hbE Ready B.flow hreal
  have hsupE : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * S.s.val ≤
      S.constants.scale := fun w => by
    have h := S.support_le w
    rwa [hscaleE w] at h
  have hγd : support * S.s.val ≤ S.constants.scale := hS_scale.ge
  have hdeg2 : 2 * (B'.flow.ρ * Real.sqrt S.s.val) ≤ activity.val := by
    have h1 : B'.flow.ρ ≤ B'.vacuum.ρ := by linarith [B'.degree_le, B'.flow.rho_ge_one]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg S.s.val)
    linarith [hdegS, h2]
  obtain ⟨a, Cc, rate, ha, hCc, hrate, hcard, hwit⟩ :=
    hB' S.constants.scale hd hdW S.s E hs1 hγd hscaleE S.chart_eq hsupE Mrow hMrow hrow' hSupB hdeg2
      MP uvRate amplitude 1 hRate hAmp zero_le_one Ready hSeedFinal z Δ hsel
  have hDle : ∀ β, β ∈ (F.D.slice β).betaRange → (F.D.slice β).shapeConstant ≤ H :=
    fun β hβ => (F.D.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hshape : ∀ β, β ∈ (F.D.slice β).betaRange → ∀ T ∈ (F.D.slice β).tori,
      rgTorusShapeNorm T ≤ H := fun β hβ T hT => ((F.D.slice β).bounded_shape T hT).trans (hDle β hβ)
  obtain ⟨cl, cu, hcl, hcu, hnorm⟩ :=
    packet6MovingCanonicalNormalizationOn_of_framedSeedOn F.D.slice H hH hDle hshape
      (fun T => ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) K hK E S.s
      hscaleE S.chart_eq
      (fun β hβ T hT hT' w => by
        obtain ⟨n, Θ₁, Θ₂, hL⟩ := hT'
        exact rgFourCharacterReconstruction_of_diagonal hparity n Θ₁ Θ₂ hL
          w.val.toLiquidHoneycombWeights)
      B' hB'sup cut MP uvRate amplitude 1 hRate hAmp zero_le_one Ready hSeedFinal
  obtain ⟨c₂, hc₂, hP1⟩ := packet6_top_normalization F K E Ready B.flow B'.flow hcΓ z Dsp Δ hDsp
    hsel (fun T => ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) cl cu hcl
    hnorm
  exact ⟨S.constants.scale, hd, hdcap, S.s, fun w => (E w).toFast, z, Dsp, Δ, S.chart_eq,
    fun w => S.s_eq w, hsupE, hDsp, ⟨c₂, hc₂, hP1⟩, a, Cc, rate, ha, hCc, hrate, hcard, hwit⟩

end

end TiltedIsing.Impl.RG.Weak51


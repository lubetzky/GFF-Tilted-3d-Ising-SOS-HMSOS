-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3Localized
public import TiltedIsing.Impl.RG.WitnessMovingC3MarkedSeed
import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedUniformC3
import TiltedIsing.Impl.Transfer.LastModeF54SampledPhysicalShellsC3
import TiltedIsing.Impl.RG.WitnessMovingTopAssembly
import TiltedIsing.Impl.RG.WitnessMovingTopMembers
public import TiltedIsing.External.GMT17Proposition10
import Mathlib.Tactic

/-! # Moving diagonal witness statements from the C.3 inputs -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

local instance packet6WitnessMovingC3TopOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Pay the spatial reserves using the lower bounds on the selected row
and exterior exponents. -/
theorem packet6_spatialBudget_of_scaledStepC3
    (Cf : FirstStepFamilyConstants) (p extRate η extLower support s κ : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hκ0 : 0 ≤ κ) (hsupport : 0 ≤ support)
    (hrowE : η * Real.sqrt s ≤ Cf.rowExponent) (hextE : extLower * Real.sqrt s ≤ Cf.externalExponent)
    (hscale : Cf.scale = support * s)
    (hκ : κ ≤ min (min (η / 16) (extLower / 16))
      (min (min (extRate * Real.sqrt support / 4) (1 / 16)) (p / 384))) :
    LastModeSampledSpatialBudget Cf p extRate (η * Real.sqrt s) s κ := by
  have hu : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hu1 : Real.sqrt s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs1
  have h1 : κ ≤ η / 16 := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : κ ≤ extLower / 16 := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : κ ≤ extRate * Real.sqrt support / 4 :=
    hκ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 : κ ≤ 1 / 16 :=
    hκ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h5 : κ ≤ p / 384 := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hs1, hκ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hrowE, mul_le_mul_of_nonneg_right h1 hu]
  · nlinarith only [hextE, mul_le_mul_of_nonneg_right h2 hu]
  · nlinarith [mul_le_mul_of_nonneg_right h1 hu]
  · rw [hscale, Real.sqrt_mul hsupport]
    nlinarith [mul_le_mul_of_nonneg_right h3 hu]
  · linarith
  · linarith

private theorem packet6_movingCardsAtWitnessDiag_emptyC3 (F : Family)
    (m : CoefficientRgMarkedEnvelopeFamily F.D) :
    Packet6MovingCardsAtWitnessOnSlopesDiagC3 F m ∅ := by
  let s : {x : ℝ // 0 < x} := ⟨1, one_pos⟩
  let fast (w : (∅ : Set NormalizedLiquidWeight)) : DressedDispersionSourceFastFamily :=
    False.elim (Set.notMem_empty w.val w.property)
  let z (_ : ℝ) (_ : F.K) (w : (∅ : Set NormalizedLiquidWeight)) :
      DressedSourceParameter (fast w).s₀.val (fast w).bStar :=
    False.elim (Set.notMem_empty w.val w.property)
  refine ⟨1, one_pos, fun cap hcap => ⟨cap, hcap, le_rfl, s, fast, z,
    0, 0, ?_, ?_, ?_, ?_, ?_, 1, 1, 1, one_pos, one_pos, one_pos, ?_, ?_⟩⟩
  · intro w
    exact False.elim (Set.notMem_empty w.val w.property)
  · intro w
    exact False.elim (Set.notMem_empty w.val w.property)
  · intro w
    exact False.elim (Set.notMem_empty w.val w.property)
  · intro _ _ _ w
    exact False.elim (Set.notMem_empty w.val w.property)
  · exact ⟨1, one_pos, Eventually.of_forall fun _ _ =>
      ⟨0, fun _ _ _ _ _ _ _ hw => False.elim (Set.notMem_empty _ hw)⟩⟩
  · exact ⟨1, one_pos, Eventually.of_forall fun _ _ =>
      ⟨0, fun _ _ _ _ w => False.elim (Set.notMem_empty w.val w.property)⟩⟩
  · exact Eventually.of_forall fun _ _ =>
      ⟨0, fun _ _ w => False.elim (Set.notMem_empty w.val w.property)⟩

private theorem packet6_topReady_of_matchedMembersC3
    (F : Family) {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    (MP : CoefficientRgMatchedFlowParameters) (P : C3FirstStepMember W support MP.s₀ MP.bStar)
    (hMatch : Packet6MatchedMembersOnSlopesC3 F MP P)
    {K : Set NormalizedLiquidWeight} (i : K → W.weights) (sites : ℕ ≃ HexCoord)
    (cd : ℝ) (hcd : 0 < cd) (hle : cd ≤ MP.cd) :
    let E (w : K) : DressedDispersionSourceExactZeroFamily :=
      ⟨P.source (i w), MP.s₀, MP.bStar, P.hb, P.exactZeroScale (i w), P.exactZeroRadius (i w)⟩
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
      (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
      ∃ M : LastModeSampledNormalizationMember (E w),
        LastModeRealizedSampledMemberAtC3 hβ hξ (P.K (i w)) { MP with cd := cd, cd_pos := hcd }
          MP.s₀.val sites M := by
  intro E
  have hreal := packet6_realizedMembers_of_matchedMembers_uniformC3 F MP P hMatch
  filter_upwards [hreal] with β hreal hβ ξ hξ w
  obtain ⟨M, _, hM⟩ := hreal hβ ξ (i w) sites
  have hM' := lastMode_realizedSampledMemberAtC3_of_le_movingExponent
    (Ξ := ℝ × ℝ) (A := F.D.slice β) (β := β) (ξ := ξ.val) (E := E w) (Cf := P.C)
    hβ (coefficientRgSlopeMemSlice F.range ξ.property β) (P.K (i w))
    MP MP.s₀.val sites M cd hcd hle hM
  exact ⟨M, hM'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the C.3 witness numerator and diagonal normalization with the
same selected member, scalar and shared exterior cap. -/
theorem packet6_movingCardsAtWitnessDiag_of_approvedInputsC3
    (hBrouwer : BrouwerFixedPointInput) (F : Family) (hF : Admissible F)
    (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hPrinted : GMT17Proposition10Input) :
    Packet6MovingCardsAtWitnessOnSlopesDiagC3 F m K := by
  rcases K.eq_empty_or_nonempty with hEmpty | ⟨v, hv⟩
  · subst K
    exact packet6_movingCardsAtWitnessDiag_emptyC3 F m
  obtain ⟨Liq, i, hi⟩ := packet6_compactLiq K hK
  obtain ⟨activity, extExponent, extBound, support, η, hExtBound, hSupport, hη, select⟩ :=
    packet6_matchedMembers_of_selectedStep_uniformC3 hBrouwer hexistence hparity hPrinted
      F Liq (i ⟨v, hv⟩)
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  let H := max 1 F.D.shapeConstant
  have hH : 0 < H := lt_max_of_lt_left one_pos
  have hc := activity.property
  obtain ⟨dCommon, p, extRate, hdCommon, hp, hExtRate, seedAll⟩ :=
    packet6MovingMarkedSeedOn_of_diagonalLeaves_maxShapeC3 F.D hexistence hparity K hK activity
      extExponent extBound hExtBound m
  obtain ⟨capW, hcapW, κ₀, hκ₀, hshared⟩ :=
    packet6_cardAndWitness_sharedExponent_of_localizedSeed_plusC3 F m K hK hexistence hparity
      activity.val hc support η hSupport hη
  obtain ⟨capCut, hcapCut, hcutEq⟩ :=
    generalFamilyPressureCutoff_eq_capped_of_smallRadius K hK activity.val hc
  let κBudget : ℝ := min (min (η / 16) (η / 16))
    (min (min (extRate * Real.sqrt support / 4) (1 / 16)) (p / 384))
  have hκBudget : 0 < κBudget := by
    have := Real.sqrt_pos.2 hSupport
    positivity
  let κCap : ℝ := min κ₀ κBudget
  have hκCap : 0 < κCap := lt_min hκ₀ hκBudget
  obtain ⟨I, lo, cPlanar, ηf, scaleCap, C, Cvac, hI, hlo, hPlanar, hηf, hScaleCap, hκC, hGram,
    hκVac, hDegree, hCalc, hCalcVac, _, shells⟩ :=
    hmsosI103SampledShellBudget_of_supportBoundC3 support H κCap activity.val hSupport hH hκCap hc
  let B : LastModeSampledFrameCalculus H :=
    ⟨lo, I, cPlanar, ηf, C, Cvac, hlo, hI, hPlanar, hηf, hCalc, hCalcVac, hκVac, hDegree, hGram⟩
  have hBκ : B.flow.κ ≤ κ₀ := hκC.trans (min_le_left _ _)
  have hBκBudget : B.flow.κ ≤ κBudget := hκC.trans (min_le_right _ _)
  obtain ⟨B', hloB, hκB', hcΓ, hsup, hB'⟩ := hshared B hBκ
  refine ⟨activity.val, hc, fun cap hcap => ?_⟩
  let dOuter := min (min cap dCommon) (min capW capCut)
  have hdOuter : 0 < dOuter := lt_min (lt_min hcap hdCommon) (lt_min hcapW hcapCut)
  have hρv : 0 < B'.vacuum.ρ := zero_lt_one.trans_le B'.vacuum.rho_ge_one
  let reserveS : ℝ := (activity.val / (4 * B'.vacuum.ρ)) ^ 2
  have hreserveS : 0 < reserveS := by positivity
  obtain ⟨MP₀, P, hdCap, hsCap, hs1, hAct, hExtExp, hExt, hRowsExp, hExtScale,
    hFast, hRows, hMatch⟩ := select dOuter (min scaleCap reserveS) hdOuter (lt_min hScaleCap hreserveS)
  let s := MP₀.s₀
  have hsRes : s.val ≤ reserveS := hsCap.trans (min_le_right _ _)
  let E (w : K) : DressedDispersionSourceExactZeroFamily :=
    ⟨P.source (i w), s, MP₀.bStar, P.hb, P.exactZeroScale (i w), P.exactZeroRadius (i w)⟩
  have hscaleE : ∀ w, (E w).s₀.val = s.val := fun _ => rfl
  have hChart (w : K) :
      (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart :=
    (congrArg DressedDispersionSourceData.chart (P.source_eq (i w))).trans (by rw [hi w])
  have hSupportD (w : K) :
      firstStepFamilyMovingSupportConstant (E w).source * s.val ≤ P.d := by
    change firstStepFamilyMovingSupportConstant (P.source (i w)) * s.val ≤ P.d
    rw [P.support_eq, P.d_eq]
  have hSupportC (w : K) :
      firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ P.C.scale :=
    (hSupportD w).trans_eq P.scale_eq.symm
  have hdcap := hdCap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdW := hdCap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdCut := hdCap.trans ((min_le_right _ _).trans (min_le_right _ _))
  let cut : K → TorusFirstStepCutoff := fun w =>
    generalFamilyPressureCutoff activity.val P.d hc P.d_pos w.val.toLiquidHoneycombWeights
  have hcut' (w : K) : (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = P.C.scale := by
    obtain ⟨heq, hrad⟩ := hcutEq w P.d P.d_pos hdCut
    obtain ⟨h1, h2, _⟩ :=
      witnessFirstStepCappedCutoff_spec w.val.toLiquidHoneycombWeights P.d P.d_pos
    change cut w = _ at heq
    refine ⟨?_, ?_, hrad.trans P.scale_eq.symm⟩
    · rw [heq]; exact h1
    · rw [heq]; exact h2
  have hCommon : P.C.scale ≤ dCommon :=
    P.scale_eq.trans_le (hdCap.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨trimRate, κSeed, hTrimRate, _, hbudget, hseed⟩ :=
    seedAll E s hscaleE hChart cut P.C hcut' hExtExp hExt
      P.C.ordinaryMass (η * Real.sqrt s.val) P.C.rowMass P.C.ordinaryMass_pos
      (mul_pos hη (Real.sqrt_pos.2 s.property)) P.C.rowMass_pos
      (fun w => hFast (i w)) (fun w => hRows (i w)) sites hCommon hSupportC
  let MP : CoefficientRgMatchedFlowParameters := { MP₀ with
    cd := min MP₀.cd (trimRate / 2)
    cd_pos := lt_min MP₀.cd_pos (half_pos hTrimRate) }
  have hMPcd : MP.cd < trimRate := (min_le_right _ _).trans_lt (half_lt_self hTrimRate)
  have hMPc : MP.c = activity := hAct
  have hκspatial : B'.flow.κ ≤ κSeed :=
    hbudget _ (packet6_spatialBudget_of_scaledStepC3 P.C p extRate η η support s.val
      B'.flow.κ s.property hs1 B'.flow.κ_pos.le hSupport.le hRowsExp hExtScale
      (P.scale_eq.trans P.d_eq) (by rw [hκB']; exact hBκBudget))
  have hdegS : 4 * B'.vacuum.ρ * Real.sqrt s.val ≤ activity.val := by
    have h1 : Real.sqrt s.val ≤ activity.val / (4 * B'.vacuum.ρ) := by
      calc Real.sqrt s.val ≤ Real.sqrt reserveS := Real.sqrt_le_sqrt hsRes
        _ = activity.val / (4 * B'.vacuum.ρ) := Real.sqrt_sq (by positivity)
    calc 4 * B'.vacuum.ρ * Real.sqrt s.val
        ≤ 4 * B'.vacuum.ρ * (activity.val / (4 * B'.vacuum.ρ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = activity.val := by field_simp
  have hρv1 : 1 < B'.vacuum.ρ := by linarith [B'.degree_le, B'.flow.rho_ge_one]
  let ε' : ConditionalRGDegreeParameter :=
    ⟨B'.vacuum.ρ⁻¹, inv_pos.mpr hρv, inv_lt_one_of_one_lt₀ hρv1⟩
  have hρε' : B'.vacuum.ρ ≤ ε'.val⁻¹ := by
    change B'.vacuum.ρ ≤ (B'.vacuum.ρ⁻¹)⁻¹
    rw [inv_inv]
  have hdeg4 : 4 / ε'.val * Real.sqrt s.val ≤ MP.c.val := by
    rw [hMPc]
    change 4 / B'.vacuum.ρ⁻¹ * Real.sqrt s.val ≤ activity.val
    rw [div_inv_eq_mul]
    exact hdegS
  obtain ⟨uvRate, amplitude, hRate, hAmp, hSeedFinal⟩ :=
    hseed B' hκspatial MP hMPc ε' hρε' hdeg4 hs1 hMPcd (fun w => P.K (i w))
      (fun w => (P.weight_eq (i w)).trans (hi w))
      (fun w => P.covariance_eq (i w))
      (fun w z k => by rw [P.external_eq, hi])
  have hSupB : B.SupportsC3 E s :=
    B.supports_of_physicalShellsC3 E s hscaleE hChart (fun w y D hD =>
      (shells w.val.toLiquidHoneycombWeights (E w).toFast (hChart w)
        (P.support_eq (i w)).le (hsCap.trans (min_le_left _ _))).2 y D hD)
  have hB'sup : B'.SupportsC3 E s := hsup E s hSupB
  let Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop :=
    fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAtC3 hβ hξ (P.K (i w)) MP s.val sites M
  have hReady : ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
      (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
      ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M :=
    packet6_topReady_of_matchedMembersC3 F MP₀ P hMatch i sites MP.cd MP.cd_pos (min_le_left _ _)
  obtain ⟨z, Dsp, Δ, hDsp, hsel⟩ := packet6_top_members F K E
    (fun _ => P.hb.le) Ready B.flow hReady
  have hdeg2 : 2 * (B'.flow.ρ * Real.sqrt s.val) ≤ activity.val := by
    have h1 : B'.flow.ρ ≤ B'.vacuum.ρ := by linarith [B'.degree_le, B'.flow.rho_ge_one]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg s.val)
    linarith [hdegS, h2]
  obtain ⟨a, Cc, rate, ha, hCc, hrate, hcard, hwit⟩ :=
    hB' P.d P.d_pos hdW s E hs1 P.d_eq.ge hscaleE hChart hSupportD
      P.C.rowMass P.C.rowMass_pos (fun w => hRows (i w)) hSupB hdeg2
      MP uvRate amplitude 1 hRate hAmp zero_le_one Ready hSeedFinal z Δ hsel
  have hDle : ∀ β, β ∈ (F.D.slice β).betaRange → (F.D.slice β).shapeConstant ≤ H :=
    fun β hβ => (F.D.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hshape : ∀ β, β ∈ (F.D.slice β).betaRange → ∀ T ∈ (F.D.slice β).tori,
      rgTorusShapeNorm T ≤ H := fun β hβ T hT => ((F.D.slice β).bounded_shape T hT).trans (hDle β hβ)
  obtain ⟨cl, cu, hcl, _, hnorm⟩ :=
    packet6MovingCanonicalNormalizationOn_of_framedSeedOnC3 F.D.slice H hH hDle hshape
      (fun T => ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      K hK E s hscaleE hChart
      (fun β hβ T hT hT' w => by
        obtain ⟨n, Θ₁, Θ₂, hL⟩ := hT'
        exact rgFourCharacterReconstruction_of_diagonal hparity n Θ₁ Θ₂ hL
          w.val.toLiquidHoneycombWeights)
      B' hB'sup cut MP uvRate amplitude 1 hRate hAmp zero_le_one Ready hSeedFinal
  obtain ⟨c₂, hc₂, hP1⟩ := packet6_top_normalization F K E Ready B.flow B'.flow hcΓ z Dsp Δ hDsp
    hsel (fun T => ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) cl cu hcl hnorm
  exact ⟨P.d, P.d_pos, hdcap, s, fun w => (E w).toFast, z, Dsp, Δ, hChart,
    fun _ => rfl, hSupportD, hDsp, ⟨c₂, hc₂, hP1⟩, a, Cc, rate, ha, hCc, hrate, hcard, hwit⟩

end

end TiltedIsing.Impl.RG.Weak51

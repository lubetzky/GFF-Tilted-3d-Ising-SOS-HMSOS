-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.V2.CoefficientRgFullReduction
import TiltedIsing.Impl.V2.CoefficientRgCoreSpine0ApprovedInputs
import all TiltedIsing.Impl.RG.WitnessMovingC3Top
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagCount
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSpectrum
import TiltedIsing.Impl.RG.CriticalFlowCofinalTori
import TiltedIsing.Impl.Transfer.InteractingWitnessTailPmfBridge
import TiltedIsing.Impl.Dimers.Input3Holds
import TiltedIsing.Impl.HoneycombParity.SignFormula
import TiltedIsing.Impl.Brouwer.FixedPointInput
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51
open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
noncomputable section
attribute [local instance] packet6WitnessMovingC3TopOrder
set_option backward.isDefEq.respectTransparency false in
/-- Uniform canonical witness-count decay on all admitted tori from the GMT17 input. -/
theorem packet6_canonicalWitnessExpectationTail_of_GMT17Proposition10Input
    (F : Family) (_hF : Admissible F) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (h12 : GMT17Proposition10Input) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ), ξ ∈ F.K →
      ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), N ≤ (T.scale : ℕ) →
      ∀ w ∈ K, ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis))
        (s : ℕ), 1 ≤ s → interactingWitnessCanonicalExpectation
          ((F.D.slice β).torusCoefficient β ξ T hT)
          w.toLiquidHoneycombWeights ((m.slice β).marked β ξ T hT)
          x s ≤ C * Real.exp (-c * max (s : ℝ) ((F.D.slice β).fatSize β)) := by
  have hBrouwer := Brouwer.brouwerFixedPointInput_holds
  have hexistence := freeLiquidLawExistenceInput_holds
  have hparity := HoneycombParity.honeycombTorusParitySignInput_holds
  have hPrinted := h12
  rcases K.eq_empty_or_nonempty with hEmpty | ⟨v, hv⟩
  · subst K
    exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ =>
      ⟨0,fun _ _ _ _ _ _ hw => False.elim (Set.notMem_empty _ hw)⟩⟩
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
  let cap : ℝ := 1
  have hcap : 0 < cap := one_pos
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
  obtain ⟨Nrec,hrecAll⟩ := physicalT3_fourCharacterReconstruction_of_shape hparity H
  obtain ⟨cl, cu, hcl, _, hnorm⟩ :=
    packet6MovingCanonicalNormalizationOn_of_framedSeedOnC3 F.D.slice H hH hDle hshape
      (fun T => Nrec ≤ (T.scale : ℕ))
      K hK E s hscaleE hChart
      (fun β hβ T hT hT' w => hrecAll T (hshape β hβ T hT) hT' w.val.toLiquidHoneycombWeights)
      B' hB'sup cut MP uvRate amplitude 1 hRate hAmp zero_le_one Ready hSeedFinal
  obtain ⟨c₂, hc₂, hP1⟩ := packet6_top_normalization F K E Ready B.flow B'.flow hcΓ z Dsp Δ hDsp
    hsel (fun T => Nrec ≤ (T.scale : ℕ)) cl cu hcl hnorm
  obtain ⟨Cone,hCone,hevOne⟩ := hcard
  refine ⟨4 * (Cone * Cc) / c₂, rate, by positivity, hrate, ?_⟩
  filter_upwards [hwit, hevOne, hP1] with β hWitβ hOneβ hNormβ
  dsimp only at hWitβ hOneβ hNormβ
  intro hβ
  obtain ⟨Nwit, hNwit⟩ := hWitβ hβ
  obtain ⟨None, hNone⟩ := hOneβ hβ
  obtain ⟨Nnorm, hNnorm⟩ := hNormβ hβ
  refine ⟨max Nrec (max Nwit (max None Nnorm)), ?_⟩
  intro ξ hx T hT hn w hw x l hl
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  have hscaleAll := (le_max_right _ _).trans hn
  have hrecT : Nrec ≤ (T.scale : ℕ) := (le_max_left _ _).trans hn
  have hNwitT : Nwit ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans hscaleAll
  have hNoneT : None ≤ (T.scale : ℕ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hscaleAll)
  have hNnormT : Nnorm ≤ (T.scale : ℕ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hscaleAll)
  let D := F.D.slice β
  let marked := m.slice β
  have hrec := hrecAll T (hshape β hβ T hT) hrecT w.toLiquidHoneycombWeights
  obtain ⟨y, coeff, hy, hcoeff, hrec⟩ := hrec
  have hden := hNnorm ξ hx T hT hNnormT hrecT w hw
  have hMpos : 0 < rgDeletedDeterminantNormalization T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights) :=
    rgDeletedDeterminantNormalization_pos T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
  have hbound : ∀ (j : Fin 4) (x : QuotientHexVertex (rgPeriodLattice T.basis))
      (s : ℕ) (hs : 1 ≤ s),
      ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
          w.toLiquidHoneycombWeights (y j)‖ ≤
        Cone * Cc * Real.exp (-rate * max (s : ℝ) (D.fatSize β)) *
          rgDeletedDeterminantNormalization T
            (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights) := by
    intro j x' s' hs'
    obtain ⟨Qm, hrep, hscalar⟩ := hNwit ξ hξ ⟨w, hw⟩ T hT hNwitT (y j) (hy j)
      (z β ⟨ξ, hx⟩ ⟨w, hw⟩) x' s' hs'
    have hone := hNone ⟨ξ, hx⟩ T hT hNoneT ⟨w, hw⟩ (y j) (hy j) x'
      (Cc * Real.exp (-rate * max (s' : ℝ) (D.fatSize β))) Qm hrep
    have hweights : (generalFamilyPressureCutoff activity.val P.d hc P.d_pos
        w.toLiquidHoneycombWeights).cutoff.weights = w.toLiquidHoneycombWeights := rfl
    simp only [hweights] at hone
    rw [hscalar] at hone
    rw [hDsp β ξ hx ⟨w, hw⟩]
    simpa [mul_assoc] using hone
  exact canonicalExpectation_le_of_twistData D marked β hβ ξ hξ T hT
    w.toLiquidHoneycombWeights (Cone * Cc) rate c₂
    (rgDeletedDeterminantNormalization T
      (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)) hc₂ hMpos hden y coeff hcoeff hrec hbound x l hl
attribute [local instance] packet6WitnessTailMatchingFintypeOnSlopesDiag
/-- Uniform canonical event-mass decay follows from the count bound. -/
theorem packet6_canonicalWitnessEventMassTail_of_GMT17Proposition10Input
    (F : Family) (hF : Admissible F) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (W : CoefficientRgCompactLiquidWeightSet) (h12 : GMT17Proposition10Input) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
      ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), N ≤ (T.scale : ℕ) →
      ∀ (ξ : ℝ × ℝ) (hx : ξ ∈ F.K), ∀ w ∈ W.weights,
      ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T), ∀ x s, 1 ≤ s →
        let D := F.D.slice β
        let hξ := coefficientRgMemSliceParameterRange F.D (F.range hx) β
        coefficientRgPMFEventMass (coefficientRgCanonicalLaw D hb hξ T hT w hne)
          (fun M => coefficientRgEnvelopeMarkedTailEvent (m.slice β) hb hξ T hT x s M) ≤
          C * Real.exp (-c * max (s : ℝ) (D.fatSize β)) := by
  obtain ⟨C,c,hC,hc,H⟩ :=
    packet6_canonicalWitnessExpectationTail_of_GMT17Proposition10Input F hF m _
    (packet6NormalizedWeightSet_compactOnSlopesDiag W) h12
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [H] with β hβ
  intro hb
  obtain ⟨N,hN⟩ := hβ hb
  refine ⟨N,?_⟩
  intro T hT hn ξ hx w hw
  let hne := rgTorusPerfectEdgeMatching_nonempty T
  refine ⟨hne,?_⟩
  intro x s hs D hξ
  have hh := hN ξ hx T hT hn (packet6NormalizedWeightOnSlopesDiag w) ⟨w,hw,rfl⟩ x s hs
  rw [packet6NormalizedWeight_toLiquidOnSlopesDiag] at hh
  have hpmf := (coefficientRgCanonicalEventMass_le_expectation D hb hξ T hT w hne
    ((m.slice β).marked β ξ T hT) x s (fun M =>
      interactingWitness_event_le_count_of_envelopeBounds D (m.slice β) w β hb ξ hξ T hT
        (D.fatSize β) ((m.slice β).marked_size β hb ξ hξ T hT) x s hs M.val)).trans hh
  exact le_of_eventMass_le_of_event_eq le_rfl rfl hpmf
end
end TiltedIsing.Impl.RG.Weak51


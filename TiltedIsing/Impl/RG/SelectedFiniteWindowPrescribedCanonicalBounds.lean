-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedUntrimmedActivity
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.RG.CoefficientRgReferencePrefixPhases
import TiltedIsing.Impl.RG.CoefficientRgReferenceCommonDegreeReserve
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import Mathlib.Tactic

/-! # Canonical bounds on a supplied pure ordinary prefix -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem prescribedPure_flowInput_eq
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let Q := fun k => sourceRGShellPairing D (criticalComplexShells D z true k)
    let G := jetKernelCanonicalIntegration Q
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
    G.flowInput D.shell H (JetKernel.zero D.shell.p) j =
      G.flowInput D.shell (criticalComplexCurvatureHistory q z j) (JetKernel.zero D.shell.p) j := by
  intro sampling Q G H
  let _ : JetSamplingKernel := sampling
  let H' := criticalComplexCurvatureHistory q z j
  have hLocal (k : ℕ) : H.localCoefficients k = H'.localCoefficients k := by
    change (⟨0, 0, q k⟩ : JetLocalCoefficients) = ⟨fun _ => 0 / (2 : ℂ), 0, q k⟩
    simp [Pi.zero_def]
  have hNorm (k : ℕ) (hk : k < j) : H.normalization k = H'.normalization k := by
    change 1 + z (k+1) = if k < j then 1 + z (k+1) else 1
    rw [ite_eq_left hk]
  have hFlow : G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) j =
      G.irrelevantFlow D.shell H' (JetKernel.zero D.shell.p) j :=
    canonicalIrrelevantFlow_congr_prefix D.shell _ j (fun _ _ => rfl)
      (fun k _ => hLocal k) hNorm
  simp only [JetKernelIntegration.flowInput, hLocal, hFlow]
  rfl

/-- The pure reference receiving input and its unrescaled, normalized, and
trimmed outputs have a common degree reserve on the supplied calendar.
The undivided output uses only the incoming ratios. The next ratio is
needed for the normalized and trimmed outputs. -/
theorem prescribedPure_canonicalBounds_of_prefixGuards
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ρmin : ℝ) (hρmin : 0 ≤ ρmin) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ ρmin ≤ ρ ∧ 0 < ε ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      ∀ (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ),
        let shells := criticalComplexShells D z true
        let G := sourceRGIntegration D shells
        let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
        let Z := JetKernel.zero D.shell.p
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let V := G.flowInput D.shell H Z
        (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j, ‖z k‖ ≤ 1/96) →
        (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (shells k)) →
          let s := infraredScale D.shell j
          let s' := infraredScale D.shell (j+1)
          let K := G.integration j (V j)
          let KN := K.normalize (1 + z (j+1))
          Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (shells j)) κ s c₁ cΓ) ∧
          (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (V j).ReferenceFlavorNeutral ∧
          (V j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((V j).normAt κ ρ s).toReal ≤ 1 ∧
          K.FiniteAt κ ρ s' ∧
          K.ReferenceSymbolPhaseAt .quarterTurn D j ∧ K.ReferenceSymbolPhaseAt .reflection D j ∧
          (‖z (j+1)‖ ≤ 1/96 → KN.FiniteAt κ ρ s' ∧ (KN.trim D.shell (j+1)).FiniteAt κ ρ s') := by
  obtain ⟨κ, ρ, ε₁, M, hκ, hκcap, hρ, hρmin', hε₁, hM, hRes, hNorm⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_largeDegreeReserve hκ₀ hc₁ hcΓ ρmin hρmin
  obtain ⟨ε₂, hε₂, hSupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  obtain ⟨_, _, ε₃, _, _, hε₃, hPhase⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hκ₀ hc₁ hcΓ
  let ε := min ε₁ (min ε₂ (min ε₃ (cΓ / (c₁ * M))))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (by positivity)))
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hRes ζ hζ)
    gcongr
    linarith [hcΓ.le]
  have hres₁ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa using hres 1 (by norm_num)
  refine ⟨κ, ρ, ε, hκ, hρ', hρmin', hε, hres₁, ?_⟩
  intro D q z j shells G H Z sampling V hq hz hShell s s' K KN
  have hInput : V j = G.flowInput D.shell (criticalComplexCurvatureHistory q z j) Z j :=
    prescribedPure_flowInput_eq D q z j
  have hbound : c₁ / cΓ * (M * ε) ≤ 1 := by
    calc
      _ ≤ c₁ / cΓ * (M * (cΓ / (c₁ * M))) := by
        gcongr
        exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
      _ = 1 := by field_simp
  have hMass : (V j).normAt κ ρ s ≤ ENNReal.ofReal (M * ε) := by
    rw [hInput]
    exact hNorm D q z j (fun l => sourceRGShellPairing D (shells l)) ε hε.le
      (min_le_left ..) hq hz
      (fun l hl => (hShell l hl.le).1.2)
  have hExact : (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
    rw [hInput]
    exact (hSupp D q z j ε hε.le ((min_le_right ..).trans (min_le_left ..))
      hq hz hShell).1 j le_rfl
  obtain ⟨T⟩ := (hShell j le_rfl).1.2
  obtain ⟨S⟩ := coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκcap
  have hSmall : c₁ / cΓ * ((V j).normAt κ ρ s).toReal ≤ 1 := by
    refine le_trans ?_ hbound
    gcongr
    simpa [ENNReal.toReal_ofReal (mul_nonneg hM.le hε.le)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass)
  have hFinite (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) : (K.normalize ζ).FiniteAt κ ρ s' :=
    sourceRGGaussianStep_normalize_finiteAt_of_shellControl D shells j hρ' S ζ hζ
      (hres ζ hζ) (V j) (mul_nonneg hM.le hε.le) hbound hMass
  have hOne : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hK : K.FiniteAt κ ρ s' := hOne ▸ hFinite 1 (by norm_num)
  have hNeutral : (V j).ReferenceFlavorNeutral := by
    rw [hInput]
    exact (coefficientRgComplexReferenceFlavorNeutral D q z j).1 j
  have hCanonical : K = criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q) Z z true j :=
    congrArg (G.integration j) hInput
  have hPhases := (hPhase D q z j ε hε.le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    hq hz hShell).2
  have hKPhases : K.ReferenceSymbolPhaseAt .quarterTurn D j ∧ K.ReferenceSymbolPhaseAt .reflection D j :=
    hCanonical.symm ▸ hPhases
  refine ⟨⟨S⟩, hExact, hNeutral, hMass.trans_lt ENNReal.ofReal_lt_top, hSmall, hK,
    hKPhases.1, hKPhases.2, ?_⟩
  intro hzNext
  have hKN : KN.FiniteAt κ ρ s' := by
    apply hFinite
    simpa using hzNext
  let q' (k : ℕ) := if k ≤ j then q k else 0
  let H' := criticalComplexCurvatureHistory q' z (j+1)
  have hFlow : G.irrelevantFlow D.shell H Z (j+1) =
      G.irrelevantFlow D.shell H' Z (j+1) := by
    apply canonicalIrrelevantFlow_congr_prefix D.shell Z (j+1) (fun _ _ => rfl)
    · intro k hk
      have hq' : q' k = q k := ite_eq_left (Nat.le_of_lt_succ hk)
      change (⟨0, 0, q k⟩ : JetLocalCoefficients) = ⟨fun _ => 0 / (2 : ℂ), 0, q' k⟩
      simp [hq', Pi.zero_def]
    · intro k hk
      change 1 + z (k+1) = if k < j+1 then 1 + z (k+1) else 1
      rw [ite_eq_left hk]
  have hTrimEq : G.flowInput D.shell H' Z (j+1) = KN.trim D.shell (j+1) := by
    rw [JetKernelIntegration.flowInput, ← hFlow, JetKernelIntegration.irrelevantFlow_succ]
    have hLocal : H'.localCoefficients (j+1) = ⟨0, 0, 0⟩ := by
      change (⟨fun _ => 0 / (2 : ℂ), 0, q' (j+1)⟩ : JetLocalCoefficients) = _
      simp [q', Pi.zero_def]
    rw [hLocal]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
    rfl
  have hTrim : (KN.trim D.shell (j+1)).FiniteAt κ ρ s' := by
    rw [← hTrimEq]
    refine (hNorm D q' z (j+1) (fun l => sourceRGShellPairing D (shells l)) ε hε.le
      (min_le_left ..) ?_ ?_ (fun l hl => (hShell l (Nat.le_of_lt_succ hl)).1.2)).trans_lt
      ENNReal.ofReal_lt_top
    · intro k _
      dsimp only [q']
      split_ifs with hk
      · exact hq k hk
      · simpa using hε.le
    · intro k hk
      rcases Nat.eq_or_lt_of_le hk with he | he
      · simpa only [he] using hzNext
      · exact hz k (Nat.le_of_lt_succ he)
  exact ⟨hKN, hTrim⟩

/-- The selected member supplies one set of canonical shell bounds for
all charts and all depths at the prescribed incoming ratio. -/
theorem selectedPrescribedPure_shellBounds_of_smallRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℕ → ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      ‖z j‖ ≤ 1/96 → SourceRGShellBounds D j κ c₁ cΓ (criticalComplexShells D z true j) := by
  let M : ℝ := 1 + 2 * |support|
  let I : ℝ := 1 + 8 * |support|
  let S : ℝ := 1 + s.val
  apply coefficientRgComplexReferenceShellBounds_uniform_of_chart (packet7C3SelectedChart P)
    TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
    M I S (by dsimp [M]; positivity) (by dsimp [I]; positivity) (by dsimp [S]; linarith [s.property])
  · intro i
    have h := (packet7C3SelectedChart_A_norm_le P i).2
    dsimp [M]
    linarith [le_abs_self support]
  · intro i
    have h := (packet7C3SelectedChart_A_norm_le P i).1
    dsimp [I]
    linarith [le_abs_self support]
  · intro i
    have h := congrArg (fun a => a.val / 2) (P.chart i.1 i.2).1
    change (packet7C3SelectedChart P i).shell.dStar.val = s.val / 2 at h
    dsimp [S]
    linarith [s.property]

/-- A guarded pure receiving symbol and weighted row activity identify the
signed untrimmed output with the canonical reference interaction at that depth.
The symbol is taken before field division. -/
theorem selectedPrescribedPure_untrimmedSymbol_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ ε : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (q z : ℕ → ℂ) (j : ℕ)
        {I : Fin 2 → Type} [Countable (I 0)]
        (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
        let D := packet7C3SelectedChart P i
        let G := sourceRGIntegration D (criticalComplexShells D z true)
        let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let V := G.flowInput D.shell H (JetKernel.zero D.shell.p) j
        let R := ((2 : ℝ)^j)⁻¹
        let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
        let f := labels.degree 0
        let col := labels.colors 0
        let dirs := labels.directions 0
        ‖nativeStepRatio D g j‖ ≤ 1/4 →
        (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j, ‖z k‖ ≤ 1/96) →
        (∀ l k, (dirs l k).length ≤ 2) →
        (∀ l, PlaneFlavourNeutral D (col l) ∨ U 0 l = 0) →
        PlaneLeafSymbolInv D f col dirs (U 0) j c V →
        ∀ κ a A : ℝ, 0 < κ → κ ≤ κ₀ → planeRhoFloor support ≤ a →
          a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
          let E := nativeJetPlaneFamilyMass f κ A R R dirs (U 0)
          E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
          PlaneLeafSymbolInv D (nativePositionOrdinaryUntrimmedDegree f col)
            (nativePositionOrdinaryUntrimmedColors f col)
            (nativePositionOrdinaryUntrimmedDirections f col dirs)
            (nativePositionOrdinaryUntrimmedRowsAtGeometry labels
              (nativePositionShellGeometryPAtRatio D j (z j)) U) j c
            (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
              (JetKernel.zero D.shell.p) z true j) := by
  obtain ⟨κs, c₁, cΓ, hκs, hc₁, hcΓ, hShell⟩ := selectedPrescribedPure_shellBounds_of_smallRatio P
  obtain ⟨κK, ρK, ε, hκK, hρK, _, hε, hReserve, hBounds⟩ :=
    prescribedPure_canonicalBounds_of_prefixGuards hκs hc₁ hcΓ 0 le_rfl
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSize⟩ :=
    selectedPositionOrdinaryUntrimmedAtRatio_sizeData_of_activity P
  refine ⟨θ, Γ, κ₀, ε, hθ, hΓ, hκ₀, hε, ?_⟩
  intro i g q z j I _ labels U D G H sampling V R c f col dirs hg hq hz hDirs
    hNeutral hSymbol κ a A hκ hκ₀' ha hA hu hGram E hE hSmall
  let _ : JetSamplingKernel := sampling
  have hz' : ‖z j‖ ≤ 1/4 := (hz j le_rfl).trans (by norm_num)
  obtain ⟨hIncoming, hWick, hHint⟩ := hSize i g j z hg hz' κ hκ.le hκ₀' f col dirs (U 0)
    (labels.positive 0) (labels.even 0) hDirs a A ha hA hu hGram hE hSmall
  obtain ⟨⟨T⟩, hExact, hFlavour, hFinite, hNorm, _, _, _, _⟩ :=
    hBounds D q z j hq hz (fun k hk => hShell i z k (hz k hk))
  have hDegree (l : I 0) : 2 ≤ f l := by
    change 2 ≤ labels.degree 0 l
    obtain ⟨k, hk⟩ := labels.even 0 l
    have hpos := labels.positive 0 l
    omega
  have hIntegration := planeLeafSymbolInv_untrimmedIntegration_atRatio_of_sizeData P i z j
    labels U hDegree (labels.even 0) V T hκK hρK hFinite hExact hFlavour hSymbol hIncoming hWick
    (hz'.trans (by norm_num)) (fun m r => hHint m r 0 1) hNeutral hReserve hNorm
  have hInput : V = G.flowInput D.shell (criticalComplexCurvatureHistory q z j)
      (JetKernel.zero D.shell.p) j := prescribedPure_flowInput_eq D q z j
  have hOutput : G.integration j V = criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory q) (JetKernel.zero D.shell.p) z true j :=
    congrArg (G.integration j) hInput
  exact hOutput ▸ hIntegration

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinarySuccessor
public import TiltedIsing.Impl.RG.RouteBReferenceSeededOrdinarySymbol
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
public import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
public import TiltedIsing.Impl.Reference.W4BulkOneNorm
import TiltedIsing.Impl.Reference.W4FirstShellTrimDefect
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
import TiltedIsing.Impl.Reference.PlaneUntrimmedActivity
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExhaustionEnvelope
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels

/-! # The conserved ordinary receiving symbol on the derivative track -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The sampled ordinary receiver divides the untrimmed symbol and its actual
 Taylor subtraction by the same field factor. The prescribed quartic
is already in receiving units, and the prepared mass and residual slope vanish
on the native ordinary history. -/
theorem packet9RouteB_bulk_ordinaryReceivingSymbol_of_finiteAt
    (D : AdaptedInfraredCutoffData) (g : ℂ) (ν : ℂ → OrdinaryEndpoint) (j n : ℕ)
    (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)
    let K := G.integration j (bulk D ν g j)
    let s := infraredScale D.shell (j+1)
    let ζ := nativeDivisor D g (j+1)
    let L := JetKernel.localize D.shell.p s (K.localReadout s)
    let C := jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)
    (K.normalize ζ).FiniteAt κ ρ s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κ ρ s →
    SourceRGPhysicalMomenta D (j+1) α u →
    (bulk D ν g (j+1)).symbol (n+1) α u =
      ζ⁻¹ ^ ((n+2)/2) * (K.symbol (n+1) α u - L.symbol (n+1) α u) +
        C.symbol (n+1) α u := by
  intro sampling G K s ζ L C hK hT hu
  let : JetSamplingKernel := jetF54SamplingKernel D
  let H := packet7C3NativeOrdinaryHistory D g
  let seed := packet7C3SampledOrdinarySeed D (ν g) (1 + nativeStepRatio D g 0)
  have hb (k : ℕ) : bulk D ν g k = G.flowInput D.shell H seed k := by
    rw [bulk_eq_flowInput_reference]
    simp only [JetKernelIntegration.flowInput]
    congr 1
    exact coefficientRgReferenceSampler_flow D G H seed k
  have hFlow : bulk D ν g (j+1) = C.add ((K.normalize ζ).trim D.shell (j+1)) := by
    rw [hb (j+1), JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow_succ]
    change _ = C.add (((G.integration j (bulk D ν g j)).normalize ζ).trim D.shell (j+1))
    rw [hb j]
    congr 1
    apply JetKernel.ext_value
    funext f a x
    simp [C, H, packet7C3NativeOrdinaryHistory, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hC : C.FiniteAt κ ρ s :=
    (jetLocalQuartic_isOnsite _ _).finiteAt_of_degree_bound 4
      (fun f hf a x => by
        simp [jetLocalQuartic, JetKernel.onsite, show f ≠ 4 by omega]) κ ρ s
  rw [hFlow, hC.symbol_add hT hκ.le hρ hs,
    criticalF54_trim_symbol_eq_sub_adapted D (j+1) hK hκ hρ hs hT n α u hu,
    packet7W4_localize_normalized_readout, JetKernel.symbol_normalize, JetKernel.symbol_normalize,
    ← mul_sub, add_comm]

/-- A conserved ordinary step on L4's derivative-labelled seed track.
The same weighted carry and Wick rows read the untrimmed kernel and propagate
the sampled receiving invariant through the trim and prescribed atoms. -/
theorem packet9RouteB_derivativeOrdinarySymbol_succ_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (ν : ℂ → OrdinaryEndpoint) (v : NativePositionWords packet9RouteBDerivativeSeedBase.2),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let base := packet9RouteBDerivativeSeedBase
      let labels k := (nativePositionTrackLabels base k).2
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let R := ((2 : ℝ)^j)⁻¹
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let B := bulk D ν g j
      let K := G.integration j B
      let ζ := nativeDivisor D g (j+1)
      let t := infraredScale D.shell (j+1)
      let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
      let f := (labels j).degree 0
      let col := (labels j).colors 0
      let dirs := (labels j).directions 0
      let deg := nativePositionOrdinaryUntrimmedDegree f col
      let outCol := nativePositionOrdinaryUntrimmedColors f col
      let outDirs := nativePositionOrdinaryUntrimmedDirections f col dirs
      let F := nativePositionOrdinaryUntrimmedRows f col D g j dirs (Y j 0)
      ∀ {κ A κK ρK c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        0 < κK → 0 < ρK → (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρK) ≤ 1 →
        ‖z j‖ ≤ 1/2 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 →
        (let E := nativeJetPlaneFamilyMass f κ A R R dirs (Y j 0)
         E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
        JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
          κK (infraredScale D.shell j) c₁ cΓ →
        B.ExactMomentumSupport (jetEnlargedSamplingRadius D j) →
        B.FiniteAt κK ρK (infraredScale D.shell j) →
        (c₁ / cΓ) * (B.normAt κK ρK (infraredScale D.shell j)).toReal ≤ 1 →
        B.ReferenceFlavorNeutral →
        K.FiniteAt κK ρK t → (K.normalize ζ).FiniteAt κK ρK t →
        ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK t →
        (∀ l, PlaneFlavourNeutral D (col l) ∨ Y j 0 l = 0) →
        PlaneLeafSymbolInv D f col dirs (Y j 0) j c B →
        PlaneLeafSymbolInv D deg outCol outDirs F j c K ∧
        PlaneLeafSymbolInv D ((labels (j+1)).degree 0) ((labels (j+1)).colors 0)
          ((labels (j+1)).directions 0) (Y (j+1) 0) (j+1) c (bulk D ν g (j+1)) := by
  classical
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hSize⟩ := selectedPositionOrdinaryUntrimmed_sizeData_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hMass⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  let a := 2 * planeRhoFloor support
  have ha : 0 < a := mul_pos (by norm_num) (planeRhoFloor_pos support)
  have ha' : planeRhoFloor support ≤ a := by dsimp [a]; linarith [planeRhoFloor_pos support]
  refine ⟨θ, Γ, min κ₁ κ₂, a, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    lt_min hκ₁ hκ₂, ha, ?_⟩
  intro i g j ν v D z base labels Y R sampling G B K ζ t c f col dirs deg outCol outDirs F
    κ A κK ρK c₁ cΓ hκ hcap hΓA hA4 hΓ4 hκK hρK hreserve hz hζ hζsmall hActivity
    S hExact hB hsmall hBNeutral hK hKN hTrim hNeutral hIncoming
  let : JetSamplingKernel := jetF54SamplingKernel D
  let : Countable ((nativePositionTrackLabels base j).1 0) := packet9RouteB_derivativeTrackLabels_countable j 0
  have hDirs := nativePositionTrackLabels_directions_length_le_two base
    packet9RouteB_derivativeSeedBase_directions_le_two
  have hpos := (labels j).positive 0
  have heven := (labels j).even 0
  have hdeg (l) : 2 ≤ f l := by
    obtain ⟨k,hk⟩ := heven l
    have hl := hpos l
    change f l = _ at hk
    change 0 < f l at hl
    omega
  obtain ⟨hP, hW, hHint⟩ := hSize i g j hz κ hκ.le (hcap.trans (min_le_left ..))
    f col dirs (Y j 0) hpos heven (hDirs j 0) a A ha'
    (le_trans (by gcongr; exact le_max_left Γ₁ Γ₂) hΓA) hA4
    ((le_max_left Γ₁ Γ₂).trans hΓ4) hActivity.1
    (le_trans (by gcongr; exact le_max_left θ₁ θ₂) hActivity.2)
  let (l : (nativePositionTrackLabels base j).1 0) : IsFiniteMeasure (Y j 0 l).variation := hP.1 l
  have hFNeutral := nativePositionOrdinaryUntrimmed_neutral_of_historyMass P i g j f col dirs (Y j 0)
    hz hNeutral (fun m r factor => hHint m r 0 factor)
  have hInv := planeLeafSymbolInv_untrimmedIntegration_of_sizeData P i g z j f col dirs (Y j 0)
    hdeg heven B S hκK hρK hB hExact hBNeutral hIncoming hP hW rfl hz
    (fun m r => hHint m r 0 1) hNeutral hreserve hsmall
  refine ⟨hInv, ?_⟩
  have hA' : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hΓA
  have hWmass := hMass i g j hz κ hκ.le (hcap.trans (min_le_right ..)) f col dirs (Y j 0)
    hpos heven (hDirs j 0) a A ha (ha.trans_le hA') (le_trans (by gcongr; exact le_max_right Γ₁ Γ₂) hΓA)
    hA4 ((le_max_right Γ₁ Γ₂).trans hΓ4) hActivity.1
    (le_trans (by gcongr; exact le_max_right θ₁ θ₂) hActivity.2)
  have hR : 0 < R := by dsimp [R]; positivity
  have hCarry : nativeJetPlaneFamilyMass f κ a R R dirs (Y j 0) ≤
      nativeJetPlaneFamilyMass f κ A R R dirs (Y j 0) := by
    unfold nativeJetPlaneFamilyMass
    apply ENNReal.tsum_le_tsum
    intro l
    gcongr
  have hFmass : nativeJetPlaneFamilyMass (m := 0) deg κ a R R outDirs F < ⊤ := by
    unfold nativeJetPlaneFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hCarry.trans_lt hActivity.1, hWmass⟩
  have hOutDirs (l) (k : Fin (deg l)) : (outDirs l k).length ≤ 2 := by
    cases l with
    | inl l => exact hDirs j 0 l k
    | inr l =>
      let p := l.2.val.pick (.inr (.inr k))
      exact hDirs j 0 (l.1.2 p.1) p.2
  let rate := 2 * infraredScale D.shell (j+1)
  let Cscale := max 1 (planeSlotConst D * (2 * D.shell.dStar.val))
  have hRs : planeSlotConst D * rate ≤ Cscale * (R/2) := by
    calc
      _ = (planeSlotConst D * (2 * D.shell.dStar.val)) * (R/2) := by
        unfold rate R infraredScale
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (half_pos hR).le
  have hCscale : Cscale^2 ≤ a/2 := by
    apply planeSlotConst_selected_sq_le P i
    dsimp [a]
    linarith
  have hRate : 0 < rate := mul_pos zero_lt_two (div_pos D.shell.dStar.property (by positivity))
  have hKNeutral : K.ReferenceFlavorNeutral :=
    sourceRGGaussianStep_referenceFlavorNeutral D (criticalComplexShells D z true) j hBNeutral
  let seed := packet7C3SampledOrdinarySeed D (ν g) (1 + z 0)
  have hFlow (k : ℕ) : bulk D ν g k =
      @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
        G D.shell (packet7C3NativeOrdinaryHistory D g) seed k := by
    rw [bulk_eq_flowInput_reference]
    simp only [JetKernelIntegration.flowInput]
    congr 1
    exact coefficientRgReferenceSampler_flow D G (packet7C3NativeOrdinaryHistory D g) seed k
  rw [hFlow (j+1)]
  change (G.integration j (bulk D ν g j)).FiniteAt κK ρK t at hK
  change ((G.integration j (bulk D ν g j)).normalize ζ).FiniteAt κK ρK t at hKN
  change (((G.integration j (bulk D ν g j)).normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK t at hTrim
  change (G.integration j (bulk D ν g j)).ReferenceFlavorNeutral at hKNeutral
  change PlaneLeafSymbolInv D deg outCol outDirs F j c (G.integration j (bulk D ν g j)) at hInv
  rw [hFlow j] at hK hKN hTrim hKNeutral hInv
  have hh := routeB_planeLeafSymbolInv_seededOrdinaryHistory_succ_of_untrimmed (labels j) D g 1 j
    (Y j) seed hκ ha hR hRate.le (le_max_left ..) hRs hCscale le_rfl hκK hρK
    hKNeutral hζ hζsmall hK hKN hTrim hOutDirs hFNeutral hFmass hInv
  simpa only [labels, Y, c, G, z, nativePositionTrackLabels,
    nativePositionPlaneTrack, Nat.zero_add] using hh

/-- The ordinary component of the exact sign-corrected prefix.
Changing the UV source endpoint and the source contacts leaves the ordinary
recursion determined by the same ordinary endpoint, history and pairing. -/
theorem packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    ∀ j,
      Q.sourcePrepared j [] = (bulk D (fun _ => ν) g j).value ∧
      orderedField (Q.paired j) (Q.sourcePrepared j) [] =
        ((sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)).integration j
          (bulk D (fun _ => ν) g j)).value := by
  intro D Z Q ν hRatio j
  let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g c F hfin)).toPrimitive
  have hPrefix (k : ℕ) : Q.ordinaryPrefix k = X.ordinaryPrefix k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Item5PrimitivePrefix.ordinaryPrefix, ih]
      rfl
  have hPrep (k : ℕ) : Q.sourcePrepared k [] = X.sourcePrepared k [] := by
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
      Item5PrimitivePrefix.state, hPrefix]
    rfl
  have hBulk := (hPrep j).trans
    (routeBRestoredInitialOrdinaryQuartic_preparedOrdinary_eq_bulk A band g c F hfin hRatio j)
  refine ⟨hBulk, ?_⟩
  let K := physicalKernelChart A false
  have hInput : K.input (Q.state j).1 (Q.ordinaryPrefix j) = bulk D (fun _ => ν) g j := by
    apply JetKernel.ext_value
    exact hBulk
  have hPair : Q.paired j =
      sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) := by
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A band g c F hfin j (hRatio j)).1
  rw [Q.orderedField_nil_eq_ordinaryIntegration]
  change ((jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
    (K.input (Q.state j).1 (Q.ordinaryPrefix j))).value = _
  rw [hInput]
  exact congrArg JetKernel.value (canonicalIntegration_congr_step j hPair _)

/-- The conserved ordinary Fourier summand on the exact restored
lattice prefix. Its value is the actual untrimmed coefficient with the 
Taylor symbol subtracted and the prescribed receiving quartic added. -/
theorem packet9RouteB_allOrderOrdinary_hasSum_receivingContacts_of_finiteAt
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) (hfin) (j n : ℕ)
    (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν (f : ℕ) (a : Fin f → Bool × Bool) :=
      if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)
    let K := G.integration j (bulk D (fun _ => ν) g j)
    let s := infraredScale D.shell (j+1)
    let ζ := nativeDivisor D g (j+1)
    let L := JetKernel.localize D.shell.p s (K.localReadout s)
    let C := jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    (bulk D (fun _ => ν) g (j+1)).FiniteAt κ ρ s →
    (K.normalize ζ).FiniteAt κ ρ s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κ ρ s →
    SourceRGPhysicalMomenta D (j+1) α u →
    HasSum (fun y : (Fin (n+2) → JetMultiIndex) × RGAnchoredPositionTuple (n+1) =>
      Q.sourcePrepared (j+1) [] (n+2) (fun i => (α i,y.1 i)) y.2.val *
        (jetSymbolPhase α u y.2.val * jetWordMultiplier α y.1 u))
      (ζ⁻¹ ^ ((n+2)/2) * (K.symbol (n+1) α u - L.symbol (n+1) α u) +
        C.symbol (n+1) α u) := by
  intro D Z Q ν sampling G K s ζ L C hRatio hBulk hK hTrim hu
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hQ := (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g c F hfin hRatio (j+1)).1
  have hRead := packet9RouteB_bulk_ordinaryReceivingSymbol_of_finiteAt D g (fun _ => ν) j n α u
    hκ hρ hK hTrim hu
  rw [hQ, ← hRead]
  exact finiteSymbolHasSum hBulk hκ.le hρ hs n α u

/-- The conserved zero-source specialization of the incoming Fourier read.
The signed native receiving invariant supplies the contact-corrected value.
The setwise grouping read and the exterior projection put it on the exact
incoming test and field-factorial convention. -/
theorem packet9RouteB_ordinaryIncoming_conserved_of_symbolInv_and_groupedRead
    (D : AdaptedInfraredCutoffData) (j n : ℕ)
    {I : Type*} (deg : I → ℕ) (colour : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2)) (rows : ∀ l, VM (deg l) 0)
    (K : JetKernel D.shell.p) (Q : SourceWord → Raw) (hQ : Q [] = K.value)
    (B : SelectedPlaneWords) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s)
    (hInv : PlaneLeafSymbolInv D deg colour dirs rows j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) K)
    (hBand : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell j)
    (hCons : (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0)
    (hB : ∀ β, IsFiniteMeasure (B (n+2) 0 β Fin.elim0).variation)
    (hGroup : HasSum (fun l => planeLabelTerm D deg colour dirs rows (n+2) l α u)
      (receiverAction D B Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u))) :
    let f := n+2
    let P : SelectedPlaneWords := fun f m β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f m (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    let e := nativeUVC3LatticeSlots f 0 (by omega)
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+0-1) =>
      let x : Fin f ⊕ Fin 0 → Pt := y.2.val ∘ e.symm
      Q [] f (fun l => (α l,y.1 l)) (x ∘ Sum.inl) *
        (jetSymbolPhase α u (x ∘ Sum.inl) * jetWordMultiplier α y.1 u))
      ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ) *
        ∑ δ : Fin f → JetMultiIndex,
          let β l := routeBVacuumJetLegEquiv D (α l, δ l)
          receiverLeaf D (P f 0 β Fin.elim0) (selectedPlaneDirections ∘ β)
            (planeRetainedMomenta α u)) := by
  intro f P e
  let χ (l : Fin f) := (planeColourOfLabel D (α l)).1
  let τ (l : Fin f) := !(planeColourOfLabel D (α l)).2
  have hLeg (δ : Fin f → JetMultiIndex) (l : Fin f) :
      routeBVacuumJetLegEquiv D (α l, δ l) = ((χ l, τ l), δ l) := by
    change (((planeColourOfLabel D (α l)).1,
      Equiv.swap true false (planeColourOfLabel D (α l)).2), δ l) = _
    cases h : (planeColourOfLabel D (α l)).2 <;> simp [χ, τ, h]
  have hColour : (fun l => (χ l, !τ l)) = planeColourOfLabel D ∘ α := by
    funext l
    simp [χ, τ, Function.comp_apply]
  have hProj := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D B Fin.elim0
    χ τ (planeRetainedMomenta α u) hB
  simp_rw [hLeg]
  change HasSum _ ((f.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ) * _)
  rw [show (∑ δ : Fin f → JetMultiIndex,
      receiverLeaf D (P f 0 (fun l => ((χ l, τ l), δ l)) Fin.elim0)
        (selectedPlaneDirections ∘ fun l => ((χ l, τ l), δ l)) (planeRetainedMomenta α u)) =
      (f.factorial : ℂ)⁻¹ * receiverAction D B Fin.elim0
        (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u) from hColour ▸ hProj]
  have hFac : (f.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero f)
  have hCancel (r : ℂ) : (f.factorial : ℂ) * (packet7C3SeedPhysicalFactor D f : ℂ) *
      ((f.factorial : ℂ)⁻¹ * r) = (packet7C3SeedPhysicalFactor D f : ℂ) * r := by
    calc
      _ = ((f.factorial : ℂ) * (f.factorial : ℂ)⁻¹) *
          ((packet7C3SeedPhysicalFactor D f : ℂ) * r) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hFac, one_mul]
  rw [hCancel]
  rw [← (hInv n α u hBand hCons).unique
    (hGroup.mul_left (packet7C3SeedPhysicalFactor D f : ℂ))]
  have hPin (y : RGAnchoredPositionTuple (n+1)) : (y.val ∘ e.symm) ∘ Sum.inl = y.val := by
    funext l
    exact congrArg y.val (Fin.ext rfl)
  exact (finiteSymbolHasSum hK hκ hρ hs n α u).congr_fun fun y => by
    rw [hQ, hPin]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

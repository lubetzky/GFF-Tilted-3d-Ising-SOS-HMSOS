-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryContactDifference
import all TiltedIsing.Impl.RG.RouteBReferenceOrdinaryContactFinite
import all TiltedIsing.Impl.RG.RouteBReferenceDerivativeMatchedTrack
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedPreparedSuccessor
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeContactTrack
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryIncoming
import TiltedIsing.Impl.RG.RouteBReferenceGroupedOrdinaryFourier
import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreMass
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryContactAction
import TiltedIsing.Impl.RG.RouteBReferenceIncomingOrdinaryRaw
import TiltedIsing.Impl.RG.RouteBReferenceOutgoingReceiverFourier
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFixedPrice
import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference
import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.RouteBReferenceBulkReceivingFinite
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero
import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.PlaneTrimLabel

/-! # Ordinary receiving contacts on the selected route B prefix -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

private theorem ordinaryRawSymbol_of_conservedRows
    (A : AdaptedInfraredCutoffData) (g band : ℝ)
    (Q : Item5PrimitivePrefix (physicalKernelChart A false))
    (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (U V : SelectedPlaneWords) (he : Even (n+2))
    {κ ρ Ci Cg Cp x : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg)
    (hGram : 4*(Real.sqrt Cg/ρ) ≤ 1/4) (hMargin : 2*(Ci/Cg)*x < 1) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let R := infraredScale D.shell (j+1)
    let K := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
      ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val) (Q.ordinaryPrefix j))
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    PhysicalT2SourceCovariant D.shell.p (Q.sourcePrepared j) →
    (∀ l, momentumNorm (D.A (u l)) < 2 * R) →
    (∑ l, referenceFlavorCharge (α l)) = 0 →
    (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 →
    (∀ e f (a : Fin f → JetLeg) z,
      (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → Q.sourcePrepared j e f a z = 0) →
    Packet9RouteBPreparedIncomingOnBand D j band 0 (Q.sourcePrepared j) (routeBReceiverAlternated U) →
    (∀ {m : ℕ} (c : Fin m → Fin 3),
      Summable (correctionSectorRow (Q.sourcePrepared j) c κ ρ (infraredScale D.shell j))) →
    (∑' v, correctionSectorRow (Q.sourcePrepared j) (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x →
    (∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ U q.1 0 q.2.1 q.2.2 = 0) →
    (∀ β : ReceiverLegs (n+2),
      (∑' d : SelectedPlaneShape (m := 0) β,
        (selectedPlaneOccurrenceRow d D g j U Fin.elim0 (.inl ⟨0,by omega⟩)).variation Set.univ) ≠ ⊤) →
    (∀ (β : ReceiverLegs (n+2)) E, MeasurableSet E →
      HasSum (fun d : SelectedPlaneShape (m := 0) β =>
        selectedPlaneOccurrenceRow d D g j U Fin.elim0 (.inl ⟨0,by omega⟩) E) (V (n+2) 0 β Fin.elim0 E)) →
    (∀ (β : ReceiverLegs (n+2)) (d : SelectedPlaneShape (m := 0) β) (H : histories d),
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d) d.pick
          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d U Fin.elim0)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    Q.paired j = G →
    SourceMergerRowBounds (sourceRGRescaledPairing (Q.paired j) (infraredScale D.shell j))
      κ (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun z : Pt => ‖G.value (a,z) (b,0)‖)) →
    K.symbol (n+1) α u = (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
      receiverAction D V Fin.elim0 (planeColourOfLabel D ∘ α) (planeRetainedMomenta α u) := by
  intro D G R K hz hCov hu hCharge hCons hRawNeutral hIncoming hSectors hOrd
    hNeutralU hShape hSet hInt hPair hRows hLine
  have hTotal : (∑ l, infraredPhysicalMomenta D.shell.p α u l) +
      ∑ l : Fin 0, (Fin.elim0 : Fin 0 → ℝ × ℝ) l = 0 := by simpa using hCons
  have hRec : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α u l) +
      ∑ l : Fin 0, (Fin.elim0 : Fin 0 → ℝ × ℝ) l) := by
    rw [hTotal]
    exact ⟨0,0,by ext <;> simp⟩
  have hRowsG : SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j))
      κ (infraredScale D.shell j) Ci Cg Cp := by
    rw [← hPair]
    exact hRows
  have hOut := packet9RouteB_orderedFieldFourier_hasSum_receiver A g j 0 band
    (by omega : 2 ≤ n+2) he (le_refl 0) α u Fin.elim0 Fin.elim0 U V
    hz hCov hu hCharge (fun l => l.elim0) hRawNeutral hIncoming
    hκ hρ hCi hCg hGram hMargin hSectors hOrd
    (fun f m β col _ _ hm hN => by
      obtain rfl : m = 0 := by omega
      exact (hNeutralU ⟨f,β,col⟩).resolve_left hN)
    hShape hSet (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
    (fun d => hInt d.1 d.2) hRowsG hLine hRec
  have hEta : (fun l : Fin 0 =>
      referenceWickCenterMomentum ((Fin.elim0 : Fin 0 → ℝ × ℝ) l)) =
      (Fin.elim0 : Fin 0 → Plane) := funext fun l => l.elim0
  dsimp only [D] at hCons
  simp only [List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hCons,
    ite_true, Finset.prod_empty, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, hEta] at hOut
  apply packet9RouteB_ordinaryRawSymbol_of_outgoingFourier A Q j n α u V
  rw [hPair]
  exact hOut

private theorem ordinaryContacts_of_bulkBounds_and_preparedSymbol
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (F : RouteBReferenceOrders) hfin (ν' : ℂ → OrdinaryEndpoint)
    (C : JetFlowConstants) (hGram : 50 * Real.sqrt C.cΓ ≤ C.ρ) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let ν : OrdinaryEndpoint := fun f a =>
      if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
        routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    ν = ν' g →
    (∀ j,
      let σ := infraredScale D.shell j
      let J := bulk D ν' g j
      ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
      nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
      SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D (nativeStepRatio D g) true j) ∧
      J.FiniteAt C.κ C.ρ σ ∧ (C.c₁/C.cΓ) * (J.normAt C.κ C.ρ σ).toReal ≤ 1/2) →
    ∀ (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ) (V : SelectedPlaneWords),
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
        ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
          (Q.ordinaryPrefix j))
      let R := infraredScale D.shell (j+1)
      let ℓ := (Q.history (j+1)).1
      let L := JetKernel.localize D.shell.p R (B.localReadout R)
      let N := JetKernel.localize D.shell.p R ⟨ℓ.1,ℓ.2.1,0⟩
      let Q4 := JetKernel.localize D.shell.p R ⟨0,0,ℓ.2.2⟩
      let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2)
      let μ := planeRetainedMomenta α u
      let γ := planeColourOfLabel D ∘ α
      let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
      (∀ l, momentumNorm (D.A (u l)) < 2 * R) →
      (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 →
      B.symbol (n+1) α u = p * receiverAction D V Fin.elim0 γ μ →
      ((bulk D ν' g (j+1)).symbol (n+1) α u =
        p * receiverAction D (prepared D g (j+1) V) Fin.elim0 γ μ) →
      (∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ B.FiniteAt κ ρ R ∧
        (B.trim D.shell (j+1)).FiniteAt κ ρ R) ∧
      w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + Q4.symbol (n+1) α u =
        p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ := by
  intro D Z Q ν hν hAt j n α u V B R ℓ L N Q4 w μ γ p hu hCons hRawSymbol hPrepared
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_,hSharp⟩ := compactDiagonal_gramReserves hρ hGram
  have hz k : ‖nativeStepRatio D g k‖ ≤ 1/201 := (hAt k).1
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k => exact (hAt (k+1)).2.1
  let G := sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)
  let K := G.integration j (bulk D ν' g j)
  have hRaw : B = G.integration j (bulk D (fun _ => ν) g j) :=
    ordinaryContact_rawIntegration_eq_of_ratio A band g c F hfin hRatio j
  have hBK : B = K := hRaw.trans (congrArg
    (fun endpoint : OrdinaryEndpoint => G.integration j (bulk D (fun _ => endpoint) g j)) hν)
  let ζ := nativeDivisor D g (j+1)
  have hζ : ζ ≠ 0 := (hAt (j+1)).2.1
  have hζb : ‖ζ‖ ≤ 2 := by
    change ‖nativeDivisor D g (j+1)‖ ≤ 2
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith [hz (j+1)])
  have hFin : K.FiniteAt C.κ C.ρ R ∧
      (K.normalize ζ).FiniteAt C.κ C.ρ R ∧
      ((K.normalize ζ).trim D.shell (j+1)).FiniteAt C.κ C.ρ R := by
    have h := routeB_bulk_integration_finiteAt_succ_of_bounds D ν' g j C.κ C.ρ C.c₁ C.cΓ
      C.κ_pos hρ C.c₁_pos C.cΓ_pos ((hz (j+1)).trans (by norm_num)) hSharp
      (hAt j).2.2.2.1.1.2.some (hAt j).2.2.2.2.1 (hAt (j+1)).2.2.2.2.1
      ((hAt j).2.2.2.2.2.trans (by norm_num))
    exact h
  have hR : 0 ≤ R := div_nonneg D.shell.dStar.property.le (by positivity)
  obtain ⟨hBF,hBT⟩ := ordinaryContact_trim_finiteAt_of_normalized D.shell B K (j+1)
    hBK hρ.le hR hζ hζb hFin.1 hFin.2.2
  refine ⟨⟨C.κ,C.ρ/2,C.κ_pos,half_pos hρ,hBF,hBT⟩,?_⟩
  have hNorm : ((G.integration j (bulk D (fun _ => ν) g j)).normalize ζ).FiniteAt C.κ C.ρ R := by
    rw [hν]
    exact hFin.2.1
  have hTrim : (((G.integration j (bulk D (fun _ => ν) g j)).normalize ζ).trim D.shell
      (j+1)).FiniteAt C.κ C.ρ R := by
    rw [hν]
    exact hFin.2.2
  refine packet9RouteB_ordinaryContactDifference_of_receivingRead A band g c F hfin j n α u V
    C.κ_pos hρ hRatio hNorm hTrim hu hCons hRawSymbol ?_
  change (bulk D (fun _ => ν) g (j+1)).symbol (n+1) α u = _
  rw [hν]
  exact hPrepared

private theorem ordinaryBulk_eq_of_endpoint_at
    (D : AdaptedInfraredCutoffData) (ν₁ ν₂ : ℂ → OrdinaryEndpoint) (g : ℂ)
    (h : ν₁ g = ν₂ g) :
    bulk D ν₁ g = bulk D ν₂ g := by
  unfold bulk
  rw [h]

/-- The derivative ordinary track supplies the contact difference and both
finiteness clauses on one coupling disc for the selected member and band. -/
theorem packet9RouteB_selectedOrdinaryContacts_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
      ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ}
        {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ band : ℝ, 0 < band → 2*band < Real.pi →
        ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
          let A := movingNativeChart (P.O i.1 i.2)
          let D := packet7C3SelectedChart P i
          ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
          let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
          let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
          ∀ (j n : ℕ) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
              (V : SelectedPlaneWords), Even (n+2) →
              letI : JetSamplingKernel := jetF54SamplingKernel D
              let B := (jetKernelCanonicalIntegration (fun _ => Q.paired j)).integration j
                ((physicalKernelChart A false).input (j := j) (fun i => Q.history i.val)
                  (Q.ordinaryPrefix j))
              let R := infraredScale D.shell (j+1)
              let ℓ := (Q.history (j+1)).1
              let L := JetKernel.localize D.shell.p R (B.localReadout R)
              let N := JetKernel.localize D.shell.p R ⟨ℓ.1,ℓ.2.1,0⟩
              let C := JetKernel.localize D.shell.p R ⟨0,0,ℓ.2.2⟩
              let w := ((1 + (Q.history (j+1)).2)⁻¹) ^ ((n+2)/2)
              let μ := planeRetainedMomenta α u
              let γ := planeColourOfLabel D ∘ α
              let p := (packet7C3SeedPhysicalFactor D (n+2) : ℂ)
              (∀ l, momentumNorm (D.A (u l)) < 2 * R) →
              (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 →
              B.symbol (n+1) α u = p * receiverAction D V Fin.elim0 γ μ →
              (∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ B.FiniteAt κ ρ R ∧
                (B.trim D.shell (j+1)).FiniteAt κ ρ R) ∧
              w * (N.symbol (n+1) α u - L.symbol (n+1) α u) + C.symbol (n+1) α u =
                p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ := by
    obtain ⟨ST,hST,HT⟩ := packet9RouteB_selectedDerivativeContactTrack_of_proposition10 support hsupport hPrinted
    obtain ⟨SF,hSF,HF⟩ := packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
    obtain ⟨SG,hSG,HG⟩ := packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
    obtain ⟨SL,hSL,HL⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
    let S := min (min ST SF) (min SG SL)
    refine ⟨S,lt_min (lt_min hST hSF) (lt_min hSG hSL),?_⟩
    intro W b s P hs band hb hπ
    have hs' : (s.val ≤ ST ∧ s.val ≤ SF) ∧ s.val ≤ SG ∧ s.val ≤ SL := by
      simpa only [S, le_min_iff] using hs
    obtain ⟨κM,hκM,θ,hθ,ΓM,_,HMatch⟩ :=
      derivativeTrackReceiver_of_activity P packet9RouteBDerivativeSeedBase
        packet9RouteB_derivativeSeedBase_directions_le_two (fun j => packet9RouteB_derivativeTrackLabels_countable j 0)
    obtain ⟨t,ΓT,κT,ht,hΓT,hκT,HGenerate⟩ := packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum P
    obtain ⟨κI,hκI,HIntegrable⟩ := packet9RouteB_historyIntegrable_of_jointDegreeSums P
    let cap := min κM (min κT κI)
    obtain ⟨κ,hκ,hcap,ρ,hρone,hΓ,dT,Bd,hdT,hBd,HTrack⟩ :=
      HT P hs'.1.1 band cap (max ΓM ΓT) hb hπ (lt_min hκM (lt_min hκT hκI))
    obtain ⟨κF,ρF,Ci,Cg,Cp,x,dF,hκF,hρF,hCi,hCg,_,hdF,hGram,hMargin,HFixed⟩ :=
      HF P hs'.1.2 band hb hπ
    obtain ⟨dG,hdG,HGuard⟩ := HG P hs'.2.1 band hb hπ
    obtain ⟨r,M,hr,hM,HLinear⟩ := HL P hs'.2.2
    obtain ⟨Kc,dL,hdL,_,hGramL,HBounds⟩ :=
      packet8Density_selectedSampledBulkBounds_of_linearHistory P one_pos hr hM.le HLinear
    let cost := max θ t
    have hCost : 0 < cost := hθ.trans_le (le_max_left ..)
    let d := min (min dT dF) (min (min dG dL) ((1/2)/(cost*Bd)))
    have hd : 0 < d := lt_min (lt_min hdT hdF)
      (lt_min (lt_min hdG hdL) (div_pos (by norm_num) (mul_pos hCost hBd)))
    have hρ : 0 < ρ := zero_lt_one.trans_le hρone
    have hρK : 0 < Kc.ρ := zero_lt_one.trans_le Kc.rho_ge_one
    have hMK : 20 * Real.sqrt ΓM ≤ ρ :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ΓM ΓT)) (by norm_num)).trans hΓ
    have hTK : 16 * Real.sqrt ΓT ≤ ρ :=
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 20) (Real.sqrt_nonneg ΓT)).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right ΓM ΓT)) (by norm_num)).trans hΓ)
    refine ⟨d,hd,?_⟩
    as_aux_lemma =>
      intro i g hg A D F hfin c hPin Z Q j n α u V he B R ℓ L N C w μ γ p hu hCons hRaw
      let : JetSamplingKernel := jetF54SamplingKernel D
      have hg' : (‖g‖ < dT ∧ ‖g‖ < dF) ∧
          (‖g‖ < dG ∧ ‖g‖ < dL) ∧ ‖g‖ < (1/2)/(cost*Bd) := by
        simpa only [d, lt_min_iff] using hg
      have hgL : ‖(g : ℂ)‖ < dL := by simpa only [Complex.norm_real] using hg'.2.1.2
      have hAt := HBounds i (g : ℂ) hgL
      let J := bulk D (selectedOrdinaryUVEndpoint P i) g
      let G := sourceRGIntegration D (criticalComplexShells D (nativeStepRatio D g) true)
      let K := G.integration j (J j)
      have hz k : ‖nativeStepRatio D g k‖ ≤ 1/201 := (hAt k).1
      have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
        cases k with
        | zero => simp [routeBReferenceIncoming]
        | succ k => exact (hAt (k+1)).2.1
      let ν : OrdinaryEndpoint := fun f a =>
        if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
          routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
        else 0
      have hν : ν = selectedOrdinaryUVEndpoint P i g :=
        packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV P i g F _ hPin
      have hBulk : bulk D (fun _ => ν) g = J :=
        ordinaryBulk_eq_of_endpoint_at D (fun _ => ν) (selectedOrdinaryUVEndpoint P i) g hν
      have hValue (k : ℕ) : Q.sourcePrepared k [] = (J k).value := by
        as_aux_lemma =>
          have h := (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g c F hfin hRatio k).1
          change Q.sourcePrepared k [] = (bulk D (fun _ => ν) g k).value at h
          rw [hBulk] at h
          exact h
      have hBK : B = K := by
        as_aux_lemma =>
          have h := ordinaryContact_rawIntegration_eq_of_ratio A band g c F hfin hRatio j
          change B = G.integration j (bulk D (fun _ => ν) g j) at h
          rw [hBulk] at h
          exact h
      have hPrepared :
          (J (j+1)).symbol (n+1) α u = p * receiverAction D (prepared D g (j+1) V) Fin.elim0 γ μ := by
        by_cases hCharge : (∑ l, referenceFlavorCharge (α l)) = 0
        swap
        · have hKN : K.ReferenceFlavorNeutral := sourceRGGaussianStep_referenceFlavorNeutral D
            (criticalComplexShells D (nativeStepRatio D g) true) j
            (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g j)
          exact packet9RouteB_preparedOrdinarySymbol_of_charged D g (j+1) n B (J (j+1)) V α u
            (hBK.symm ▸ hKN) (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g (j+1)) hCharge hRaw
        · as_aux_lemma =>
            obtain ⟨v,_,_,hRun⟩ := HTrack i g hg'.1.1 F hfin c hPin
            let base := packet9RouteBDerivativeSeedBase
            let Y := nativePositionPlaneTrack base D g 1 0 v
            let labels (k : ℕ) := (nativePositionTrackLabels base k).2
            let scale (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
            let dirs (k : ℕ) := nativePositionTrackLabels_directions_length_le_two base
              packet9RouteB_derivativeSeedBase_directions_le_two k 0
            let (k : ℕ) : Countable ((nativePositionTrackLabels base k).1 0) :=
              packet9RouteB_derivativeTrackLabels_countable k 0
            have hBound (k : ℕ) : nativeJetPlaneFamilyMass ((labels k).degree 0) κ ρ (scale k) (scale k)
                ((labels k).directions 0) (Y k 0) ≤ ENNReal.ofReal (Bd*‖g‖) := (hRun k).1
            have hMass k := (hBound k).trans_lt ENNReal.ofReal_lt_top
            obtain ⟨U,hU,hPrice⟩ := (hRun j).2.2.2.2.2
            obtain ⟨UN,hUN,_⟩ := (hRun (j+1)).2.2.2.2.2
            have hSmall : cost * (Bd*‖g‖) < 1/2 := by
              have h := (lt_div_iff₀ (mul_pos hCost hBd)).mp hg'.2.2
              simpa only [mul_assoc, mul_comm ‖g‖ (cost*Bd)] using h
            have htSmall : t * (Bd*‖g‖) < 1/2 :=
              (mul_le_mul_of_nonneg_right (le_max_right θ t) (by positivity)).trans_lt hSmall
            have hθSmall : ENNReal.ofReal θ * nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ
                (scale j) (scale j) ((labels j).directions 0) (Y j 0) ≤ 1/2 := by
              refine (mul_le_mul' le_rfl (hBound j)).trans ?_
              rw [← ENNReal.ofReal_mul hθ.le]
              calc
                _ ≤ ENNReal.ofReal (1/2 : ℝ) := ENNReal.ofReal_le_ofReal
                  ((mul_le_mul_of_nonneg_right (le_max_left θ t) (show 0 ≤ Bd*‖g‖ by positivity)).trans hSmall.le)
                _ = _ := by norm_num [ENNReal.ofReal_div_of_pos]
            obtain ⟨Wraw,hOcc,hSet,_⟩ := HGenerate i g κ ρ (Bd*‖g‖) j 0 hκ.le
              (hcap.trans ((min_le_right ..).trans (min_le_left ..))) ((hz j).trans (by norm_num))
              ((hz (j+1)).trans (by norm_num)) hρ hTK (by positivity) htSmall U hPrice
            have hGroup (k : ℕ) (T : SelectedPlaneWords) (hSetT :
                let tag (l : (nativePositionTrackLabels base k).1 0) : SectorWord 0 :=
                  let q := nativePositionGroupedWordIndex (labels k) (dirs k) l
                  ⟨q.1.val,q.2,Fin.elim0⟩
                ∀ q E, MeasurableSet E → HasSum (fun l : tag ⁻¹' {q} =>
                  (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) l.property) (Y k 0 l.val)) E)
                    (T q.1 0 q.2.1 q.2.2 E))
                (a : ℕ) (ha : Even (a+2)) (β : Fin (a+2) → Fin 4) (q : Fin (a+2) → ℝ × ℝ) :=
              packet9RouteB_groupedOrdinaryFullSymbol_hasSum (labels k) (Y k) (dirs k) D T ha (by omega)
                β q (scale k) κ (by dsimp [scale]; positivity) hκ
                (packet9RouteB_groupedOrdinaryFibre_spatial_lt_top (labels k) (dirs k) (Y k) κ ρ (scale k)
                  hρ (by dsimp [scale]; positivity) (hMass k))
                (packet9RouteB_groupedOrdinaryFibre_hasSum_of_sector (labels k) (dirs k) (Y k) T hSetT)
            have hIncoming :
                Packet9RouteBPreparedIncomingOnBand D j band 0 (Q.sourcePrepared j)
                  (routeBReceiverAlternated U) := by
              intro f m hf hef hm β q χ col hNeutral hBand hχ
              have hm0 : m = 0 := by omega
              subst m
              exact packet9RouteB_derivativeOrdinaryIncoming_of_groupedRead_and_exactSupport D j
                ((labels j).degree 0) ((labels j).colors 0) ((labels j).directions 0) (Y j 0)
                (J j) (Q.sourcePrepared j) (hValue j) U Kc.κ_pos.le hρK
                (div_pos D.shell.dStar.property (by positivity)) (hAt j).2.2.2.2.1
                (hRun j).2.2.2.2.1 (hRun j).2.2.2.1 (hGroup j U hU) f hf hef β q χ col hNeutral hBand
            let tag (l : (nativePositionTrackLabels base j).1 0) : SectorWord 0 :=
              let q := nativePositionGroupedWordIndex (labels j) (dirs j) l
              ⟨q.1.val,q.2,Fin.elim0⟩
            have hNeutralU := finiteWindowPreparedFibre_neutral_or_zero_of_setwise D tag (Y j 0)
              (fun q => U q.1 0 q.2.1 q.2.2) (hRun j).2.1 hU
            have hQ : Q = (packet9RouteBReferenceAllOrderRun A band g (-c) F hfin).toPrimitive :=
              congrArg Item5PrescribedExpansion.toPrimitive
                (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c F hfin)
            have hPair : Q.paired j = sourceRGShellPairing D
                (criticalComplexShells D (nativeStepRatio D g) true j) := by
              rw [hQ]
              exact (routeBOrientedTaylorRun_paired_eq_nativeShell A band g (-c) F hfin j (hRatio j)).1
            have hRawNeutral : ∀ e f (a : Fin f → JetLeg) x,
                (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → Q.sourcePrepared j e f a x = 0 := by
              rw [hQ]
              exact packet9RouteBReferenceAllOrderRun_prepared_neutral A band g (-c) F hfin
                (fun f m hf χ β col => RouteBReferenceOrders.neutral_of_pinnedViaUV hPin f m hf χ β col) hRatio j
            obtain ⟨⟨hRows⟩,hCov,hSectors,hOrd,_⟩ := HFixed i g hg'.1.2 F hfin c hPin j
            have hLine := (HGuard i g hg'.2.1.1 F hfin c hPin).2 j
            have hActivity (m : ℕ) (hm : m ≤ 0) :
                (∑' f, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
                  boundedSourceInputActivity 0 κ ρ 1 j U ⟨f,m,z⟩) < ⊤ := by
              obtain rfl : m = 0 := by omega
              exact hPrice.trans_lt ENNReal.ofReal_lt_top
            have hInt := HIntegrable i g j 0 κ ρ U hκ.le
              (hcap.trans ((min_le_right ..).trans (min_le_right ..))) hρ ((hz j).trans (by norm_num))
              hActivity (f := n+2) (n := 0)
            let qOcc (x : (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0) : SectorWord 0 :=
              ⟨x.2.1.val,x.2.2.1,x.1⟩
            let row (x : (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0) :=
              selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
            have hShape (β : ReceiverLegs (n+2)) :=
              generatedOccurrenceFibre_variation_lt_top (by omega : 0 < n+2) β Fin.elim0 row
                (finiteWindowPlaneFibre_variation_sum_lt_top_of_mass κ (3*ρ/4) (scale j) hκ.le
                  (by positivity) (by dsimp [scale]; positivity) qOcc (fun x => x.2.1.property)
                  (fun x => selectedPlaneDirections ∘ (qOcc x).2.1) row (fun _ => rfl) hOcc.1
                  ⟨n+2,β,Fin.elim0⟩)
            have hGenerated : B.symbol (n+1) α u = p * receiverAction D Wraw Fin.elim0 γ μ :=
              ordinaryRawSymbol_of_conservedRows A g band Q j n α u U Wraw he hκF.le hρF hCi.le hCg
                hGram hMargin ((hz j).trans (by norm_num)) hCov hu hCharge hCons hRawNeutral hIncoming
                hSectors hOrd hNeutralU (fun β => (hShape β).ne)
                (fun β E hE => hSet (n+2) (by omega) β Fin.elim0 E hE)
                (fun β d => (hInt β Fin.elim0 (le_refl 0) (.inl ⟨0,by omega⟩) d).1)
                hPair hRows hLine
            have hμ : ∑ k, μ k = 0 := planeRetained_sum_eq_zero_of_neutral D α u hCons hCharge
            have hMatch := HMatch i g j κ ρ v U UN Wraw hκ (hcap.trans (min_le_left ..)) hMK
              ((hz j).trans (by norm_num)) (hMass j) hθSmall (hMass (j+1)) (hRun j).2.1 (hRun j).2.2.1
              hU hUN hOcc.1 hOcc.2 (n+2) (by omega) he γ μ hμ
            have hSym := ((hRun (j+1)).2.2.2.1 n α u hu hCons).unique
              ((hGroup (j+1) UN hUN n he α u).mul_left p)
            change (J (j+1)).symbol (n+1) α u = p * receiverAction D UN Fin.elim0 γ μ at hSym
            calc
              (J (j+1)).symbol (n+1) α u = p * receiverAction D UN Fin.elim0 γ μ := hSym
              _ = p * receiverAction D (prepared D g (j+1) Wraw) Fin.elim0 γ μ :=
                congrArg (p * ·) hMatch
              _ = p * receiverAction D (prepared D g (j+1) V) Fin.elim0 γ μ :=
                packet9RouteB_preparedOrdinaryAction_eq_of_raw_reads D g (j+1) Wraw V γ μ p
                  (hGenerated.symm.trans hRaw)
      exact ordinaryContacts_of_bulkBounds_and_preparedSymbol A band g c F hfin
        (selectedOrdinaryUVEndpoint P i) Kc hGramL hν hAt j n α u V hu hCons hRaw hPrepared

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalized
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedFixedPrice
public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison

import TiltedIsing.Impl.RG.RouteBReferenceSelectedIncomingSeed
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPreparedReciprocal
import TiltedIsing.Impl.RG.RouteBReferenceIncomingSourcedReceiving
import TiltedIsing.Impl.RG.RouteBReferenceIncomingOrdinaryReceiving
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
import TiltedIsing.Impl.RG.RouteBReferencePlaneTestedActivity
import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.SelectedComplexDisc
import Mathlib.Tactic.ClearExcept

/-! # The selected localized incoming Fourier statement -/

public section

open MeasureTheory TiltedIsing.Impl.Height
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The selected plane receiving clauses with the summed incoming Fourier
identity on the same sign-corrected lattice prefix and the same plane state.
The band is fixed before the prices and disc, as in the -/
@[expose] def Packet9RouteBSelectedLocalizedIncoming
    (support : ℝ) : Prop :=
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∀ (cap G : ℝ), 0 < cap → ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ C > 0, ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        (∀ ω, packet9InitialDensity D g ω ≠ 0) ∧
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let A := movingNativeChart (P.O i.1 i.2)
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        ∀ M : ℕ, ∃ T Uord : State, T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
        ∀ j : ℕ,
          let B := prepared D g j (T j)
          let U : SelectedPlaneWords := fun f n β col =>
            ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
              (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
                (fun x => x ∘ Sum.map π.symm id)
          Packet9RouteBPreparedIncomingOnBand D j band M (Q.sourcePrepared j) U ∧
          let ok (V : SelectedPlaneWords) {f n : ℕ} {β : ReceiverLegs f}
              (d : SelectedPlaneShape (m := n) β) (col : Fin n → Fin 3) :=
            let G := selectedPlaneOccurrenceFamily d
            let Y := selectedPlaneVertexInput d V col
            ∀ H : histories d,
              Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
                selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j G d.pick
                  (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                  (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
                  (nativePositionHistoryPlacement G d.pick H 0 y.1 y.2))
                ((referenceUV_coefficientProduct Y).variation.prod (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))
          ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
          (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,0,p⟩) ≤ ENNReal.ofReal (C*‖g‖) ∧
          (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) ∧
          (∀ {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3) (d : SelectedPlaneShape (m := n) β),
            n ≤ M → Nonempty (Slots f n) → ok U d col) ∧
          (∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = Uord j f 0 β col) ∧
          (∀ m, m+1 = M → ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
            let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
            let ν (s : (Fin (m+1) → Fin 3) × Shape) :=
              selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
            let test (s : (Fin (m+1) → Fin 3) × Shape) (x : Pos 0 (m+1)) (z : Plane) :=
              ∏ i, packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
                (z + physical D (x (.inr i)))
            (∀ s, Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
            Summable (fun s => ‖routeBTestedPlaneOccurrence D g j U a k s‖)) ∧
          ∃ W : SelectedPlaneWords,
            (∀ f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
              IsFiniteMeasure (B f n β col).variation ∧ IsFiniteMeasure (U f n β col).variation ∧
              (∀ d : SelectedPlaneShape (m := n) β, ok B d col) ∧
              ((∑' d : SelectedPlaneShape (m := n) β,
                (selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩)).variation Set.univ) < ⊤) ∧
              (∀ E, MeasurableSet E → HasSum (fun d : SelectedPlaneShape (m := n) β =>
                selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩) E) (W f n β col E)) ∧
              (0 < n → T (j+1) f n β col = W f n β col) ∧
              (∀ (p : Slots f n → Plane), (∑ a, p a) = 0 →
                HasSum (fun d : SelectedPlaneShape (m := n) β =>
                  (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) *
                    ((∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
                      (p (.inl i)) (selectedPlaneDirections (β i))) *
                      (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
                        ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
                          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                          (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
                          (selectedPlaneVertexInput d B col) p σ))))
                  (receiverLeaf D (prepared D g (j+1) W f n β col) (selectedPlaneDirections ∘ β) p -
                    receiverLeaf D (selectedP180KineticSubtraction D g (j+1) f n β col)
                      (selectedPlaneDirections ∘ β) p)) ∧
              (¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → U f n β col = 0)) ∧
            let V := prepared D g (j+1) W
            ∀ f, 2 ≤ f → Even f → ∀ col : Fin 0 → Fin 3,
              (∀ β, IsFiniteMeasure (V f 0 β col).variation) ∧
              ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
                receiverAction D (prepared D g (j+1) (T (j+1))) col α μ = receiverAction D V col α μ

private theorem preparedSuccessor_hasSum_of_occurrences
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {f m : ℕ} (out : Fin f → SelectedPlaneLeg) (V : SelectedPlaneWords)
    (col : Fin m → Fin 3) (anchor : Fin f ⊕ Fin m) (W : SelectedPlaneWords)
    (p : Fin f ⊕ Fin m → ReferenceSamplingPlane) (hp : ∑ k, p k = 0) :
    let Shape := SelectedPlaneShape (m := m) out
    let row (d : Shape) := selectedPlaneOccurrenceRow d D g j V col anchor
    (∑' d, (row d).variation Set.univ) ≠ ⊤ →
    (∀ E, MeasurableSet E → HasSum (fun d => row d E) (W f m out col E)) →
    (∀ (d : Shape) (i : Fin (d.r + 1)), IsFiniteMeasure (selectedPlaneVertexInput d V col i).variation) →
    (∀ d : Shape, ∀ H : histories d,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily d)
          d.pick (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
          (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily d) d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput d V col)).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    HasSum (fun d : Shape =>
      (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f/2) *
      ((∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (p (.inl i)) (selectedPlaneDirections (out i))) *
        (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
          ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
            (selectedPlaneVertexInput d V col) p σ))))
      (receiverLeaf D (prepared D g (j+1) W f m out col) (selectedPlaneDirections ∘ out) p -
        receiverLeaf D (selectedP180KineticSubtraction D g (j+1) f m out col)
          (selectedPlaneDirections ∘ out) p) := by
  intro Shape row hMass hSet hFinite hInt
  let : IsFiniteMeasure (W f m out col).variation := complexMeasure_isFiniteMeasure_variation _
  rw [packet9RouteBReference_preparedPlaneLeaf_eq, add_sub_cancel_right]
  exact (packet9ReferenceSuccessorSymbol_hasSum_of_occurrences D g j hz out V col anchor
    (W f m out col) p hp hMass hSet hFinite hInt).mul_left _

/-- The selected receiving state carries the incoming Fourier identity at each shell,
conditional on the ordinary receiving contacts from the derivative track. -/
theorem packet9RouteB_selectedLocalizedIncoming_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hContacts :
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
              p * receiverAction D (selectedP180KineticSubtraction D g (j+1)) Fin.elim0 γ μ) :
    Packet9RouteBSelectedLocalizedIncoming support := by
  obtain ⟨S,hS,H⟩ := packet9RouteB_selectedJointReceivingState_of_proposition10 support hsupport hPrinted
  obtain ⟨Sden,hSden,hDensity⟩ :=
    packet7C3NativeOneSourceComplexDisc_of_proposition10 support hsupport hPrinted
  obtain ⟨Sseed,hSseed,HSeed⟩ := packet9RouteB_selectedIncomingSeed support 1 hsupport one_pos
  obtain ⟨Sfixed,hSfixed,HFixed⟩ :=
    packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
  obtain ⟨Sguard,hSguard,HGuard⟩ :=
    packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
  obtain ⟨Ssing,hSsing,HSingleton⟩ :=
    packet9RouteB_selectedSingletonFourier_of_proposition10 support hsupport hPrinted
  obtain ⟨Srec,hSrec,HReciprocal⟩ :=
    packet9RouteB_selectedPreparedReciprocal_of_proposition10 support hsupport hPrinted
  obtain ⟨Scontact,hScontact,HContact⟩ := hContacts
  refine ⟨min (min S Sden) (min (min Sseed Sfixed) (min (min Sguard Ssing) (min Srec Scontact))),
    lt_min (lt_min hS hSden) (lt_min (lt_min hSseed hSfixed)
      (lt_min (lt_min hSguard hSsing) (lt_min hSrec hScontact))),?_⟩
  intro W b s P hs band hBand hPi cap G hcap
  simp only [le_min_iff] at hs
  obtain ⟨dSeed,hdSeed,hSeed⟩ := HSeed P hs.2.1.1 band hBand hPi
  obtain ⟨κF,ρF,Ci,Cg,Cp,xF,dFixed,hκF,hρF,hCi,hCg,_,hdFixed,hGram,hSmall,hFixed⟩ :=
    HFixed P hs.2.1.2 band hBand hPi
  obtain ⟨dGuard,hdGuard,hGuard⟩ := HGuard P hs.2.2.1.1 band hBand hPi
  obtain ⟨dSingleton,hdSingleton,hSingleton⟩ := HSingleton P hs.2.2.1.2 band hBand hPi
  obtain ⟨dReciprocal,hdReciprocal,hReciprocal⟩ := HReciprocal P hs.2.2.2.1 band hBand hPi
  obtain ⟨dContact,hdContact,hContact⟩ := HContact P hs.2.2.2.2 band hBand hPi
  obtain ⟨r,rho,hDisc⟩ := hDensity P (hs.1.2)
  obtain ⟨kI,hkI,hHistory⟩ := packet9RouteB_historyIntegrable_of_jointDegreeSums P
  obtain ⟨Ct,kT,hCt,hkT,hTest⟩ := packet9RouteBReferencePlaneTest_of_preparedSlices P
  let reserve := (4 * Real.sqrt (384 / Real.pi^2))^2
  obtain ⟨κ,hκ,hκcap,ρ,hρ,hρΓ,C,hC,d,hd,hState⟩ :=
    H P (hs.1.1) (min cap (min kI kT)) (max G reserve) (lt_min hcap (lt_min hkI hkT))
  let δ := min r (min d (1/(Ct*(2*C))))
  have hCtC : 0 < Ct*(2*C) := mul_pos hCt (by positivity)
  have hδ : 0 < δ := lt_min hDisc.1 (lt_min hd (div_pos one_pos hCtC))
  have hρG : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left G reserve)) (by norm_num)).trans hρΓ
  have hρA : 32*Real.sqrt (384 / Real.pi^2) ≤ ρ/2 := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right G reserve))
      (show (0 : ℝ) ≤ 20 by norm_num)).trans hρΓ
    dsimp only [reserve] at h
    rw [Real.sqrt_sq (by positivity)] at h
    linarith [Real.sqrt_nonneg (384 / Real.pi^2)]
  refine ⟨κ,hκ,hκcap.trans (min_le_left ..),ρ,hρ,hρG,C,hC,
    min δ (min (min dSeed dFixed) (min (min dGuard dSingleton) (min dReciprocal dContact))),
    lt_min hδ (lt_min (lt_min hdSeed hdFixed)
      (lt_min (lt_min hdGuard hdSingleton) (lt_min hdReciprocal hdContact))),?_⟩
  intro i g hg' D
  simp only [lt_min_iff] at hg'
  obtain ⟨hg,⟨hgSeed,hgFixed⟩,⟨hgGuard,hgSingleton⟩,hgReciprocal,hgContact⟩ := hg'
  refine ⟨?_,?_⟩
  · intro ω
    have hgBall : (g : ℂ) ∈ Metric.ball 0 r := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using
        hg.trans_le (min_le_left r (min d (1/(Ct*(2*C)))))
    exact hDisc.2.2.1 i ω (g : ℂ) hgBall
  intro F hfin c hPin A Z Q M
  have hLines := (hGuard i g hgGuard F hfin c hPin).2
  have hgState : ‖g‖ < d := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hTestSmall : Ct*(2*(C*‖g‖)) < 1 := by
    calc
      _ = ‖g‖*(Ct*(2*C)) := by ring
      _ < 1 := (lt_div_iff₀ hCtC).mp (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨T,Uord,hT,hStep⟩ := hState i g hgState F hfin c hPin M
  let alt (j : ℕ) : SelectedPlaneWords := fun f n β col =>
    ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
      ((prepared D g j (T j)) f n
        (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
        (fun x => x ∘ Sum.map π.symm id)
  have hz (j : ℕ) : ‖nativeStepRatio D g j‖ ≤ 1/2 := (hStep j).1.trans (by norm_num)
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k =>
      change 1 + nativeStepRatio D g (k+1) ≠ 0
      intro h
      have hb := hz (k+1)
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hb
      norm_num at hb
  have hQ : Q = (packet9RouteBReferenceAllOrderRun A band g (-c) F hfin).toPrimitive :=
    congrArg Item5PrescribedExpansion.toPrimitive
      (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c F hfin)
  have hPair (j : ℕ) : Q.paired j =
      sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) := by
    rw [hQ]
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A band g (-c) F hfin j (hRatio j)).1
  have hRawNeutral (j : ℕ) : ∀ w n (a : Fin n → JetLeg) x,
      (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → Q.sourcePrepared j w n a x = 0 := by
    rw [hQ]
    exact packet9RouteBReferenceAllOrderRun_prepared_neutral A band g (-c) F hfin
      (fun f m hf χ α ω => RouteBReferenceOrders.neutral_of_pinnedViaUV hPin f m hf χ α ω) hRatio j
  have hDiv (j : ℕ) : (Q.history (j+1)).2 = nativeStepRatio D g (j+1) := rfl
  have hAll (j : ℕ) : Packet9RouteBPreparedIncomingOnBand D j band M (Q.sourcePrepared j) (alt j) := by
    induction j with
    | zero =>
      simpa only [alt, hT] using hSeed i g hgSeed F hfin c hPin M
    | succ j ih => as_aux_lemma =>
      obtain ⟨_,_,_,hNeutral,_,V,hMass,hSet,hPos,hRead⟩ := hStep j
      obtain ⟨⟨hBounds⟩,hCov,hSectors,hOrd,_⟩ := hFixed i g hgFixed F hfin c hPin j
      let B := prepared D g j (T j)
      intro f m hf he hm α u ζ col hCharge hu hBand ξ total hRec
      let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
      let x (y : I) := y.2.val ∘ (nativeUVC3LatticeSlots f m hf).symm
      let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)),col l))
      let a (y : I) (l : Fin f) := (α l,y.1 l)
      let test (y : I) := (jetSymbolPhase α u (x y ∘ Sum.inl) * jetWordMultiplier α y.1 u) *
        ∏ l, o4WardSamplingPhase (ξ l) (rgIntegerDisplacement (x y (.inr l)))
      refine HasSum.congr_fun
        (f := fun y : I => Q.sourcePrepared (j+1) (e y) f (a y) (x y ∘ Sum.inl) * test y)
        ?_ (fun y => mul_assoc _ _ _)
      by_cases hCons : total = 0
      · rw [ite_eq_left hCons, routeB_projectedChildFactorial_cancel D (prepared D g (j+1) (T (j+1)))
          col α _ (fun β => complexMeasure_isFiniteMeasure_variation _)]
        have hζ : referenceWickCenterMomentum ∘ ξ = ζ :=
          funext fun l => referenceWickCenterMomentum_angular (ζ l)
        let μ : Slots f m → Plane :=
          Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l)) ζ
        have hμ : (∑ k, μ k) = 0 := by
          simp only [μ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
          have hh := hCons
          change (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, ξ l = 0 at hh
          rw [infraredPhysicalMomenta_sum_of_neutral _ α u hCharge] at hh
          have hζ' (l : Fin m) := congrFun hζ l
          simp only [Function.comp_apply] at hζ'
          simp_rw [← hζ', ← referenceWickCenterMomentum_sum, ← referenceWickCenterMomentum_add,
            hh, referenceWickCenterMomentum_zero]
        have hInt := hHistory i g j M κ ρ B hκ.le
          (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) (zero_lt_one.trans_le hρ)
          (hz j) (hStep j).2.2.1 (f := f) (n := m)
        have hOutgoing := packet9RouteB_orderedFieldFourier_hasSum_receiver A g j M band
          hf he hm α u ξ col B V (hz j) hCov hu hCharge hBand (hRawNeutral j) ih
          hκF.le hρF hCi.le hCg hGram hSmall hSectors hOrd
          (fun n t legs colors hn he ht => hNeutral n t hn he (ht.trans hm) legs colors)
          (fun β => (hMass m hm f (by omega) β col).ne)
          (fun β E hE => hSet m hm f (by omega) β col E hE)
          (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
          (fun d => (hInt d.1 col hm (.inl ⟨0, by omega⟩) d.2).1)
          (hPair j ▸ hBounds) (hLines j) hRec
        change HasSum (fun y : I => orderedField
          (sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j))
          (Q.sourcePrepared j) (e y) f (a y) (x y ∘ Sum.inl) * test y)
          (if total = 0 then ((packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)) *
            receiverAction D V col (planeColourOfLabel D ∘ α)
              (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
                (referenceWickCenterMomentum ∘ ξ)) else 0) at hOutgoing
        rw [ite_eq_left hCons, ← hPair j, hζ] at hOutgoing
        change HasSum (fun y : I => orderedField (Q.paired j) (Q.sourcePrepared j)
          (e y) f (a y) (x y ∘ Sum.inl) * test y)
          (((packet7C3SeedPhysicalFactor D f : ℂ) / (m.factorial : ℂ)) *
            receiverAction D V col (planeColourOfLabel D ∘ α) μ) at hOutgoing
        change HasSum (fun y : I => Q.sourcePrepared (j+1) (e y) f (a y)
          (x y ∘ Sum.inl) * test y) _
        by_cases hm₀ : m = 0
        · subst m
          obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hf
          have hcol : col = Fin.elim0 := Subsingleton.elim _ _
          subst col
          have hμ' : μ = planeRetainedMomenta α u := by
            funext l
            cases l with
            | inl l => rfl
            | inr l => exact l.elim0
          have hTot : (∑ l, infraredPhysicalMomenta D.shell.p α u l) = 0 := by
            simpa only [total, Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hCons
          simp only [e, test, List.ofFn_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
            Nat.factorial_zero, Nat.cast_one, div_one, hμ'] at hOutgoing ⊢
          have hSym := packet9RouteB_ordinaryRawSymbol_of_outgoingFourier A Q j n α u V
            hOutgoing
          obtain ⟨⟨κK,ρK,hκK,hρK,hFin,hTrim⟩,hDiff⟩ :=
            hContact i g hgContact F hfin c hPin j n α u V he hu hTot hSym
          have hPhys : SourceRGPhysicalMomenta D (j+1) α u := by
            refine ⟨fun l => (hu l).le, ?_⟩
            rw [hTot]
            exact ⟨0,0,by ext <;> simp⟩
          have hConserved : (∑ k, planeRetainedMomenta α u k) = 0 := by
            rw [← hμ']
            exact hμ
          have hSame := hRead (n+2) hf he Fin.elim0 (planeColourOfLabel D ∘ α)
            (planeRetainedMomenta α u) hConserved
          have hScale : 0 < infraredScale D.shell (j+1) :=
            div_pos D.shell.dStar.property (by positivity)
          have hNext := packet9RouteB_ordinaryIncoming_hasSum_of_contacts A Q g j n α u V
            (T (j+1)) hκK hρK hScale hFin hTrim hPhys (hDiv j) hOutgoing hDiff hSame
          rw [show Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
            ζ = planeRetainedMomenta α u from hμ']
          exact hNext
        · apply packet9RouteB_sourcedIncoming_hasSum_of_outgoing Q g j (Nat.pos_of_ne_zero hm₀)
            V (T (j+1)) col (planeColourOfLabel D ∘ α) μ e (fun _ => List.length_ofFn)
            a (fun y => x y ∘ Sum.inl) test (hDiv j) (fun β => hPos f m
              (Nat.pos_of_ne_zero hm₀) β col) hOutgoing
          intro hf₂ hm₁
          subst f
          subst m
          have hRec' : InfraredReciprocalMomentum
              ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + ξ 0) := by
            simpa only [total, Fin.sum_univ_one] using hRec
          obtain ⟨hUntrimmed,hPrepared⟩ := hSingleton i g hgSingleton F hfin c hPin j
            (col 0) α u (ξ 0) hCharge hu hRec'
          simp only [show (2:ℕ)/2 = 1 by decide, pow_one]
          refine ⟨_,hUntrimmed.congr_fun fun y => ?_,hPrepared.congr_fun fun y => ?_⟩ <;>
            simp only [I, x, e, a, test, Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero,
              mul_assoc] <;> rfl
      · rw [ite_eq_right hCons]
        exact hReciprocal i g hgReciprocal F hfin c hPin hz j M (alt j) ih
          hf he hm α u ξ col hCharge hu hBand hRec hCons
  refine ⟨T,Uord,hT,?_⟩
  intro j B U
  refine ⟨hAll j,?_⟩
  intro ok
  obtain ⟨hz,hOrd,hMass,hNeutral,hOrdEq,W,hRowMass,hW,hPos,hRead⟩ := hStep j
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hInt (f n : ℕ) := hHistory i g j M κ ρ B hκ.le (hκcap.trans ((min_le_right ..).trans (min_le_left ..)))
    (zero_lt_one.trans_le hρ) hz' hMass (f := f) (n := n)
  refine ⟨hz',hOrd,hMass,?_,hOrdEq,?_,W,?_,?_⟩
  · intro f n β col d hn hAnchor
    obtain ⟨anchor⟩ := hAnchor
    exact (hInt f n β col hn anchor d).2
  · as_aux_lemma =>
    intro m hm a k
    subst M
    let act (n : ℕ) := ∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity (m+1) κ ρ 1 j B ⟨f,n,p⟩
    let price (n : ℕ) := if n = 0 then C*‖g‖ else (act n).toReal
    have hPrice (n : ℕ) : 0 ≤ price n := by
      unfold price
      split <;> positivity
    have hAct (n : ℕ) (hn : n ≤ m+1) : act n ≤ ENNReal.ofReal (price n) := by
      by_cases h : n = 0
      · subst n
        simpa only [price, ite_true] using hOrd
      · have hFinite : act n ≠ ⊤ := (hMass n hn).ne
        simp only [price, ite_eq_right h, ENNReal.ofReal_toReal hFinite, le_refl]
    have hSlice (f n : ℕ) (hn : n ≤ m+1) :
        (∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
          boundedSourceInputActivity (m+1) κ (2*(ρ/2)) 1 j B ⟨f,n,p⟩) ≤ ENNReal.ofReal (price n) := by
      rw [show (2:ℝ)*(ρ/2) = ρ by ring]
      exact (ENNReal.le_tsum (f := fun f => ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity (m+1) κ ρ 1 j B ⟨f,n,p⟩) f).trans (hAct n hn)
    have hs : Ct*(2*price 0) < 1 := by simpa only [price, ite_true] using hTestSmall
    have hPair := hTest i g j m κ (ρ/2) B a k hκ.le
      (hκcap.trans ((min_le_right ..).trans (min_le_right ..)))
      (div_pos (zero_lt_one.trans_le hρ) (by norm_num)) hρA hz' price hPrice hs hSlice
    exact ⟨fun s => (hPair.1 s).2,hPair.2⟩
  · clear * - hz' hInt hRowMass hW hPos hNeutral
    intro f n hf he hn β col
    let hfp := zero_lt_two.trans_le hf
    let a : Slots f n := .inl ⟨0,hfp⟩
    refine ⟨complexMeasure_isFiniteMeasure_variation _,complexMeasure_isFiniteMeasure_variation _,
      fun d => (hInt f n β col hn a d).1,hRowMass n hn f hfp β col,
      hW n hn f hfp β col,fun hn => hPos f n hn β col,?_,?_⟩
    · intro p hp
      clear * - hz' hInt hRowMass hW hfp a hn hp
      have hSet : ∀ E, MeasurableSet E → HasSum
          (fun d : SelectedPlaneShape (m := n) β => selectedPlaneOccurrenceRow d D g j B col a E)
          (W f n β col E) := hW n hn f hfp β col
      exact preparedSuccessor_hasSum_of_occurrences D g j hz' β B col a W p hp
        (hRowMass n hn f hfp β col).ne hSet
        (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
        (fun d => (hInt f n β col hn a d).1)
    · intro h
      exact packet9RouteBReference_alternated_eq_zero_of_not_neutral D B β col h
        (fun γ => hNeutral f n hf he hn γ col)
  · intro V f hf he col
    exact ⟨fun _ => complexMeasure_isFiniteMeasure_variation _,hRead f hf he col⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

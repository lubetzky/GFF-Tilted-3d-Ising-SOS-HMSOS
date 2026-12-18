-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
import TiltedIsing.Impl.RG.RouteBReferenceGroupedPlanePrice
import TiltedIsing.Impl.RG.FiniteWindowMarkedRetainedPrice
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferencePricedSuccessor
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneFibreDifference
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryWitness

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersUpTo
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages
import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

/-! # Shared-predecessor inputs on the kept ShortLag trajectory -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters

/-- The kept period and plane tables carry the physical logarithmic-order witnesses,
finite total plane history variation, finite weighted variation of the input words, and the
shared-predecessor prices. -/
@[expose] def RouteBKeptPhysicalLogOrdersWithSharedPredecessorInputsOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (κ κ' ρ B : ℝ) : Prop :=
  ∀ i (g : ℝ), |g| < d → ∀ cap, 2 ≤ cap →
    let D := packet7C3SelectedChart P i
    ∃ T : RouteBKeptTrajectory D g κ κ' ρ B cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0),
      RouteBKeptSeedRead D g cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) (T.plane 0) ∧
      κ ≤ (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose ∧
      (∀ j n, n + 2 ≤ cap →
        let U := T.plane j
        (∀ k ≤ cap, (∑' k', ∑' v : (Fin k' → SelectedPlaneLeg) × (Fin k → Fin 3),
          boundedSourceInputActivity cap κ ρ 1 j U ⟨k',k,v⟩) < ⊤) ∧
        ∀ {f : ℕ} (hf : 0 < f) (col : Fin (n+2) → Fin 3),
          let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
          let z := nativeStepRatio D g (j+1)
          let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := n+2) β) :=
            selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)
          (∀ β, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
            ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤) ∧
          (∀ β, (∑' d, (row β d).variation univ) < ⊤)) ∧
      ∀ j m (hm : 0 < m), m ≤ cap →
        (∑' o : Packet9MarkedOccurrence m,
          (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j (T.plane j) o).variation Set.univ) < ⊤ ∧
        (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
          (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
            ∂(T.plane j f n β col).variation) < ⊤) ∧
        RouteBPhysicalWitnessAt D g (Z i g) j m hm (T.period j) (T.plane j)

private theorem keptActivity_le_envelope
    {cap j : ℕ} {κ κ' ρ δ : ℝ} {U : SelectedPlaneWords} {M : PlaneInputIndex → ℝ≥0∞}
    (hκ : κ ≤ κ')
    (hPlane : ∀ p : PlaneInputIndex, Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap →
      (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
        ∂(U p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p)
    (p : PlaneInputIndex) :
    boundedSourceInputActivity cap κ ρ δ j U p ≤ packet9MarkedEnvelopeActivity cap ρ δ j M p := by
  obtain ⟨f,m,β,col⟩ := p
  unfold boundedSourceInputActivity packet9MarkedEnvelopeActivity
  dsimp only
  split
  · rename_i h
    let : Nonempty (Slots f m) := ⟨.inl ⟨0,h.2.1⟩⟩
    exact mul_le_mul' le_rfl ((lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ' κ hκ _).trans (hPlane ⟨f,m,β,col⟩ h))
  · exact bot_le

private theorem keptDegreeSum_lt_top
    {cap j : ℕ} {κ ρ δ : ℝ} {U : SelectedPlaneWords} (hδ : 0 < δ)
    (hE : (∑' p, boundedSourceInputActivity cap κ ρ δ j U p) < ⊤) (k : ℕ) :
    (∑' k', ∑' v : (Fin k' → SelectedPlaneLeg) × (Fin k → Fin 3),
      boundedSourceInputActivity cap κ ρ 1 j U ⟨k',k,v⟩) < ⊤ := by
  let c := ENNReal.ofReal (δ^k)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hδ _)).ne'
  let I := Σ f : ℕ, (Fin f → SelectedPlaneLeg) × (Fin k → Fin 3)
  let p (v : I) : PlaneInputIndex := ⟨v.1,k,v.2⟩
  have hp : Function.Injective p := by
    rintro ⟨f,v⟩ ⟨f',v'⟩ h
    cases h
    rfl
  have hScale (q : I) : c * boundedSourceInputActivity cap κ ρ 1 j U (p q) =
      boundedSourceInputActivity cap κ ρ δ j U (p q) := by
    obtain ⟨f,v⟩ := q
    unfold p boundedSourceInputActivity
    dsimp only
    split
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hδ.le _)]
      congr 2
      ring
    · simp
  rw [← ENNReal.tsum_sigma' (f := fun q : I => boundedSourceInputActivity cap κ ρ 1 j U (p q))]
  apply ENNReal.lt_top_of_mul_ne_top_right _ hc
  rw [← ENNReal.tsum_mul_left]
  simp_rw [hScale]
  exact ((ENNReal.tsum_comp_le_tsum_of_injective hp _).trans_lt hE).ne

private theorem keptOccurrenceMass_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j cap : ℕ) (ρ δ : ℝ) (U : SelectedPlaneWords),
      let D := packet7C3SelectedChart P i
      let E := ∑' p, boundedSourceInputActivity cap 0 ρ δ j U p
      0 < ρ → 0 < δ → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      ‖nativeStepRatio D g j‖ ≤ 1/2 → E < ⊤ → ENNReal.ofReal C * E < 1 →
      ∀ {m f : ℕ} (_hm : m ≤ cap) (hf : 0 < f) (col : Fin m → Fin 3) (β : ReceiverLegs f),
        (∑' d : SelectedPlaneShape (m := m) β,
          (selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)).variation univ) < ⊤ := by
  obtain ⟨C,κ₀,hC,hκ₀,H⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  refine ⟨C,hC,?_⟩
  intro i g j cap ρ δ U D E hρ hδ hWide hz hE hSmall m f hm hf col β
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by dsimp [R]; positivity
  have hInput := boundedSourceInputMass_of_activity cap j 0 ρ δ U le_rfl hρ hδ hE
  have hBound := boundedSourceShapeMass_mul_price_le cap C 0 ρ δ 1 j U hC.le hρ hδ le_rfl
    hWide β col hm
  dsimp only at hBound
  simp only [one_mul] at hBound
  have hShapes : (∑' d : SelectedPlaneShape (m := m) β, shapeMajorant C 0 j U col d) < ⊤ := by
    refine ENNReal.lt_top_of_mul_ne_top_right (hBound.trans_lt ?_).ne ?_
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
        (tsum_geometric_lt_top.mpr hSmall)
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  refine (ENNReal.tsum_le_tsum fun d => ?_).trans_lt hShapes
  exact (show _ ≤ ∫⁻ x, referencePlanar_steinerWeight 0 (R • x)
        ∂(selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)).variation by
      rw [← lintegral_one]
      exact lintegral_mono fun x => referencePlanar_steinerWeight_one_le 0 le_rfl _).trans
    (H i g j cap 0 U le_rfl hκ₀.le hz hInput β col (.inl ⟨0,hf⟩) hm d).2

private theorem keptRawFibrePrice_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ : ℝ, 0 < C ∧ 1 ≤ Γ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (ρ δ : ℝ) (U : SelectedPlaneWords) {m : ℕ} (col : Fin m → Fin 3),
      let D := packet7C3SelectedChart P i
      let E := ∑' p, boundedSourceInputActivity m 0 ρ δ j U p
      0 < ρ → 0 < δ → 8 * Real.sqrt Γ ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → E < ⊤ →
      ENNReal.ofReal (2*(C/Γ)) * E ≤ (2 : ℝ≥0∞)⁻¹ →
      ∀ f (β : ReceiverLegs f),
        let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
        let z := nativeStepRatio D g (j+1)
        (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
          ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤ := by
  obtain ⟨C,Γ,κ₀,hC,hΓ,hκ₀,H⟩ := packet9RouteB_groupedPlaneLabelMass_le P
  refine ⟨C,Γ,hC,hΓ,?_⟩
  intro i g j ρ δ U m col D E hρ hδ hWide hz hE hSmall f β raw z
  let R := ((2 : ℝ)^j)⁻¹
  let a := ρ / 2
  have ha : 0 < a := half_pos hρ
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) _
  let M (p : PlaneInputIndex) : ℝ≥0∞ :=
    ∫⁻ x, referencePlanar_steinerWeight 0 (R • x) ∂(U p.1 p.2.1 p.2.2.1 p.2.2.2).variation
  let K (p : RouteBAllocatedCut m) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs (p : RouteBAllocatedCut m) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
  let label := routeBPhysicalCutLabel col
  have hE' : (∑' p, packet9MarkedEnvelopeActivity m ρ δ j M p) = E := by
    apply tsum_congr
    rintro ⟨f,m,β,c⟩
    rfl
  have hPrice := packet9MarkedRetainedPrice_series_lt_top j a ρ C Γ δ ha.le hρ hC.le hΓ hδ
    (by dsimp [a]; linarith) hGram (by dsimp [a]; linarith) M col
    (by rw [hE']; exact hE) (by rw [hE']; exact hSmall)
  have hWord (p : RouteBAllocatedCut m) (k : Fin (p.1+1)) :
      M (finiteWindowAllocatedInputIndex col p.2.1 k (p.2.2.1 k)) < ⊤ := by
    have hm : finiteWindowAllocationDegree p.2.1 k ≤ m := by
      simpa only [finiteWindowAllocationDegree, Fintype.card_fin] using
        Fintype.card_subtype_le (fun l : Fin m => p.2.1 l = k)
    have hpos := (p.2.2.1 k).1.property.2
    have he := (p.2.2.1 k).1.property.1
    have hf : 2 ≤ (p.2.2.1 k).1.val := by
      obtain ⟨t,ht⟩ := he
      omega
    exact (boundedSourceInputMass_of_activity m j 0 ρ δ U le_rfl hρ hδ hE
      _ _ he hf hm _ _).2
  have hRow (p : RouteBAllocatedCut m) :
      nativePositionPlaneLabelMass 0 a R (dirs p) (raw p) ≤
        finiteWindowGroupedRetainedPrice j a C Γ M col p.2.1 p.2.2.1 p.2.2.2 := by
    have h := H i (nativeStepRatio D g j) 0 a j le_rfl hκ₀.le hz ha U col p.2.1
      p.2.2.1 p.2.2.2 (hWord p)
    simpa only [raw, routeBPhysicalRawCutAtRatio, Nat.cast_add, Nat.cast_one] using h
  have hAll : nativeJetPlaneFamilyMass (fun p => (label p).1) 0 a R R dirs raw < ⊤ :=
    (ENNReal.tsum_le_tsum hRow).trans_lt hPrice
  have hOrder (p : RouteBAllocatedCut m) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (label p).2.1) = ordinaryJetOrder (dirs p) := by
    have hd (k : Fin (K p).degree) : (dirs p k).length ≤ 2 :=
      selectedPlaneDirections_length_le_two
        ((p.2.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)
    exact Finset.sum_congr rfl fun k _ =>
      (List.perm_iff_count.mpr (receiverJet_counts ((K p).colors k) (dirs p k) (hd k))).length_eq
  have hFibre (q : SectorWord m) := finiteWindowPlaneFibre_variation_sum_lt_top_of_mass
    0 a R le_rfl ha (by dsimp [R]; positivity) label (fun p => (K p).degree_pos)
    dirs raw hOrder hAll q
  let q : SectorWord m := ⟨f,β,col⟩
  have hDivided :
      (∑' p : label ⁻¹' {q}, ((1+z)⁻¹ ^ ((label p.val).1 / 2) • raw p.val).variation univ) ≤
      ‖(1+z)⁻¹ ^ (q.1 / 2)‖ₑ * (∑' p : label ⁻¹' {q},
        (cast (congrArg (fun y : SectorWord m => VM y.1 m) p.property) (raw p.val)).variation univ) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rcases p with ⟨p,hp⟩
    change label p = q at hp
    generalize heq : q = q' at hp ⊢
    clear heq
    subst q'
    exact referencePlanar_variation_smul_univ_le _ _
  exact (hDivided.trans_lt (ENNReal.mul_lt_top enorm_lt_top (hFibre q))).ne

/-- One canonical ShortLag trajectory carries its physical witnesses, plane variation,
and the cutoff-free inputs for the shared-predecessor comparison. -/
theorem routeB_keptTrajectory_withSharedPredecessorInputs_on_shortLag
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    ∀ (F : Family) (hF : Admissible F) (D₀ : AdaptedInfraredCutoffData),
    let sel := (hSelected F hF).choose.hRun.selection
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithSharedPredecessorInputsOn sel.P d Z κ κ' ρ B := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  let P := sel.P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨σ,hσ,hPhysical⟩ := packet9UVPhysicalBall_on_vacuumPacket P
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag hBulk hL hksw hPrinted F hF D₀
  obtain ⟨dReg,hdReg,hReg⟩ := selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall
    P D₀ ε C r hε hsmall hC hr hFlat hσ
    (fun i {L} hPos hSide => hPhysical i (L := L) hPos hSide Fin.elim0 Fin.elim0)
  obtain ⟨dVac,hdVac,hVac⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    P D₀ C r dZ hC hr hdZ hFlat Z hCut hPeriod hNative
  obtain ⟨A,hA,hOrders⟩ := routeB_keptTrajectory_witnessAndVariation_of_physicalGuards P
  obtain ⟨Cmass,hCmass,Hmass⟩ := keptOccurrenceMass_of_activity P
  obtain ⟨Craw,Γ,hCraw,hΓ,Hraw⟩ := keptRawFibrePrice_of_activity P
  let κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose
  have hκ₀ : 0 < κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose_spec.1
  obtain ⟨B,ρmin,_,hBmin,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ (min 1 κ₀)
      (max A (max Cmass (4*Craw))) C r dZ (lt_min one_pos hκ₀) hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max (max ρmin (8 * Real.sqrt Γ)) (32 * Real.sqrt (384 / Real.pi^2))
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ := le_max_right ..
  have hRawWide : 8 * Real.sqrt Γ ≤ ρ := (le_max_right ..).trans (le_max_left ..)
  have hAB : A ≤ B := (le_max_left ..).trans hBmin
  have hMassB : Cmass ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hBmin)
  have hRawB : 4*Craw ≤ B := (le_max_right ..).trans ((le_max_right ..).trans hBmin)
  obtain ⟨κ,κ',dA,hκ,hκκ',hκcap,hdA,hRows⟩ := hRows ρ ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨dG,hdG,hGuard⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε
    hε hsmall hσ (fun i L hPos hSide => hPhysical i hPos hSide Fin.elim0 Fin.elim0)
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let d := min (min dA dG) (min (min dZ σ.val) (min dReg dVac))
  have hd : 0 < d := lt_min (lt_min hdA hdG) (lt_min (lt_min hdZ hσ') (lt_min hdReg hdVac))
  have hdZ' : d ≤ dZ :=
    (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine ⟨d,hd,Z,(fun i g hg => hPeriod i g (hg.trans_le hdZ')),κ,κ',ρ,B,?_⟩
  intro i g hg cap hCap D
  have hgA := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgG := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le hdZ'
  have hgσ : ‖(g : ℂ)‖₊ < σ := by
    have h := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
    exact_mod_cast (show ‖(g : ℂ)‖ < (σ : ℝ) by simpa [Complex.norm_real, Real.norm_eq_abs] using h)
  have hRegular := hReg i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hVacuum := hVac i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  let a (col : Fin 3) (χ : Bool) : ℂ := if col = packet9MarkedChiralityColour χ then 1 else 0
  have hG := hGuard i g hgG a
    (hRegular.mono fun L hL hPos => (hL hPos).mono fun N hN B col => hN _)
  have hAll := hRows i g hgA a ((hG.and hRegular).mono fun L hL hPos =>
    ((hL.1 hPos).and (hL.2 hPos)).mono fun _ hN =>
      ⟨hN.1.1,hN.1.2.1,fun {_} F => hN.2 (packet9BareProfileFourier F (packet9InitialDensity D g)),hN.1.2.2.2⟩)
  have hReady (j m : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
      RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m := by
    filter_upwards [hG,hRegular,hVacuum j,packet8_fixedShell_eventually_lt_jointStop D j] with
      L hG hReg hVac hStop hPos
    filter_upwards [hG hPos,hReg hPos,hVac hPos] with N hG hReg hVac
    have hIR : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
      intro q hq
      by_contra hn
      exact (not_lt_of_ge (hG.1.trans
        (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hG.1) hPos hn)))
        (Finset.mem_filter.mp hq).2
    exact ⟨hStop hPos N,hIR,fun J => hReg (packet9BareProfileFourier J (packet9InitialDensity D g)),hVac⟩
  obtain ⟨T,hSeed⟩ := hAll cap hCap
  have hRatioBall (j m : ℕ) (hm : 0 < m) (_ : m ≤ cap)
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ)
      (hJ : Packet9FourierSupportedIn band J) :
      ∃ δ B', Packet9SignedShellUniformRatioBall D g J j δ B' :=
    (hBallUV i g hgZ hm J band hJ).1 j
  refine ⟨T,hSeed,hκκ'.le.trans (hκcap.trans (min_le_right ..)),?_,?_⟩
  · intro j n hn
    let U := T.plane j
    have hz : ‖nativeStepRatio D g j‖ < 1/4 := (hNative i g hgZ j).trans_lt (by norm_num)
    have hActivities (m : ℕ) (hm : m ≤ cap) :
        ∃ δ : ℝ, 0 < δ ∧
          (∑' p, boundedSourceInputActivity m κ ρ δ j U p) < ⊤ ∧
          (∑' p, boundedSourceInputActivity m 0 ρ δ j U p) < ⊤ ∧
          ENNReal.ofReal B * (∑' p, boundedSourceInputActivity m 0 ρ δ j U p) < 1 := by
      obtain ⟨_,_,_,_,δ,M,hδ,_,hE,hSmall,hPlane,_,_⟩ := (T.rows j).mono_sourceCap hm
      have hK := ENNReal.tsum_le_tsum (keptActivity_le_envelope (ρ := ρ) (δ := δ) hκκ'.le hPlane)
      have hZero := ENNReal.tsum_le_tsum
        (keptActivity_le_envelope (ρ := ρ) (δ := δ) ((hκ.trans hκκ').le) hPlane)
      exact ⟨δ,hδ,hK.trans_lt hE,hZero.trans_lt hE,
        (mul_le_mul' le_rfl hZero).trans_lt hSmall⟩
    obtain ⟨δ,hδ,hActivity,hZero,hSmall⟩ := hActivities cap le_rfl
    refine ⟨fun k _ => keptDegreeSum_lt_top hδ hActivity k,?_⟩
    intro f hf col
    obtain ⟨δ',hδ',_,hRawE,hRawSmall⟩ := hActivities (n+2) hn
    have hρ : 0 < ρ := (T.rows j).2.2.1
    have hPay : ENNReal.ofReal (2*(Craw/Γ)) *
        (∑' p, boundedSourceInputActivity (n+2) 0 ρ δ' j U p) ≤ (2 : ℝ≥0∞)⁻¹ := by
      have hC : 2*(Craw/Γ) ≤ (2:ℝ)⁻¹ * B := by
        have hDiv : Craw/Γ ≤ Craw := div_le_self hCraw.le hΓ
        linarith
      calc
        _ ≤ ENNReal.ofReal ((2:ℝ)⁻¹ * B) * _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl
        _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal B *
            (∑' p, boundedSourceInputActivity (n+2) 0 ρ δ' j U p)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
                ENNReal.ofReal_ofNat, mul_assoc]
        _ ≤ _ := by simpa using mul_le_mul' (le_refl ((2 : ℝ≥0∞)⁻¹)) hRawSmall.le
    exact ⟨Hraw i g j ρ δ' U col hρ hδ' hRawWide hz hRawE hPay f,
      Hmass i g j cap ρ δ U hρ hδ hWide (hz.le.trans (by norm_num)) hZero
        ((mul_le_mul' (ENNReal.ofReal_le_ofReal hMassB) le_rfl).trans_lt hSmall) hn hf col⟩
  · exact hOrders i g κ κ' ρ B cap (Z i g) hAB hWide
      (fun j => (hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ) (hCut i g hgZ)
      hgσ (hPhysical i) (fun j m _ _ => hReady j m) hRatioBall T

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

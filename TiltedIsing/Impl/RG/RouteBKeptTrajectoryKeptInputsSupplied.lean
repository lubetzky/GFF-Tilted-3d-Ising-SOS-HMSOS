-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryRawCutPriceOne
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryRawCutPriceOne
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryKeptInputs
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagSharedPredecessor
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryWitness

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersUpTo
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages
import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.RouteBReferenceGroupedPlanePrice
import TiltedIsing.Impl.RG.FiniteWindowMarkedRetainedPrice
import TiltedIsing.Impl.RG.RouteBReferencePricedSuccessor
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneContactClassification
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticMesh
import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeSeedMeasurePrice
import all TiltedIsing.Impl.Reference.PositionPlaneOrdinaryContactCharge
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import TiltedIsing.Impl.Reference.PositionOrdinarySeedNeutral

/-! # Remaining inputs on the kept ShortLag trajectory -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- The kept ShortLag tables carry the remaining unary and ordinary inputs at each depth. -/
@[expose] def RouteBKeptPhysicalLogOrdersWithKeptInputsOn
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
      κ ≤ (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose ∧
      (∀ j, RouteBKeptRowMass (· < 2) D g j cap (T.plane j)) ∧
      (∀ j, RouteBKeptRawCutPriceOne D g j cap (T.plane j)) ∧
      (∀ j, RouteBKeptWeightedRawCutMassOne D g j cap (T.plane j) ∧
        (∀ m ≤ cap, RouteBKeptWeightedRawCutMass D g j (T.plane j) m) ∧
        RouteBKeptWeightedOrdinaryCutMass D g j (T.plane j) ∧
        RouteBKeptOrdinaryNeutral D g j (T.plane j) ∧
        RouteBKeptOrdinaryContactsSummable D g j (T.plane j) ∧
        RouteBKeptTableFiniteVariation (T.plane j)) ∧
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

private theorem keptWeightedRawMass_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ τ₀ : ℝ, 0 < C ∧ 1 ≤ Γ ∧ 0 < τ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (τ ρ δ : ℝ) (U : SelectedPlaneWords) (m : ℕ),
      let D := packet7C3SelectedChart P i
      let E := ∑' p, boundedSourceInputActivity m τ ρ δ j U p
      0 < τ → τ ≤ τ₀ → 0 < ρ → 0 < δ → 8 * Real.sqrt Γ ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → E < ⊤ →
      ENNReal.ofReal (2*(C/Γ)) * E ≤ (2 : ℝ≥0∞)⁻¹ →
      RouteBKeptWeightedRawCutMass D g j U m := by
  obtain ⟨C,Γ,τ₀,hC,hΓ,hτ₀,H⟩ := packet9RouteB_groupedPlaneLabelMass_le P
  refine ⟨C,Γ,τ₀,hC,hΓ,hτ₀,?_⟩
  intro i g j τ ρ δ U m D E hτ hτ₀ hρ hδ hWide hz hE hSmall
  refine ⟨τ, ρ/2, hτ, half_pos hρ, ?_⟩
  intro col
  let R := ((2 : ℝ)^j)⁻¹
  let a := ρ / 2
  have ha : 0 < a := half_pos hρ
  let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) _
  let M (p : PlaneInputIndex) : ℝ≥0∞ :=
    ∫⁻ x, referencePlanar_steinerWeight τ (R • x) ∂(U p.1 p.2.1 p.2.2.1 p.2.2.2).variation
  let K (p : RouteBAllocatedCut m) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs (p : RouteBAllocatedCut m) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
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
    exact (boundedSourceInputMass_of_activity m j τ ρ δ U hτ.le hρ hδ hE
      _ _ he hf hm _ _).2
  have hRow (p : RouteBAllocatedCut m) :
      nativePositionPlaneLabelMass τ a R (dirs p) (raw p) ≤
        finiteWindowGroupedRetainedPrice j a C Γ M col p.2.1 p.2.2.1 p.2.2.2 := by
    have h := H i (nativeStepRatio D g j) τ a j hτ.le hτ₀ hz ha U col p.2.1
      p.2.2.1 p.2.2.2 (hWord p)
    simpa only [raw, routeBPhysicalRawCutAtRatio, Nat.cast_add, Nat.cast_one] using h
  exact (ENNReal.tsum_le_tsum hRow).trans_lt hPrice

private theorem keptWeightedOrdinaryMass_of_raw
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (hRaw : RouteBKeptWeightedRawCutMass D g j U 0) :
    RouteBKeptWeightedOrdinaryCutMass D g j U := by
  obtain ⟨τ,a,hτ,ha,hRaw⟩ := hRaw
  refine ⟨τ,a,hτ,ha,?_⟩
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let e (q : I) : RouteBAllocatedCut 0 := ⟨q.1, Fin.elim0, q.2⟩
  have he : Function.Injective e := by
    intro q q' h
    exact congrArg (fun p : RouteBAllocatedCut 0 => (⟨p.1,p.2.2⟩ : I)) h
  have hEq (q : I) :
      routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) Fin.elim0 U (e q) =
        finiteWindowGroupedOrdinaryCutAt
          (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U q.2 := by
    simpa only [routeBPhysicalRawCutAtRatio, Nat.cast_add, Nat.cast_one, e] using
      allocatedCut_zero_eq_ordinaryCut q.2
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) U Fin.elim0
  have h := hRaw (Fin.elim0 : Fin 0 → Fin 3)
  unfold nativeJetPlaneFamilyMass at h ⊢
  refine lt_of_le_of_lt ?_ h
  refine (le_of_eq (tsum_congr fun q : I => ?_)).trans
    (ENNReal.tsum_comp_le_tsum_of_injective he _)
  rw [hEq]
  rfl

private theorem keptWeightedRawMass_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ budgetFloor fieldFloor : ℝ,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ)
        (cap : ℕ) (a : Fin 3 → Bool → ℂ),
        let D := packet7C3SelectedChart P i
        ∀ (T : RouteBKeptTrajectory D g κ κ' ρ B cap a), budgetFloor ≤ B → fieldFloor ≤ ρ →
          ∀ j, ‖nativeStepRatio D g j‖ < 1/4 →
            ∀ m ≤ cap, RouteBKeptWeightedRawCutMass D g j (T.plane j) m := by
  obtain ⟨C,Γ,τ₀,hC,hΓ,hτ₀,H⟩ := keptWeightedRawMass_of_activity P
  refine ⟨4*C, 8*Real.sqrt Γ, ?_⟩
  intro i g κ κ' ρ B cap a D T hB hField j hz m hm
  obtain ⟨hκ,hκκ',hρ,_,δ,M,hδ,_,hE,hSmall,hPlane,_,_⟩ := (T.rows j).mono_sourceCap hm
  let τ := min κ τ₀
  let U := T.plane j
  let E := ∑' p, boundedSourceInputActivity m τ ρ δ j U p
  have hBound : E ≤ ∑' p, packet9MarkedEnvelopeActivity m ρ δ j M p :=
    ENNReal.tsum_le_tsum (keptActivity_le_envelope (ρ := ρ) (δ := δ)
      ((min_le_left κ τ₀).trans hκκ'.le) hPlane)
  have hSmall' : ENNReal.ofReal B * E < 1 :=
    (mul_le_mul' le_rfl hBound).trans_lt hSmall
  have hC' : 2*(C/Γ) ≤ (2:ℝ)⁻¹ * B := by
    have hDiv := div_le_self hC.le hΓ
    linarith
  have hPay : ENNReal.ofReal (2*(C/Γ)) * E ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)⁻¹ * B) * E :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hC') le_rfl
      _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal B * E) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat, mul_assoc]
      _ ≤ _ := by simpa using mul_le_mul' (le_refl ((2 : ℝ≥0∞)⁻¹)) hSmall'.le
  exact H i g j τ ρ δ U m (lt_min hκ hτ₀) (min_le_right ..) hρ hδ hField hz
    (hBound.trans_lt hE) hPay

private theorem keptSeedOrdinaryNeutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (X : ∀ q : SectorWord 0, VM q.1 0)
    (hSeed : finiteWindowCompensatedPlaneSeedRead D g X) :
    ∀ q, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ X q = 0 := by
  obtain ⟨A,B,hLim,hSum⟩ := hSeed
  apply finiteWindowPreparedFibre_neutral_or_zero_of_setwise D auxiliaryCompensatedSectorWord _ X
    ?_ hSum
  intro p
  change PlaneFlavourNeutral D (auxiliaryCompensatedColors p) ∨ _
  by_cases hp : PlaneFlavourNeutral D (auxiliaryCompensatedColors p)
  · exact Or.inl hp
  right
  rcases p with ⟨k,n,β⟩ | w
  · change ¬ PlaneFlavourNeutral D β at hp
    have h : ¬ ∀ ω : Bool,
        (∑ l, if (β l).1 = ω then (if (β l).2 then (1 : ℤ) else -1) else 0) = 0 :=
      fun h => hp (planeFlavourNeutral_of_retainedChiralityCharge D β h)
    push Not at h
    obtain ⟨ω,hω⟩ := h
    have hf : 2 ≤ 2*(k+1) := by omega
    obtain ⟨V,_,hCut,hPlane⟩ := hLim (2*(k+1)) hf β
    let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    have hZero : A (2*(k+1)) hf β (n+1) = 0 :=
      packet7C3PlaneCoefficient_eq_zero_of_retainedChiralityCharge
        (by omega : 0 < (n+1)+0) (packet7InitialRadius D/2) (packet7InitialRadius_half_pos D)
        top 0 Fin.elim0 β (.inl ⟨0,by omega⟩) ω hω (fun L => V L (n+1)) _
        (fun L => (hCut L top (n+1)).1) (hPlane (n+1)).1
    have hNative (z γ : ℂ) (K : ℤˣ → VM 2 0) :
        nativeSeedOnAuxiliaryWords (nativeCenteredZeroMeasure z γ A K) (.inl ⟨k,n,β⟩) = 0 := by
      change ((1+z)⁻¹ ^ ((2*(k+1))/2) * γ^(n+1)) • A (2*(k+1)) hf β (n+1) = 0
      rw [hZero, smul_zero]
    exact hNative _ _ _
  · exfalso
    apply hp
    have hCol : auxiliaryCompensatedColors (.inr w) =
        nativePositionLocalPairColors (decide (w = 1)) := by
      funext k
      fin_cases k <;> rfl
    rw [hCol]
    exact planeFlavourNeutral_localPairColors D _

private theorem keptOrdinarySuccessorNeutral
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y Y' : SelectedPlaneWords)
    (hStep : RouteBKeptOrdinaryStep D g j Y Y')
    (hCuts : RouteBKeptOrdinaryNeutral D g j Y) :
    ∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ Y' q.1 0 q.2.1 q.2.2 = 0 := by
  classical
  let X := finiteWindowOrdinaryAsPlaneWords (fun q => Y q.1 0 q.2.1 q.2.2)
  let z := nativeStepRatio D (g : ℂ)
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let ν (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) X p.2
  let a (l : NativePositionLocalLabel 0) :=
    (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j X l p) -
      finiteWindowKineticContacts (z (j+1)) 0 l
  have hν (p : I) : PlaneFlavourNeutral D (K p).colors ∨ ν p = 0 := hCuts p
  have hAtom (l : NativePositionLocalLabel 0) :
      PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors 0 l) ∨ a l = 0 := by
    by_cases hl : PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors 0 l)
    · exact Or.inl hl
    right
    have hKin : finiteWindowKineticContacts (z (j+1)) 0 l = 0 := by
      rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
      · rfl
      · change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
        rw [ite_eq_right]
        intro h
        apply hl
        change PlaneFlavourNeutral D β
        rw [h.2]
        exact planeFlavourNeutral_localPairColors D _
      · rfl
    have hContact (p : I) :
        finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j X l p = 0 := by
      unfold finiteWindowGroupedPlaneOrdinaryContact
      rcases l with ⟨β,slope⟩ | β
      · exact quadraticContactAmplitudeP_eq_zero_of_charge _ D _ _ _ β slope (hν p) hl
      · apply finiteWindowQuarticContact_eq_zero_of_noncanonical
        intro h
        apply hl
        change PlaneFlavourNeutral D β
        rw [h]
        exact planeFlavourNeutral_localQuarticColors D
    simp [a, hKin, hContact]
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let colors : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => labels.colors 0 l
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let p (b : S) : SectorWord 0 :=
    ⟨f b, (fun l => (colors b l, receiverJet (d b l) (hd b l))), Fin.elim0⟩
  let row : ∀ b : S, VM (f b) 0
    | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP (1+z (j+1)) ν b
    | .inr l => VectorMeasure.dirac 0 (a l)
  have hNeutral (b : S) : PlaneFlavourNeutral D (Prod.fst ∘ (p b).2.1) ∨ row b = 0 := by
    rcases b with ⟨k,t⟩ | l
    · change PlaneFlavourNeutral D (K k).colors ∨
        nativePositionTrimFamily trim nativePositionTrimGeometryP (1+z (j+1)) ν ⟨k,t⟩ = 0
      exact (hν k).imp_right (fun h => by simp [nativePositionTrimFamily, h, NativePositionTrim.measure_zero])
    · change PlaneFlavourNeutral D (labels.colors 0 l) ∨ VectorMeasure.dirac 0 (a l) = 0
      exact (hAtom l).imp_right (fun h => by simp [h])
  exact finiteWindowPreparedFibre_neutral_or_zero_of_setwise D p row (fun q => Y' q.1 0 q.2.1 q.2.2) hNeutral hStep

private theorem keptOrdinaryNeutral_of_seed_and_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ)
    (cap : ℕ) (a : Fin 3 → Bool → ℂ) :
    let D := packet7C3SelectedChart P i
    ∀ (T : RouteBKeptTrajectory D g κ κ' ρ B cap a),
      RouteBKeptSeedRead D g cap a (T.plane 0) →
      (∀ j, ‖nativeStepRatio D g j‖ < 1/4) →
      ∀ j, RouteBKeptOrdinaryNeutral D g j (T.plane j) := by
  obtain ⟨τ₀,hτ₀,H⟩ := finiteWindowGroupedPlaneCuts_neutral_or_zero_of_weightedWords P
  intro D T hSeed hz
  have hCuts (j : ℕ)
      (hU : ∀ q : SectorWord 0, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨
        T.plane j q.1 0 q.2.1 q.2.2 = 0) :
      RouteBKeptOrdinaryNeutral D g j (T.plane j) := by
    obtain ⟨hκ,hκ',_,_,_,M,_,hM,_,_,hPlane,_,_⟩ := T.rows j
    apply H i (g : ℂ) j 0 le_rfl hτ₀.le (T.plane j) ((hz j).le.trans (by norm_num))
    · intro v
      exact hU ⟨v.1.val, v.2, Fin.elim0⟩
    · intro v
      let : Nonempty (Slots v.1.val 0) := ⟨.inl ⟨0,v.1.property.2⟩⟩
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' 0
        (hκ.trans hκ').le _).trans_lt
        ((hPlane ⟨v.1.val,0,v.2,Fin.elim0⟩
          ⟨v.1.property.1,v.1.property.2,Nat.zero_le _⟩).trans_lt (hM _))
  intro j
  induction j with
  | zero =>
    apply hCuts 0
    rcases hSeed.1 with ⟨_,hZero⟩ | hRead
    · intro q
      exact Or.inr (congrFun hZero q)
    · exact keptSeedOrdinaryNeutral D g _ hRead
  | succ j ih =>
    exact hCuts (j+1) (keptOrdinarySuccessorNeutral D g j _ _ (T.ordinary j) ih)

/-- The kept ShortLag construction carries the weighted cuts, neutral ordinary cuts,
summable ordinary contacts and finite variation on the tables used by the sector reads. -/
theorem routeB_keptTrajectory_withKeptInputs_on_shortLag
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
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithKeptInputsOn sel.P d Z κ κ' ρ B := by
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
  obtain ⟨budgetFloor,fieldFloor,Hprices⟩ := colourGlueInputPricesWithUnary P
  obtain ⟨weightedBudget,weightedField,Hweighted⟩ := keptWeightedRawMass_of_rows P
  let κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose
  have hκ₀ : 0 < κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose_spec.1
  let κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose
  have hκI : 0 < κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose_spec.1
  obtain ⟨B,ρmin,_,hBmin,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ (min 1 (min κ₀ κI))
      (max A (max budgetFloor weightedBudget)) C r dZ (lt_min one_pos (lt_min hκ₀ hκI))
      hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (max (max fieldFloor weightedField) (32 * Real.sqrt (384 / Real.pi^2)))
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ :=
    (le_max_right ..).trans (le_max_right ..)
  have hField : fieldFloor ≤ ρ :=
    (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hWeightedField : weightedField ≤ ρ :=
    (le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..))
  have hAB : A ≤ B := (le_max_left ..).trans hBmin
  have hBudget : budgetFloor ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hBmin)
  have hWeightedBudget : weightedBudget ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans hBmin)
  obtain ⟨κ,κ',dA,_,hκκ',hκcap,hdA,hRows⟩ := hRows ρ (le_max_left ..)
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
  have hz (j : ℕ) : ‖nativeStepRatio D g j‖ < 1/4 :=
    (hNative i g hgZ j).trans_lt (by norm_num)
  have hPrices (j : ℕ) := Hprices i g κ κ' ρ B cap a T hBudget hField j (hz j)
  have hThreshold : κ ≤ min κ₀ κI :=
    hκκ'.le.trans (hκcap.trans (min_le_right ..))
  obtain ⟨hLow, hUnary, hMarked⟩ := colourGlueInputs_of_prices D g κ ρ cap T.plane hPrices
  have hWeighted j := Hweighted i g κ κ' ρ B cap a T hWeightedBudget hWeightedField j (hz j)
  have hNeutral := keptOrdinaryNeutral_of_seed_and_rows P i g κ κ' ρ B cap a T hSeed hz
  have hInputs (j : ℕ) :
      let U := T.plane j
      RouteBKeptWeightedRawCutMassOne D g j cap U ∧
        (∀ m ≤ cap, RouteBKeptWeightedRawCutMass D g j U m) ∧
        RouteBKeptWeightedOrdinaryCutMass D g j U ∧ RouteBKeptOrdinaryNeutral D g j U ∧
        RouteBKeptOrdinaryContactsSummable D g j U ∧ RouteBKeptTableFiniteVariation U := by
    let U := T.plane j
    have hOrd := keptWeightedOrdinaryMass_of_raw D g j U (hWeighted j 0 (Nat.zero_le _))
    refine ⟨hWeighted j 1, hWeighted j, hOrd, hNeutral j, ?_, ?_⟩
    · obtain ⟨τ,a,hτ,ha,hMass⟩ := hOrd
      exact finiteWindowGroupedPlaneOrdinaryContact_summable_of_pretrimMass
        D (nativeStepRatio D g j) 1 j τ a hτ ha U hMass
    · intro n β
      exact complexMeasure_isFiniteMeasure_variation _
  refine ⟨T,hSeed,hThreshold.trans (min_le_left ..),hThreshold.trans (min_le_right ..),
    hLow,hUnary,hInputs,hMarked,?_⟩
  exact hOrders i g κ κ' ρ B cap (Z i g) hAB hWide
    (fun j => (hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ) (hCut i g hgZ)
    hgσ (hPhysical i) (fun j m _ _ => hReady j m) hRatioBall T

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

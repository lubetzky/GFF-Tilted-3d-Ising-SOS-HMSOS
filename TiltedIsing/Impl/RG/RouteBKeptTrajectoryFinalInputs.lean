-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryKeptInputsSupplied
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryUnaryAction
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedCuts
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedLocal
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryKeptInputsSupplied
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryRawCutPriceOne
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagVariation
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryShortLagSharedPredecessor
import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOrdinarySuccessor
import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlaneContactSummability
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Final inputs on the kept ShortLag trajectory -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- Weighted family mass of the ordered ordinary occurrences before grouping by output word. -/
@[expose] noncomputable def RouteBKeptOrdinaryOccurrenceMass (D : AdaptedInfraredCutoffData)
    (g : ℝ) (j : ℕ) (κ : ℝ) (U : SelectedPlaneWords) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    let R := ((2 : ℝ)^j)⁻¹
    let Occ := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let word (x : Occ) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let occurrence (x : Occ) : VM (word x).1 0 :=
      selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    nativeJetPlaneFamilyMass (fun x : Occ => (word x).1) κ a R R
      (fun x => selectedPlaneDirections ∘ (word x).2.1) occurrence < ⊤

/-- The kept ShortLag tables carry the action thresholds and the ordinary occurrence mass. -/
@[expose] def RouteBKeptPhysicalLogOrdersWithFinalInputsOn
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
      0 < κ ∧
      κ ≤ (routeB_unaryAction_core P).choose ∧
      κ ≤ (routeB_colourGlueOn_of_rowSumAction P).choose ∧
      κ ≤ (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose ∧
      κ ≤ (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose ∧
      (∀ j, RouteBKeptOrdinaryOccurrenceMass D g j κ (T.plane j)) ∧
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

private theorem keptOrdinaryOccurrenceMass_of_rows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ budgetFloor fieldFloor κMass : ℝ, 0 < κMass ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ)
        (cap : ℕ) (a : Fin 3 → Bool → ℂ),
        let D := packet7C3SelectedChart P i
        ∀ (T : RouteBKeptTrajectory D g κ κ' ρ B cap a), budgetFloor ≤ B → fieldFloor ≤ ρ →
          κ ≤ κMass → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/9) →
          ∀ j, RouteBKeptOrdinaryOccurrenceMass D g j κ (T.plane j) := by
  obtain ⟨t,Γ,κMass,ht,_,hκMass,H⟩ :=
    packet9RouteB_generatedOrdinarySuccessor_and_rowMass_of_degreeSum P
  refine ⟨4*t,16*Real.sqrt Γ,κMass,hκMass,?_⟩
  intro i g κ κ' ρ B cap a D T hBudget hField hCap hz j
  obtain ⟨hκ,hκκ',hρ,hB,δ,M,_,_,_,hSmall,hPlane,_,_⟩ :=
    (T.rows j).mono_sourceCap (Nat.zero_le cap)
  let U := T.plane j
  let x := ∑' p, packet9MarkedEnvelopeActivity 0 ρ δ j M p
  have hX : x < ENNReal.ofReal B⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hB, ← one_div]
    exact (ENNReal.lt_div_iff_mul_lt
      (.inl (ENNReal.ofReal_pos.mpr hB).ne') (.inl ENNReal.ofReal_ne_top)).mpr
        (by simpa only [mul_comm] using hSmall)
  have hOrdinary : (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      boundedSourceInputActivity 0 κ ρ 1 j U ⟨f,0,v⟩) ≤ ENNReal.ofReal B⁻¹ := by
    let I := Σ f : ℕ, (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3)
    let p (v : I) : PlaneInputIndex := ⟨v.1,0,v.2⟩
    have hp : Function.Injective p := by
      rintro ⟨f,v⟩ ⟨f',v'⟩ h
      cases h
      rfl
    have hZero (v : I) : boundedSourceInputActivity 0 κ ρ 1 j U (p v) =
        boundedSourceInputActivity 0 κ ρ δ j U (p v) := by
      rcases v with ⟨f,v⟩
      simp only [p,boundedSourceInputActivity,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
    rw [← ENNReal.tsum_sigma' (f := fun v : I => boundedSourceInputActivity 0 κ ρ 1 j U (p v))]
    simp_rw [hZero]
    exact ((ENNReal.tsum_comp_le_tsum_of_injective hp _).trans
      (ENNReal.tsum_le_tsum (keptActivity_le_envelope hκκ'.le hPlane))).trans hX.le
  have hPay : t * B⁻¹ < 1/2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hB]
    linarith
  obtain ⟨_,hOccurrence,_,_⟩ :=
    H i g κ ρ B⁻¹ j 0 hκ.le hCap (hz j) (hz (j+1)) hρ hField
      (inv_nonneg.mpr hB.le) hPay U hOrdinary
  exact ⟨3*ρ/4,by positivity,hOccurrence.1⟩

private theorem keptFinalInputsThresholds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (κMass : ℝ) (hκMass : 0 < κMass) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ : ℝ, κ ≤ κmax →
      κ ≤ (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose ∧
      κ ≤ (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose ∧
      κ ≤ (routeB_unaryAction_core P).choose ∧
      κ ≤ (routeB_colourGlueOn_of_rowSumAction P).choose ∧
      κ ≤ (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose ∧
      κ ≤ (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose ∧
      κ ≤ κMass := by
  let κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose
  have hκ₀ : 0 < κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose_spec.1
  let κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose
  have hκI : 0 < κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose_spec.1
  let κUnary := (routeB_unaryAction_core P).choose
  have hκUnary : 0 < κUnary := (routeB_unaryAction_core P).choose_spec.1
  let κGlue := (routeB_colourGlueOn_of_rowSumAction P).choose
  have hκGlue : 0 < κGlue := (routeB_colourGlueOn_of_rowSumAction P).choose_spec.1
  let κOrd := (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose
  have hκOrd : 0 < κOrd := (packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P).choose_spec.1
  let κLocal := (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose
  have hκLocal : 0 < κLocal :=
    (packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P).choose_spec.1
  let κActions := min (min κUnary κGlue) (min κOrd κLocal)
  let κmax := min 1 (min (min κ₀ κI) (min κActions κMass))
  have hκmax : 0 < κmax :=
    lt_min one_pos (lt_min (lt_min hκ₀ hκI)
      (lt_min (lt_min (lt_min hκUnary hκGlue) (lt_min hκOrd hκLocal)) hκMass))
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  have hCore : κ ≤ min κ₀ κI := hκ.trans ((min_le_right ..).trans (min_le_left ..))
  have hFinal : κ ≤ min κActions κMass := hκ.trans ((min_le_right ..).trans (min_le_right ..))
  have hActions : κ ≤ κActions := hFinal.trans (min_le_left ..)
  have hUnaryGlue : κ ≤ min κUnary κGlue := hActions.trans (min_le_left ..)
  have hOrdLocal : κ ≤ min κOrd κLocal := hActions.trans (min_le_right ..)
  exact ⟨hCore.trans (min_le_left ..),hCore.trans (min_le_right ..),
    hUnaryGlue.trans (min_le_left ..),hUnaryGlue.trans (min_le_right ..),
    hOrdLocal.trans (min_le_left ..),hOrdLocal.trans (min_le_right ..),hFinal.trans (min_le_right ..)⟩

private theorem keptTrajectory_withFinalInputs_of_flatBeta_and_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε C r dZ : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hC : 0 ≤ C) (hr : 0 < r) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < r →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        C*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201)
    (hBallUV : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ (m : ℕ), 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ),
        Packet9FourierSupportedIn band J → ∀ j, ∃ δ B,
          Packet9SignedShellUniformRatioBall (packet7C3SelectedChart P i) g J j δ B) :
    ∃ d > (0 : ℝ), ∃ Z', P267RatioPeriodPassage P d Z' ∧
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithFinalInputsOn P d Z' κ κ' ρ B := by
  obtain ⟨σ,hσ,hPhysical⟩ := packet9UVPhysicalBall_on_vacuumPacket P
  obtain ⟨dReg,hdReg,hReg⟩ := selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall
    P D₀ ε C r hε hsmall hC hr hFlat hσ
    (fun i {L} hPos hSide => hPhysical i (L := L) hPos hSide Fin.elim0 Fin.elim0)
  obtain ⟨dVac,hdVac,hVac⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    P D₀ C r dZ hC hr hdZ hFlat Z hCut hPeriod hNative
  obtain ⟨A,hA,hOrders⟩ := routeB_keptTrajectory_witnessAndVariation_of_physicalGuards P
  obtain ⟨budgetFloor,fieldFloor,Hprices⟩ := colourGlueInputPricesWithUnary P
  obtain ⟨weightedBudget,weightedField,Hweighted⟩ := keptWeightedRawMass_of_rows P
  obtain ⟨massBudget,massField,κMass,hκMass,Hmass⟩ := keptOrdinaryOccurrenceMass_of_rows P
  obtain ⟨κmax,hκmax,hThresholds⟩ := keptFinalInputsThresholds P κMass hκMass
  obtain ⟨B,ρmin,_,hBmin,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ κmax
      (max (max A (max budgetFloor weightedBudget)) massBudget) C r dZ hκmax
      hC hr hdZ hFlat Z hCut hPeriod hNative
  let oldField := max (max fieldFloor weightedField) (32 * Real.sqrt (384 / Real.pi^2))
  let ρ := max ρmin (max oldField massField)
  have hOldField : oldField ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ := (le_max_right ..).trans hOldField
  have hField : fieldFloor ≤ ρ :=
    (le_max_left ..).trans ((le_max_left ..).trans hOldField)
  have hWeightedField : weightedField ≤ ρ :=
    (le_max_right ..).trans ((le_max_left ..).trans hOldField)
  have hMassField : massField ≤ ρ := (le_max_right ..).trans (le_max_right ..)
  have hOldBudget : max A (max budgetFloor weightedBudget) ≤ B :=
    (le_max_left ..).trans hBmin
  have hAB : A ≤ B := (le_max_left ..).trans hOldBudget
  have hBudget : budgetFloor ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hOldBudget)
  have hWeightedBudget : weightedBudget ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans hOldBudget)
  have hMassBudget : massBudget ≤ B := (le_max_right ..).trans hBmin
  obtain ⟨κ,κ',dA,hκ,hκκ',hκcap,hdA,hRows⟩ := hRows ρ (le_max_left ..)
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
    hBallUV i g hgZ m hm J band hJ j
  have hz (j : ℕ) : ‖nativeStepRatio D g j‖ < 1/4 :=
    (hNative i g hgZ j).trans_lt (by norm_num)
  have hPrices (j : ℕ) := Hprices i g κ κ' ρ B cap a T hBudget hField j (hz j)
  obtain ⟨hShared,hHistory,hUnaryCap,hGlue,hOrdinary,hLocal,hMassCap⟩ :=
    hThresholds κ (hκκ'.le.trans hκcap)
  have hOccurrence := Hmass i g κ κ' ρ B cap a T hMassBudget hMassField hMassCap
    (fun j => (hNative i g hgZ j).trans (by norm_num))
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
  refine ⟨T,hSeed,hShared,hHistory,hκ,hUnaryCap,hGlue,hOrdinary,hLocal,hOccurrence,
    hLow,hUnary,hInputs,hMarked,?_⟩
  exact hOrders i g κ κ' ρ B cap (Z i g) hAB hWide
    (fun j => (hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ) (hCut i g hgZ)
    hgσ (hPhysical i) (fun j m _ _ => hReady j m) hRatioBall T

/-- The kept ShortLag construction supplies the consumer thresholds and weighted ordinary
occurrence mass on the same tables as the earlier witnesses and sector inputs. -/
theorem routeB_keptTrajectory_withFinalInputs_on_shortLag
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
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithFinalInputsOn sel.P d Z κ κ' ρ B := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  let P := sel.P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag hBulk hL hksw hPrinted F hF D₀
  exact keptTrajectory_withFinalInputs_of_flatBeta_and_ratioPassages P D₀ ε C r dZ
    hε hsmall hC hr hdZ hFlat Z hCut hPeriod hNative
    (fun i g hg m hm J band hJ => (hBallUV i g hg hm J band hJ).1)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

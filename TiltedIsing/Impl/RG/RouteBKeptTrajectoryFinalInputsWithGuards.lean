-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptCoupledScalarExit
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs
import all TiltedIsing.Impl.RG.RouteBKeptTrajectoryFinalInputs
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

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped BigOperators ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3

/-- The strict native ratio bound and the eventual two-mark regularity on the selected disc. -/
@[expose] def RouteBKeptScalarWindowGuardsOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    let D := packet7C3SelectedChart P i
    (∀ j, ‖nativeStepRatio D g j‖ < 1/4) ∧
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j)

/-- The final kept-trajectory inputs and the scalar window guards on one disc and ratio history. -/
@[expose] def RouteBKeptFinalInputsWithGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage P d Z ∧
    ∃ κ κ' ρ B : ℝ, P267RatioCutoffPassage P d Z ∧
      (routeB_keptCoupledScalarExit_of_windowGuards P).choose ≤ B ∧
      32 * Real.sqrt (384 / Real.pi^2) ≤ ρ ∧
      RouteBKeptScalarWindowGuardsOn P d ∧
      RouteBKeptPhysicalLogOrdersWithFinalInputsOn P d Z κ κ' ρ B

private theorem keptTrajectory_withFinalInputsAndWindowGuards_of_flatBeta_and_ratioPassages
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
    RouteBKeptFinalInputsWithGuards P := by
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
  let C₀ := (routeB_keptCoupledScalarExit_of_windowGuards P).choose
  obtain ⟨B,ρmin,_,hBmin,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ κmax
      (max (max (max A (max budgetFloor weightedBudget)) massBudget) C₀) C r dZ hκmax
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
  have hFinalBudget : max (max A (max budgetFloor weightedBudget)) massBudget ≤ B :=
    (le_max_left ..).trans hBmin
  have hExitBudget : C₀ ≤ B := (le_max_right ..).trans hBmin
  have hOldBudget : max A (max budgetFloor weightedBudget) ≤ B :=
    (le_max_left ..).trans hFinalBudget
  have hAB : A ≤ B := (le_max_left ..).trans hOldBudget
  have hBudget : budgetFloor ≤ B := (le_max_left ..).trans ((le_max_right ..).trans hOldBudget)
  have hWeightedBudget : weightedBudget ≤ B :=
    (le_max_right ..).trans ((le_max_right ..).trans hOldBudget)
  have hMassBudget : massBudget ≤ B := (le_max_right ..).trans hFinalBudget
  obtain ⟨κ,κ',dA,hκ,hκκ',hκcap,hdA,hRows⟩ := hRows ρ (le_max_left ..)
  obtain ⟨dG,hdG,hGuard⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε
    hε hsmall hσ (fun i L hPos hSide => hPhysical i hPos hSide Fin.elim0 Fin.elim0)
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let d := min (min dA dG) (min (min dZ σ.val) (min dReg dVac))
  have hd : 0 < d := lt_min (lt_min hdA hdG) (lt_min (lt_min hdZ hσ') (lt_min hdReg hdVac))
  have hdZ' : d ≤ dZ :=
    (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  let a (col : Fin 3) (χ : Bool) : ℂ := if col = packet9MarkedChiralityColour χ then 1 else 0
  let windowData (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d) :=
    let hgG := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
    let hRegular := hReg i g
      (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    let hG := hGuard i g hgG a
      (hRegular.mono fun L hL hPos => (hL hPos).mono fun N hN B col => hN _)
    And.intro hG hRegular
  have hReady (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
      (j m : ℕ) : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
      RouteBMarkedScalarWindowRegularity ⟨packet7C3SelectedChart P i,L,hL,N⟩ g j m := by
    let D := packet7C3SelectedChart P i
    obtain ⟨hG,hRegular⟩ := windowData i g hg
    have hVacuum := hVac i g
      (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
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
  have hStrict (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d) (j : ℕ) :
      ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ < 1/4 :=
    (hNative i g (hg.trans_le hdZ') j).trans_lt (by norm_num)
  refine ⟨d,hd,Z,(fun i g hg => hPeriod i g (hg.trans_le hdZ')),κ,κ',ρ,B,
    (fun i g hg => hCut i g (hg.trans_le hdZ')),hExitBudget,hWide,?_,?_⟩
  · intro i g hg
    refine ⟨hStrict i g hg, fun j => (hReady i g hg j 2).mono fun L hL hPos => ?_⟩
    exact (hL hPos).mono fun N hN => hN.2
  intro i g hg cap hCap D
  have hgA := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgZ := hg.trans_le hdZ'
  have hgσ : ‖(g : ℂ)‖₊ < σ := by
    have h := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
    exact_mod_cast (show ‖(g : ℂ)‖ < (σ : ℝ) by simpa [Complex.norm_real, Real.norm_eq_abs] using h)
  obtain ⟨hG,hRegular⟩ := windowData i g hg
  have hAll := hRows i g hgA a ((hG.and hRegular).mono fun L hL hPos =>
    ((hL.1 hPos).and (hL.2 hPos)).mono fun _ hN =>
      ⟨hN.1.1,hN.1.2.1,fun {_} F => hN.2 (packet9BareProfileFourier F (packet9InitialDensity D g)),hN.1.2.2.2⟩)
  obtain ⟨T,hSeed⟩ := hAll cap hCap
  have hRatioBall (j m : ℕ) (hm : 0 < m) (_ : m ≤ cap)
      (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ)
      (hJ : Packet9FourierSupportedIn band J) :
      ∃ δ B', Packet9SignedShellUniformRatioBall D g J j δ B' :=
    hBallUV i g hgZ m hm J band hJ j
  have hz := hStrict i g hg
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
    hgσ (hPhysical i) (fun j m _ _ => hReady i g hg j m) hRatioBall T

/-- The kept ShortLag construction retains its final inputs and the coupled scalar exit
guards on the same disc, at the same prices and on the same cutoff-free ratio history. -/
theorem routeB_keptTrajectory_withFinalInputsAndWindowGuards_on_shortLag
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
    RouteBKeptFinalInputsWithGuards sel.P := by
  intro ε hε hsmall hSelected F hF D₀ sel
  let I := (hSelected F hF).choose
  let P := sel.P
  have hScale := packet10_selectedShortLagFamily_scale_le_flatBetaCap hBulk hL hksw hPrinted F hF
  obtain ⟨r,C,hr,hC,hFlat⟩ := (packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    I.hRun.support hPrinted).choose_spec.2 sel hScale
  obtain ⟨dZ,hdZ,Z,hCut,hPeriod,hNative,hBallUV⟩ :=
    packet9RatioPassagesShellBallAndUV_on_shortLag hBulk hL hksw hPrinted F hF D₀
  exact keptTrajectory_withFinalInputsAndWindowGuards_of_flatBeta_and_ratioPassages P D₀ ε C r dZ
    hε hsmall hC hr hdZ hFlat Z hCut hPeriod hNative
    (fun i g hg m hm J band hJ => (hBallUV i g hg hm J band hJ).1)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

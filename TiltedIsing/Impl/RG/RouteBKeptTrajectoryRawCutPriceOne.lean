-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueMarked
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

/-! # Unary raw-cut prices on the kept ShortLag trajectory -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters

/-- Cutoff-free absolute summability of the raw cuts in each one-mark fibre. -/
@[expose] noncomputable def RouteBKeptRawCutPriceOne (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j M : ℕ) (U : SelectedPlaneWords) : Prop :=
  ∀ {f : ℕ} (_hf : 0 < f) (col : Fin 1 → Fin 3), 1 ≤ M →
    let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col U
    let z := nativeStepRatio D g (j+1)
    ∀ β : ReceiverLegs f, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
      ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤

/-- The kept trajectory carries the physical logarithmic-order witnesses and plane
variation, both comparison thresholds, and the low-degree row mass together with
the marked shared-predecessor inputs and the unary raw-cut price. -/
@[expose] def RouteBKeptPhysicalLogOrdersWithColourGlueInputsAndRawCutPriceOneOn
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

private theorem colourGlueInputPricesWithUnary
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ budgetFloor fieldFloor : ℝ,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ B : ℝ) (cap : ℕ)
        (a : Fin 3 → Bool → ℂ),
        let D := packet7C3SelectedChart P i
        ∀ (T : RouteBKeptTrajectory D g κ κ' ρ B cap a),
          budgetFloor ≤ B → fieldFloor ≤ ρ →
          ∀ j, ‖nativeStepRatio D g j‖ < 1/4 →
            RouteBKeptInputActivity κ ρ j cap (T.plane j) ∧
            RouteBKeptRowMass (fun _ => True) D g j cap (T.plane j) ∧
            RouteBKeptRawCutPrice D g j cap (T.plane j) ∧
            RouteBKeptRawCutPriceOne D g j cap (T.plane j) := by
  obtain ⟨Cmass,_,Hmass⟩ := keptOccurrenceMass_of_activity P
  obtain ⟨Craw,Γ,hCraw,hΓ,Hraw⟩ := keptRawFibrePrice_of_activity P
  refine ⟨max Cmass (4*Craw), max (8 * Real.sqrt Γ) (32 * Real.sqrt (384 / Real.pi^2)), ?_⟩
  intro i g κ κ' ρ B cap a D T hBudget hField j hz
  have hMassB : Cmass ≤ B := (le_max_left ..).trans hBudget
  have hRawB : 4*Craw ≤ B := (le_max_right ..).trans hBudget
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ := (le_max_right ..).trans hField
  have hRawWide : 8 * Real.sqrt Γ ≤ ρ := (le_max_left ..).trans hField
  obtain ⟨hκ,hκκ',hρ,_⟩ := T.rows j
  have hActivities (m : ℕ) (hm : m ≤ cap) :
      let U := T.plane j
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
  refine ⟨fun k _ => keptDegreeSum_lt_top hδ hActivity k, ?_, ?_⟩
  · intro f m hf _ hm β col
    exact Hmass i g j cap ρ δ (T.plane j) hρ hδ hWide
      (hz.le.trans (by norm_num)) hZero
      ((mul_le_mul' (ENNReal.ofReal_le_ofReal hMassB) le_rfl).trans_lt hSmall) hm hf col β
  have rawPrice (m : ℕ) (hm : m ≤ cap) (col : Fin m → Fin 3) (f : ℕ) :
      let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col (T.plane j)
      let z := nativeStepRatio D g (j+1)
      ∀ β : ReceiverLegs f, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
        ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤ := by
    let U := T.plane j
    obtain ⟨δ',hδ',_,hRawE,hRawSmall⟩ := hActivities m hm
    have hPay : ENNReal.ofReal (2*(Craw/Γ)) *
        (∑' p, boundedSourceInputActivity m 0 ρ δ' j U p) ≤ (2 : ℝ≥0∞)⁻¹ := by
      have hC : 2*(Craw/Γ) ≤ (2:ℝ)⁻¹ * B := by
        have hDiv : Craw/Γ ≤ Craw := div_le_self hCraw.le hΓ
        linarith
      calc
        _ ≤ ENNReal.ofReal ((2:ℝ)⁻¹ * B) * _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl
        _ = (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal B *
            (∑' p, boundedSourceInputActivity m 0 ρ δ' j U p)) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
                ENNReal.ofReal_ofNat, mul_assoc]
        _ ≤ _ := by simpa using mul_le_mul' (le_refl ((2 : ℝ≥0∞)⁻¹)) hRawSmall.le
    exact Hraw i g j ρ δ' U col hρ hδ' hRawWide hz hRawE hPay f
  exact ⟨fun {n f} _ col hm => rawPrice (n+2) hm col f,
    fun {f} _ col hm => rawPrice 1 hm col f⟩

private theorem colourGlueInputs_of_prices
    (D : AdaptedInfraredCutoffData) (g κ ρ : ℝ) (cap : ℕ) (U : ℕ → SelectedPlaneWords)
    (hPrices : ∀ j, RouteBKeptInputActivity κ ρ j cap (U j) ∧
      RouteBKeptRowMass (fun _ => True) D g j cap (U j) ∧
      RouteBKeptRawCutPrice D g j cap (U j) ∧ RouteBKeptRawCutPriceOne D g j cap (U j)) :
    (∀ j, RouteBKeptRowMass (· < 2) D g j cap (U j)) ∧
    (∀ j, RouteBKeptRawCutPriceOne D g j cap (U j)) ∧
    (∀ j n, n + 2 ≤ cap →
      let V := U j
      (∀ k ≤ cap, (∑' k', ∑' v : (Fin k' → SelectedPlaneLeg) × (Fin k → Fin 3),
        boundedSourceInputActivity cap κ ρ 1 j V ⟨k',k,v⟩) < ⊤) ∧
      ∀ {f : ℕ} (hf : 0 < f) (col : Fin (n+2) → Fin 3),
        let raw := routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col V
        let z := nativeStepRatio D g (j+1)
        let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := n+2) β) :=
          selectedPlaneOccurrenceRow d D g j V col (.inl ⟨0,hf⟩)
        (∀ β, (∑' p : (routeBPhysicalCutLabel col) ⁻¹' {⟨f, β, col⟩},
          ((1+z)⁻¹ ^ (((routeBPhysicalCutLabel col) p.val).1 / 2) • raw p.val).variation univ) ≠ ⊤) ∧
        (∀ β, (∑' d, (row β d).variation univ) < ⊤)) := by
  refine ⟨?_, fun j => (hPrices j).2.2.2, ?_⟩
  · intro j f n hf _ hm β col
    exact (hPrices j).2.1 hf trivial hm β col
  · intro j n hn
    refine ⟨(hPrices j).1, ?_⟩
    intro f hf col
    exact ⟨(hPrices j).2.2.1 hf col hn, fun β => (hPrices j).2.1 hf trivial hn β col⟩

/-- A single kept ShortLag trajectory provides both integrability thresholds and
the occurrence row mass in degrees zero and one, the marked inputs, and the
unary raw-cut price at every depth. -/
theorem routeB_keptTrajectory_withColourGlueInputsAndRawCutPriceOne_on_shortLag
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
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithColourGlueInputsAndRawCutPriceOneOn sel.P d Z κ κ' ρ B := by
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
  let κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose
  have hκ₀ : 0 < κ₀ := (routeB_markedSuccessorAction_eq_of_sharedPredecessor P).choose_spec.1
  let κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose
  have hκI : 0 < κI := (packet9RouteB_historyIntegrable_of_jointDegreeSums P).choose_spec.1
  obtain ⟨B,ρmin,_,hBmin,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ (min 1 (min κ₀ κI))
      (max A budgetFloor) C r dZ (lt_min one_pos (lt_min hκ₀ hκI))
      hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (max fieldFloor (32 * Real.sqrt (384 / Real.pi^2)))
  have hWide : 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ :=
    (le_max_right ..).trans (le_max_right ..)
  have hField : fieldFloor ≤ ρ := (le_max_left ..).trans (le_max_right ..)
  have hAB : A ≤ B := (le_max_left ..).trans hBmin
  have hBudget : budgetFloor ≤ B := (le_max_right ..).trans hBmin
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
  refine ⟨T,hSeed,hThreshold.trans (min_le_left ..),hThreshold.trans (min_le_right ..),
    hLow,hUnary,hMarked,?_⟩
  exact hOrders i g κ κ' ρ B cap (Z i g) hAB hWide
    (fun j => (hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ) (hCut i g hgZ)
    hgσ (hPhysical i) (fun j m _ _ => hReady j m) hRatioBall T

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryAllDepths
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryWitness

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersUpTo
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages
import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

/-! # Finite plane variation on the kept ShortLag trajectory -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters

/-- The kept period and plane tables carry the physical logarithmic-order witnesses,
finite total plane history variation, and finite weighted variation of the input words. -/
@[expose] def RouteBKeptPhysicalLogOrdersWithPlaneVariationOn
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
      ∀ j m (hm : 0 < m), m ≤ cap →
        (∑' o : Packet9MarkedOccurrence m,
          (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j (T.plane j) o).variation Set.univ) < ⊤ ∧
        (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
          (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
            ∂(T.plane j f n β col).variation) < ⊤) ∧
        RouteBPhysicalWitnessAt D g (Z i g) j m hm (T.period j) (T.plane j)

private theorem routeB_keptTrajectory_witnessAndVariation_of_physicalGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (κ κ' ρ B : ℝ) (cap : ℕ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      C ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      (∀ j, ‖nativeStepRatio D (g : ℂ) j‖ < 1/4) →
      (∀ j, Tendsto (Z j) atTop (𝓝 (nativeStepRatio D (g : ℂ) j))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z j L))) →
      ∀ {σ : ℝ≥0}, ‖(g : ℂ)‖₊ < σ →
      (∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ) →
      (∀ j m, 0 < m → m ≤ cap → ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
        RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m) →
      (∀ j m, 0 < m → m ≤ cap → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ),
        Packet9FourierSupportedIn band J → ∃ δ B, Packet9SignedShellUniformRatioBall D g J j δ B) →
      ∀ T : RouteBKeptTrajectory D g κ κ' ρ B cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0),
      ∀ j m (hm : 0 < m), m ≤ cap →
        (∑' o : Packet9MarkedOccurrence m,
          (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j (T.plane j) o).variation Set.univ) < ⊤ ∧
        (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
          (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
            ∂(T.plane j f n β col).variation) < ⊤) ∧
        RouteBPhysicalWitnessAt D g Z j m hm (T.period j) (T.plane j) := by
  obtain ⟨C,hC,H⟩ := routeB_fixedPeriodOrders_of_keptRows P
  refine ⟨C,hC,?_⟩
  intro i g κ κ' ρ B cap Z D hCB hWide hNative hPeriod hCut σ hg hPhysical hReg hBall T j m hm hmc
  obtain ⟨hVariation,hWordVariation,hRead⟩ := H i g j m hm κ κ' ρ B (Z j) hCB hWide
    (hNative j) (hPeriod j) (hCut j) (hReg j m hm hmc)
    (T.cutoff j) (T.period j) (T.plane j) ((T.rows j).mono_sourceCap hmc)
  refine ⟨hVariation,hWordVariation,?_⟩
  intro J band hJ
  obtain ⟨δ,B',hBall⟩ := hBall j m hm hmc J band hJ
  obtain ⟨bound,hBound,hFixed,hOuter⟩ := hRead J band hJ
  have hMoving := packet9MarkedCutoffFree_read_tendsto_of_ratioBall D g J j Z hJ hg
    hPhysical hBall (fun k _ => hPeriod k) (fun k _ => hCut k)
  refine ⟨δ,B',hBall,bound,hBound,?_,hOuter⟩
  filter_upwards [hMoving,hFixed] with L hMoving hFixed hPos
  exact ⟨(hFixed hPos).1,(hFixed hPos).2.1,(hMoving hPos).2⟩

/-- The canonical ShortLag trajectory carries the signed plane occurrence
variation and physical logarithmic-order witnesses on the same tables. -/
theorem routeB_keptTrajectory_withWitnessesAndPlaneVariation_on_shortLag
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
      ∃ κ κ' ρ B : ℝ, RouteBKeptPhysicalLogOrdersWithPlaneVariationOn sel.P d Z κ κ' ρ B := by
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
  obtain ⟨B,ρmin,_,hAB,_,hRows⟩ :=
    routeB_keptTrajectory_of_flatBeta_and_uvGuards P D₀ 1 A C r dZ
      one_pos hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (32 * Real.sqrt (384 / Real.pi^2))
  obtain ⟨κ,κ',dA,_,_,_,hdA,hRows⟩ := hRows ρ (le_max_left ..)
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
  refine ⟨T,hSeed,?_⟩
  exact hOrders i g κ κ' ρ B cap (Z i g) hAB (le_max_right ..)
    (fun j => (hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ) (hCut i g hgZ)
    hgσ (hPhysical i) (fun j m _ _ => hReady j m) hRatioBall T

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

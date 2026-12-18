-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersUpTo
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioTransportedFromPassages
import TiltedIsing.Impl.RG.FiniteWindowMarkedSelectedPlaneLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity

/-! # The fixed-period logarithmic orders on canonical ShortLag -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer
open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters

/-- The physical orders on the selected member use prepared period and plane
words chosen before the test profiles. The two limits use the same physical
window shell and the same period-dependent ratio history. -/
@[expose] def RouteBPhysicalLogOrdersOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ i (g : ℝ), |g| < d →
    let D := packet7C3SelectedChart P i
    ∀ j m (hm : 0 < m), ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
    ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ), Packet9FourierSupportedIn band J →
      let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
        gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
      let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) V
      ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g (Z i g) J j L)))) ∧
        ∀ n, Tendsto (fun L => periodOrder L n) atTop
          (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n))

/-- The physical orders on the selected member use prepared period and plane
words chosen before the test profiles. The two limits use the same physical
window shell and the same period-dependent ratio history. The total
variation of the plane histories is finite on the selected words. -/
@[expose] def RouteBPhysicalLogOrdersWithPlaneVariationOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ i (g : ℝ), |g| < d →
    let D := packet7C3SelectedChart P i
    ∀ j m (hm : 0 < m), ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
    (∑' o : Packet9MarkedOccurrence m,
      (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j Y o).variation Set.univ) < ⊤ ∧
    ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ), Packet9FourierSupportedIn band J →
      let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
        gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
      let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) V
      ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g (Z i g) J j L)))) ∧
        ∀ n, Tendsto (fun L => periodOrder L n) atTop
          (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n))

/-- The physical orders on the selected member use prepared period and plane
words chosen before the test profiles. The two limits use the same physical
window shell and the same period-dependent ratio history. The individual plane words have finite spatial mass through the given source cap. -/
@[expose] def RouteBPhysicalLogOrdersWithPlaneWordMassOn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ i (g : ℝ), |g| < d →
    let D := packet7C3SelectedChart P i
    ∀ j m (hm : 0 < m), ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
    (∑' o : Packet9MarkedOccurrence m,
      (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j Y o).variation Set.univ) < ⊤ ∧
    (∃ κ > 0, ∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
      (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(Y f n β col).variation) < ⊤) ∧
    ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ), Packet9FourierSupportedIn band J →
      let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
        gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
      let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) V
      ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g (Z i g) J j L)))) ∧
        ∀ n, Tendsto (fun L => periodOrder L n) atTop
          (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n))

/-- The ShortLag chooser supplies all physical orders at each positive
source arity on one coupling disc, through both limits on the physical side. -/
theorem routeB_physicalLogOrdersWithPlaneWordMass_on_shortLag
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
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧ RouteBPhysicalLogOrdersWithPlaneWordMassOn sel.P d Z := by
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
  obtain ⟨A,hA,hOrders⟩ := routeB_selectedFixedPeriodLogOrdersWithPlaneWordMass_of_markedRowsUpTo P
  obtain ⟨B,ρmin,_,hAB,_,hRows⟩ :=
    selectedP267MarkedRowsUpTo_allDepths_of_flatBeta_and_uvGuards P D₀ 1 A C r dZ
      one_pos hC hr hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (32 * Real.sqrt (384 / Real.pi^2))
  obtain ⟨κ,κ',dA,hκ,hκ',_,hdA,hRows⟩ := hRows ρ (le_max_left ..)
  obtain ⟨dG,hdG,hGuard⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε
    hε hsmall hσ (fun i L hPos hSide => hPhysical i hPos hSide Fin.elim0 Fin.elim0)
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let d := min (min dA dG) (min (min dZ σ.val) (min dReg dVac))
  have hd : 0 < d := lt_min (lt_min hdA hdG) (lt_min (lt_min hdZ hσ') (lt_min hdReg hdVac))
  have hdZ' : d ≤ dZ :=
    (min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..))
  refine ⟨d,hd,Z,(fun i g hg => hPeriod i g (hg.trans_le hdZ')),?_⟩
  intro i g hg D j m hm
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
  have hReady : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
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
  have hMarks := (hAll (max 2 m) (le_max_left ..) j).mono_sourceCap (le_max_right ..)
  obtain ⟨V,Y,hPlaneMass,hWordMass,hRead⟩ := hOrders i g j m hm κ κ' ρ B (Z i g j) hAB (le_max_right ..)
    ((hNative i g hgZ j).trans_lt (by norm_num)) (hPeriod i g hgZ j) (hCut i g hgZ j) hReady hMarks
  refine ⟨V,Y,hPlaneMass,⟨κ',hκ.trans hκ',hWordMass⟩,?_⟩
  intro J band hJ
  obtain ⟨δ,B',hBall⟩ := (hBallUV i g hgZ hm J band hJ).1 j
  obtain ⟨bound,hBound,hFixed,hOuter⟩ := hRead J band hJ
  have hMoving := packet9MarkedCutoffFree_read_tendsto_of_ratioBall D g J j (Z i g) hJ hgσ
    (hPhysical i) hBall (fun k _ => hPeriod i g hgZ k) (fun k _ => hCut i g hgZ k)
  refine ⟨δ,B',hBall,bound,hBound,?_,hOuter⟩
  filter_upwards [hMoving,hFixed] with L hMoving hFixed hPos
  exact ⟨(hFixed hPos).1,(hFixed hPos).2.1,(hMoving hPos).2⟩

/-- The ShortLag chooser supplies all physical orders at each positive
source arity on one coupling disc, through both limits on the physical side. -/
theorem routeB_physicalLogOrdersWithPlaneVariation_on_shortLag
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
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧ RouteBPhysicalLogOrdersWithPlaneVariationOn sel.P d Z := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,hOrders⟩ :=
    routeB_physicalLogOrdersWithPlaneWordMass_on_shortLag hBulk hL hksw hPrinted F hF D₀
  refine ⟨d,hd,Z,hPeriod,?_⟩
  intro i g hg D j m hm
  obtain ⟨V,Y,hVariation,_,hRead⟩ := hOrders i g hg j m hm
  exact ⟨V,Y,hVariation,hRead⟩

/-- The ShortLag chooser supplies all physical orders at each positive
source arity on one coupling disc, through both limits on the physical side. -/
theorem routeB_physicalLogOrders_on_shortLag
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
    ∃ d > (0 : ℝ), ∃ Z, P267RatioPeriodPassage sel.P d Z ∧ RouteBPhysicalLogOrdersOn sel.P d Z := by
  intro ε hε hsmall hSelected F hF D₀ sel
  obtain ⟨d,hd,Z,hPeriod,hRead⟩ := routeB_physicalLogOrdersWithPlaneVariation_on_shortLag hBulk hL hksw hPrinted F hF D₀
  refine ⟨d,hd,Z,hPeriod,?_⟩
  intro i g hg D j m hm
  obtain ⟨V,Y,_,hOrders⟩ := hRead i g hg j m hm
  exact ⟨V,Y,hOrders⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

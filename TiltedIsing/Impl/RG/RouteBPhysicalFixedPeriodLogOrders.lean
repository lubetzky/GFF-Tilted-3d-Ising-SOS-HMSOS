-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalCutoffOrders
public import TiltedIsing.Impl.RG.RouteBPhysicalLogOrderFromSectors
public import TiltedIsing.Impl.RG.FiniteWindowMarkedReadFromRatioBall
public import TiltedIsing.Impl.RG.RouteBPhysicalTestedPeriodOrders
import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestBounds
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # The physical fixed-period logarithmic orders with moving ratios -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The prepared-word and vacuum conditions used by the marked fixed-window read. -/
@[expose] def RouteBMarkedLogWindowReady (w : Window) (g : ℝ) (j m : ℕ)
    (U : SelectedPlaneWords) : Prop :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X₀ := substitute (gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
  j < jointStop w ∧
  irModes c w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L ∧
  (∀ J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ), ScalarHistoryRegularity w g
    (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) ∧
  Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖) ∧
  (∀ f n legs col, Even f → 0 < f → n ≤ m → IsFiniteMeasure (U f n legs col).variation) ∧
  P267FlatPreparedJetsUpTo w g j m U
    (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0)

/-- The regular prepared physical window gives both the signed logarithmic
series and its tested occurrence read at every logarithmic order. -/
theorem routeB_windowLogOrders_of_pricedPreparedJets
    (w : Window) (g : ℝ) (j : ℕ) {m : ℕ} (hm : 0 < m) (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {band : ℝ}
    (hJ : Packet9FourierSupportedIn band J)
    (U : SelectedPlaneWords) (p : Packet9MarkedOccurrence m → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤)
    (hReady : RouteBMarkedLogWindowReady w g j m U) :
    let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
    let row (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence w.D anchor j (fun _ => zAt w g j) w.L U o
    (∀ o, (row o).variation univ ≤ p o) →
    HasSum (fun n => gmt20MixedDerivative (routeBWindowShellLogOrder w g F j n))
      (gmt20MixedDerivative (shell w g F j)) ∧
    ∀ n, gmt20MixedDerivative (routeBWindowShellLogOrder w g F j n) =
      ∑' o : {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = n},
        ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o.val x
          ∂[ContinuousLinearMap.mul ℝ ℂ; row o.val] := by
  intro F row hRows
  obtain ⟨hStop, hModes, hReg, hVac, hFin, hJets⟩ := hReady
  refine ⟨routeB_window_hasSum_logOrders_of_scalarRegularity w g j hStop hm J (hReg J) hVac, ?_⟩
  intro n
  cases n with
  | zero =>
    haveI : IsEmpty {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = 0} :=
      ⟨fun o => Nat.succ_ne_zero _ o.property⟩
    have hZero : routeBWindowShellLogOrder w g F j 0 = 0 := by
      funext t
      simp [routeBWindowShellLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
    simp [hZero, gmt20MixedDerivative]
  | succ r =>
    let read (o : Packet9MarkedOccurrence m) :=
      ∫ᵛ x, packet9MarkedOccurrenceTest w.D anchor J w.L o x
        ∂[ContinuousLinearMap.mul ℝ ℂ; row o]
    let Fiber := {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}
    let Shifted := {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = r + 1}
    let e : Fiber ≃ Shifted := Equiv.subtypeEquivRight (fun _ => Nat.succ_inj.symm)
    have h := routeB_windowLogOrder_hasSum_of_supportedPreparedJets w g J anchor j r hStop
      hJ (hReg J) hModes U p hp hReg hRows hFin hJets
    change _ = ∑' o : Shifted, read o.val
    calc
      _ = ∑' o : Fiber, read o.val := h.tsum_eq.symm
      _ = ∑' o : Shifted, read o.val := e.tsum_eq (fun o => read o.val)

/-- With the common occurrence price, the physical fixed-period order
reads are the tested fibres at the moving ratio of that period. -/
theorem routeB_fixedPeriodLogOrders_of_pricedWindows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {band : ℝ}
    (hJ : Packet9FourierSupportedIn band J) (anchor : Fin m)
    (Z : ℕ → ℝ → ℂ) (U : Window → SelectedPlaneWords) (V : ℝ → SelectedPlaneWords)
    (p : Packet9MarkedOccurrence m → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let row (L : ℝ) (hL : 0 < L) (N : ℕ) (o : Packet9MarkedOccurrence m) :=
      let w : Window := ⟨D,L,hL,N⟩
      packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt w g j) L (U w) o
    let period (L : ℝ) (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j (Z j) L (V L) o
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z j) V
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ o, (period L o).variation univ ≤ p o) ∧
      (∀ᶠ N in atTop, (∀ o, (row L hL N o).variation univ ≤ p o) ∧
        RouteBMarkedLogWindowReady ⟨D,L,hL,N⟩ g j m (U ⟨D,L,hL,N⟩)) ∧
      ∀ o, Tendsto (fun N => VectorMeasure.etvDist (row L hL N o) (period L o)) atTop (𝓝 0)) →
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        (∀ᶠ N in atTop,
          HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
          ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
        (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
        ∀ n, ‖periodOrder L n‖ ≤ bound n := by
  intro F row period logOrder periodOrder hRows
  obtain ⟨C, hC, hTest⟩ := packet9MarkedPeriodTest_eventually_bounded_measurable D anchor J hJ
  have hCut := routeB_logOrderCutoffLimits_of_occurrenceVariation D g j J
    (fun o : Packet9MarkedOccurrence m => o.2.2.1.r + 1) p hp C hC
    (packet9MarkedOccurrenceTest D anchor J) row period
  obtain ⟨bound, hBound, hFixed⟩ := hCut (by
    filter_upwards [hTest, hRows] with L hT hL hPos
    obtain ⟨hPeriod, hWindows, hVar⟩ := hL hPos
    refine ⟨packet9MarkedOccurrenceTest_bounded_measurable D anchor J L C hC hT, hPeriod, ?_, hVar⟩
    filter_upwards [hWindows] with N hN
    let w : Window := ⟨D,L,hPos,N⟩
    exact ⟨hN.1, (routeB_windowLogOrders_of_pricedPreparedJets
      w g j hm anchor J hJ (U w) p hp hN.2 hN.1).2⟩)
  refine ⟨bound, hBound, ?_⟩
  filter_upwards [hFixed, hRows] with L hFix hL hPos
  obtain ⟨hBudget, hOrder, hPeriod⟩ := hFix hPos
  refine ⟨?_, hOrder, hPeriod⟩
  filter_upwards [hBudget, (hL hPos).2.1] with N hB hN
  let w : Window := ⟨D,L,hPos,N⟩
  exact ⟨(routeB_windowLogOrders_of_pricedPreparedJets
    w g j hm anchor J hJ (U w) p hp hN.2 hN.1).1, hB⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

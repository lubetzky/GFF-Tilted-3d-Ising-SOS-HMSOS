-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedReference
public import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalPredecessorsOnShortLag
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAllocationExit
import all TiltedIsing.Impl.RG.RouteBSelectedUVFirstAllocationExit
public import TiltedIsing.Impl.RG.RouteBCalibrationOrderComparison
public import TiltedIsing.Impl.RG.RouteBHigherBandCancellation

/-! # Grouped UV-first read for the reference witness -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators Topology
open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Integrate the allocation comparison on physical words carrying their predecessors. -/
theorem routeB_groupedUVFirstOrders_of_certifiedAnnularAllocation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) {band : ℝ} :
    let D := packet7C3SelectedChart P i
    let Y j := (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    Packet9FourierSupportedIn band J →
    (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
    (hAllocation : ∀ j, RouteBScalarSignedProfileAllocation (m := m) D g j (Y j) T c) →
    ∀ j n : ℕ, 0 < n →
          ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
            (∑' o : {o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} //
              routeBMarkedScalarAllocation o.val.2.2.1 = key},
              routeBMarkedTestedPlaneHistory (packet7C3SelectedChart P i) g ⟨m, Nat.lt_succ_self m⟩
                (fun l ω => packet9TransportedSourceR
                  (packet9ChiralityTransport (packet7C3SelectedChart P i) c) (a l) k ω)
                j (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose o.val.val) =
            ∑' o : {o : {o : (Fin (m+1) → Fin 3) ×
                SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
                o.2.r + 1 = n} // routeBMarkedScalarAllocation o.val.2 = key},
              routeBTestedPlaneOccurrence (packet7C3SelectedChart P i) g j
                (routeBReceiverAlternated (prepared (packet7C3SelectedChart P i) g j (T j)))
                a k o.val.val := by
  intro D Y J hJ hz hAllocation j n _ key
  exact testedOrder_eq_of_signedProfileAllocation D g j n (hz j)
    ⟨m, Nat.lt_succ_self m⟩ (Y j) T c a k key
    (summable_testedPlaneHistory D g ⟨m, Nat.lt_succ_self m⟩ J hJ j (Y j)
      (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose_spec.1).of_norm
    (fun shape ω => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (Y j) shape (packet9MarkedChiralityColour ∘ ω))
    (fun shape col => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j (hz j)
      (routeBReceiverAlternated (prepared D g j (T j))) shape col)
    (hAllocation j)

/-- The physical period orders and the tested order totals on the same
prepared state yield the scaled reference read used in calibration. -/
theorem packet9RouteB_calibrationReferenceRead_of_orderComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPredecessorsOn P d Z)
    (hPeriod : P267RatioPeriodPassage P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ)
    (V : RouteBReferenceOrders) (hfin) {lam : ℝ} (hlam : 0 < lam) :
    let D := packet7C3SelectedChart P i
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let hOrders := hPhysical i g hg j (m+1) (Nat.succ_pos m)
    let Y := hOrders.choose_spec.choose
    let tested := routeBTestedPlaneOccurrence D g j U a k
    let X := packet9RouteBReferenceAllOrderRun (movingNativeChart (P.O i.1 i.2)) band g c V hfin
    let A := packet9LatticeProfiles a k
    (hJ : Packet9FourierSupportedIn band J) →
    (hTestedMass : Summable (fun o => ‖tested o‖)) →
    (hSigned : HasSum (fun e : Fin (m+1) → CoefficientRgEdge =>
      ((m+1).factorial : ℂ) * X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
        ∏ l, A l (e l)) (∑' o, tested o)) →
    (hOrderComparison : RouteBCalibrationOrderComparisonAt D g j Y T c a k band) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' o, tested o)) ∧
      HasSum (testedContribution X A lam j) (packet9PlaneShell D g J j) := by
  intro D J U hOrders Y tested X A hJ hTestedMass hSigned hOrderComparison
  let Vperiod := hOrders.choose
  let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
  have hChoice := hOrders.choose_spec.choose_spec
  obtain ⟨δ, B, hBall, bound, hBound, hFixed, hPeriodOrders⟩ := hChoice.2.2 J band hJ
  have hOrdersLimit (n : ℕ) :
      Tendsto (fun L : ℝ => routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) Vperiod L n)
        atTop (𝓝 (∑' o : {o // o.2.r + 1 = n}, tested o.val)) := by
    cases n with
    | zero =>
      let : IsEmpty {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = 0} :=
        ⟨fun o => Nat.succ_ne_zero _ o.property⟩
      let : IsEmpty {o : (Fin (m+1) → Fin 3) ×
          SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
          o.2.r + 1 = 0} :=
        ⟨fun o => Nat.succ_ne_zero _ o.property⟩
      have hPeriodZero (L : ℝ) :
          routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) Vperiod L 0 = 0 := by
        unfold routeBMarkedTestedPeriodOrder
        exact tsum_empty
      simpa only [hPeriodZero, tsum_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
    | succ n => exact (hOrderComparison hJ (n+1) (Nat.succ_pos n)) ▸ hPeriodOrders (n+1)
  obtain ⟨hLimit, _, hRead⟩ := packet9RouteB_calibrationReferenceRead_of_movingRatioLogOrders
    (movingNativeChart (P.O i.1 i.2)) band g c V hfin j U a k hlam (Z i g) _ bound hBound
    (fun l _ => hPeriod i g hg l) hBall hTestedMass hSigned hFixed hOrdersLimit
  exact ⟨hLimit, hRead⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

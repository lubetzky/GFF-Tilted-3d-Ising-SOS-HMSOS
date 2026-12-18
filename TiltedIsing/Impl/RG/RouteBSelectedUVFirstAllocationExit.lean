-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAllocationBridge
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedExit
import all TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders
import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders

/-! # UV-first orders and exit from the signed allocation comparison -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped BigOperators ENNReal FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- The signed matching sum over the complete allocation at neutral source momentum. -/
@[expose] def RouteBScalarSignedProfileAllocation
    {m : ℕ} (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (Y : SelectedPlaneWords) (T : State) (c : Fin 3 → Fin 2 → ℂ) : Prop :=
  let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
  ∀ (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)))
    (col : Fin (m+1) → Fin 3) (μ : Fin 0 ⊕ Fin (m+1) → ReferenceSamplingPlane),
    (∑ i, μ i = 0) → ∀ a : ℂ,
      let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
      let U := routeBReceiverAlternated (prepared D g j (T j))
      let A (B : SelectedPlaneWords) :=
        ∑' s : {s : Shape // routeBMarkedScalarAllocation s = key}, ∑ σ,
          routeBScalarProfileMatchingRow D g j s.val μ a
            (selectedPlaneVertexInput s.val B col) σ
      A X = (-1 : ℂ)^(m+1) * A U

private theorem testedOrder_eq_of_signedProfileAllocation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j n : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m : ℕ} (pin : Fin (m+1))
    (Y : SelectedPlaneWords) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+)
    (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1))) :
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    Summable (routeBMarkedTestedPlaneHistory D g pin J j Y) →
    (∀ (s : Shape) ω, routeBReceiverHistoryIntegrable D g j Y s
      (packet9MarkedChiralityColour ∘ ω)) →
    (∀ (s : Shape) col, routeBReceiverHistoryIntegrable D g j U s col) →
    RouteBScalarSignedProfileAllocation (m := m) D g j Y T c →
    (∑' o : {o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} //
      routeBMarkedScalarAllocation o.val.2.2.1 = key},
      routeBMarkedTestedPlaneHistory D g pin J j Y o.val.val) =
    ∑' o : {o : {o : (Fin (m+1) → Fin 3) × Shape // o.2.r + 1 = n} //
      routeBMarkedScalarAllocation o.val.2 = key},
      routeBTestedPlaneOccurrence D g j U a k o.val.val := by
  intro J U Shape hSum hPhysical hReceiver hAllocation
  refine routeB_testedScalarOrderAllocation_eq_of_signedProfileAllocation
    D g j n hz pin Y (prepared D g j (T j)) c a k key hSum
    (fun s => hPhysical s.val) (fun s => hReceiver s.val) ?_
  intro col p
  let μ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (Fin.cons (-∑ i, p i) p)
  have hμ : ∑ i, μ i = 0 := by
    simp [μ, Fintype.sum_sum_type, Fin.sum_univ_succ]
  exact hAllocation key col μ hμ _

/-- The grouped positive-order comparison in the annular calibration binder. -/
theorem routeB_groupedUVFirstOrders_of_annularSignedProfileAllocation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneVariationOn P d Z)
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

/-- Identify the UV-first exit on the physical word table chosen by the
plane-variation producer, using the signed allocation comparison on that table. -/
theorem routeB_selectedPlaneShell_eq_testedOccurrences_of_planeVariation_and_signedProfileAllocation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneVariationOn P d Z)
    (hPeriod : P267RatioPeriodPassage P d Z) :
    ∃ K cap : ℝ, 0 < K ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
      (j M m : ℕ) (κ A C : ℝ) (T Uord : State)
      (c : Fin 3 → Fin 2 → ℂ) (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ),
      let D := packet7C3SelectedChart P i
      let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
      let U := routeBReceiverAlternated (prepared D g j (T j))
      let hOrders := hPhysical i g hg j (m+1) (Nat.succ_pos m)
      let Y := hOrders.choose_spec.choose
      let tested := routeBTestedPlaneOccurrence D g j U a k
      0 < j → m + 1 ≤ M → 0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      0 ≤ C → K * (2 * (C * ‖g‖)) < 1 →
      RouteBReceiverLocalizedAt D g κ (2*A) C M T Uord j →
      Packet9FourierSupportedIn band J →
      (hAllocation : RouteBScalarSignedProfileAllocation (m := m) D g j Y T c) →
      Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' o, tested o)) ∧
        packet9PlaneShell D g J j = ∑' o, tested o := by
  obtain ⟨K, cap, hK, hCap, hExit⟩ :=
    routeB_selectedPlaneShell_eq_testedOccurrences_of_regroupedScalarAllocations P d Z hPhysical hPeriod
  refine ⟨K, cap, hK, hCap, ?_⟩
  intro i g hg j M m κ A C T Uord c a k band D J U hOrders Y tested
    _ hM hκ hκcap hA hWide hC hSmall hLocalized hJ hAllocation
  refine hExit i g hg j M m κ A C T Uord c a k band hM hκ hκcap hA hWide hC
    hSmall hLocalized hJ ?_
  intro n _ key
  exact testedOrder_eq_of_signedProfileAllocation D g j n hLocalized.1
    ⟨m, Nat.lt_succ_self m⟩ Y T c a k key
    (summable_testedPlaneHistory D g ⟨m, Nat.lt_succ_self m⟩ J hJ j Y
      hOrders.choose_spec.choose_spec.1).of_norm
    (fun shape ω => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j hLocalized.1
      Y shape (packet9MarkedChiralityColour ∘ ω))
    (fun shape col => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j hLocalized.1
      U shape col)
    hAllocation

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

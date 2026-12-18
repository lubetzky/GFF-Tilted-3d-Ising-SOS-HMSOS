-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAllocationBridge
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedMassExit
public import TiltedIsing.Impl.RG.RouteBSelectedScalarConservedAllocation
import all TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders
import TiltedIsing.Impl.RG.RouteBSelectedPhysicalOrderHistory

/-! # Grouped UV-first reads from the signed conserved comparison -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped BigOperators ENNReal FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- The signed scalar matching comparison on the representatives used by the
finite jet reindexing, at the neutral source momenta of the tested row. -/
@[expose] def RouteBScalarConservedPredecessorRows
    {m : ℕ} (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ) : Prop :=
  let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
  let U := routeBReceiverAlternated R
  ∀ (s : SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)),
    (∀ v l, (s.legs v l).2 = JetMultiIndex.zero) →
    ∀ (col : Fin (m+1) → Fin 3) (p : Fin m → ReferenceSamplingPlane)
      (profile : ℂ) (σ : Equiv.Perm (Fin s.q)),
      let μ := Sum.elim (Fin.elim0 : Fin 0 → ReferenceSamplingPlane) (Fin.cons (-∑ i, p i) p)
      routeBScalarProfileJetRow D g j s μ profile X col σ =
        (-1 : ℂ)^(m+1) * routeBScalarProfileJetRow D g j s μ profile U col σ

/-- Integrate the signed comparison against the profile and sum over each
allocation at the prescribed positive order. The two sums are the grouped
calibration inputs on the given physical words and prepared receiver. -/
theorem routeB_groupedUVFirstOrders_of_conservedPredecessors
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {m : ℕ} (anchor : Fin (m+1))
    (Y R : SelectedPlaneWords) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) {band : ℝ} :
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated R
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    Packet9FourierSupportedIn band J →
    (∑' o : Packet9MarkedOccurrence (m+1),
      (packet9MarkedPlaneOccurrence D g anchor j Y o).variation Set.univ) < ⊤ →
    (∀ (s : Shape) ω, routeBReceiverHistoryIntegrable D g j Y s
      (packet9MarkedChiralityColour ∘ ω)) →
    (∀ (s : Shape) col, routeBReceiverHistoryIntegrable D g j U s col) →
    (hConserved : RouteBScalarConservedPredecessorRows (m := m) D g j Y R c) →
    ∀ n : ℕ, 0 < n →
      ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
        (∑' o : {o : {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n} //
          routeBMarkedScalarAllocation o.val.2.2.1 = key},
          routeBMarkedTestedPlaneHistory D g anchor J j Y o.val.val) =
        ∑' o : {o : {o : (Fin (m+1) → Fin 3) × Shape // o.2.r + 1 = n} //
          routeBMarkedScalarAllocation o.val.2 = key},
          routeBTestedPlaneOccurrence D g j U a k o.val.val := by
  intro J U Shape hFourier hMass hPhysicalHist hReceiverHist hConserved n _ key
  have hSum := (summable_testedPlaneHistory D g anchor J hFourier j Y hMass).of_norm
  refine routeB_testedScalarOrderAllocation_eq_of_signedProfileAllocation D g j n hz anchor Y R
    c a k key hSum (fun s => hPhysicalHist s.val) (fun s => hReceiverHist s.val) ?_
  intro col p
  apply routeB_scalarProfileAllocation_eq_of_signedJetRows D g j key _ _ Y R c col
  intro z σ
  exact hConserved z.val.val z.property col p _ σ

/-- The conserved comparison on the selected predecessors supplies the UV-first
exit on the same chosen physical words and localized receiver. -/
theorem routeB_selectedPlaneShell_eq_testedOccurrences_of_conservedPredecessors
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneWordMassOn P d Z)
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
      let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
      let tested := routeBTestedPlaneOccurrence D g j U a k
      m + 1 ≤ M → 0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      0 ≤ C → K * (2 * (C * ‖g‖)) < 1 →
      RouteBReceiverLocalizedAt D g κ (2*A) C M T Uord j →
      Packet9FourierSupportedIn band J →
      (hConserved : RouteBScalarConservedPredecessorRows (m := m) D g j Y (prepared D g j (T j)) c) →
      Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' o, tested o)) ∧
        packet9PlaneShell D g J j = ∑' o, tested o := by
  obtain ⟨K, cap, hK, hCap, hExit⟩ :=
    routeB_selectedPlaneShell_eq_testedOccurrences_of_regroupedScalarAllocations_withPlaneWordMass
      P d Z hPhysical hPeriod
  refine ⟨K, cap, hK, hCap, ?_⟩
  intro i g hg j M m κ A C T Uord c a k band D J U hOrders Y anchor
    tested hM hκ hκcap hA hWide hC hSmall hLocalized hJ hConserved
  refine hExit i g hg j M m κ A C T Uord c a k band hM hκ hκcap hA hWide hC
    hSmall hLocalized hJ (fun n hn key _ => ?_)
  exact routeB_groupedUVFirstOrders_of_conservedPredecessors
    D g j hLocalized.1 anchor Y (prepared D g j (T j)) c a k hJ
    hOrders.choose_spec.choose_spec.1
    (fun shape ω =>
      routeB_physicalOrderHistory_integrable_of_planeWordMass
        P d Z hPhysical i g hg j m anchor shape hLocalized.1 ω)
    (fun shape col => hLocalized.2.2.2.1 Fin.elim0 col shape hM ⟨.inr anchor⟩)
    hConserved n hn key

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

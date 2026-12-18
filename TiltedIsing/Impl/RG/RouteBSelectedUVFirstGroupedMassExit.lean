-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstGroupedOrders
public import TiltedIsing.Impl.RG.RouteBRestoredBoundedSourceTestMass

/-! # The grouped UV-first exit on the priced physical words -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- The bounded receiver supplies tested summability. The signed allocation
comparison uses the physical words carrying per-word spatial mass, with
summability of their physical history read available on each allocation. -/
theorem routeB_selectedPlaneShell_eq_testedOccurrences_of_regroupedScalarAllocations_withPlaneWordMass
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
      let readPhysical := routeBMarkedTestedPlaneHistory D g anchor J j Y
      let tested := routeBTestedPlaneOccurrence D g j U a k
      let PhysicalOrder (n : ℕ) := {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}
      let TestedOrder (n : ℕ) := {o : (Fin (m+1) → Fin 3) ×
        SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // o.2.r + 1 = n}
      m + 1 ≤ M → 0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      0 ≤ C → K * (2 * (C * ‖g‖)) < 1 →
      RouteBReceiverLocalizedAt D g κ (2*A) C M T Uord j →
      Packet9FourierSupportedIn band J →
      (hRegroup : ∀ n, 0 < n →
        ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
          Summable (fun o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key} =>
            readPhysical o.val.val) →
          (∑' o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key},
            readPhysical o.val.val) =
          ∑' o : {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key},
            tested o.val.val) →
      Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' o, tested o)) ∧
        packet9PlaneShell D g J j = ∑' o, tested o := by
  obtain ⟨K, cap, hK, hCap, hMass⟩ := routeB_receiverTestedMass_of_boundedLocalized P
  refine ⟨K, cap, hK, hCap, ?_⟩
  intro i g hg j M m κ A C T Uord c a k band D J U hOrders Y anchor readPhysical
    tested PhysicalOrder TestedOrder hM hκ hκcap hA hWide hC hSmall hLocalized hJ hRegroup
  have hTestedMass : Summable (fun o => ‖tested o‖) :=
    hMass i g j M m κ A C T Uord hM hκ hκcap hA hWide hC hSmall hLocalized a k
  obtain ⟨⟨δ, B, hBall, bound, hBound, hFixed⟩, hUVFirstOrders⟩ :=
    routeB_selectedUVFirstOrders_of_regroupedScalarAllocations_withPlaneWordMass P d Z hPhysical
      i g hg j m T c a k band hJ hTestedMass hRegroup
  exact routeB_planeShell_eq_testedOccurrences_of_movingRatioLogOrders
    D g c j U a k (Z i g) _ bound hBound (fun l _ => hPeriod i g hg l)
      hBall hTestedMass hFixed hUVFirstOrders

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

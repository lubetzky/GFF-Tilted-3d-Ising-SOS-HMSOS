-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceIncomingClause
public import TiltedIsing.Impl.RG.RouteBReferenceTestedFibres
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral

/-! # Tested reference HasSum from the signed allocation comparison -/

public section

open MeasureTheory
open scoped BigOperators SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- With the prepared incoming Fourier identities and the absolute
plane and BBF sums at the observation shell, the signed reference
run sums to the tested plane occurrence series. -/
theorem packet9RouteBReference_hasSum_of_signedAllocation
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hPinned : V.PinnedViaUV (physicalNativeShellChart A))
    (hz : ∀ j, ‖nativeStepRatio (physicalNativeShellChart A) g j‖ ≤ 1/2)
    (j m : ℕ) {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (m+1) → EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    (hBand : R / ((k : ℕ) : ℝ) ≤ b)
    (hSmall : ((m+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
    (U : SelectedPlaneWords) :
    let D := physicalNativeShellChart A
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let Z := packet9RouteBReferenceAllOrderTaylorRun A b g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let P := packet9RouteBReferenceAllOrderRun A b g c V hfin
    let I := Σ e : Fin (m+1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let L := packet9LatticeProfiles a k
    let tested (u : I) := (((m+1).factorial : ℂ) * 1 * (-1 : ℂ)^(m+1) * ∏ i, L i (u.1 i)) *
      bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn u.1) u.2
    let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let J (col : Fin (m+1) → Fin 3) (l : Fin (m+1)) :=
      packet9TransportedSourceR (fun r _ => if r = col l then 1 else 0) (a l) k true
    let ν (s : (Fin (m+1) → Fin 3) × Shape) := selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
    let F (s : (Fin (m+1) → Fin 3) × Shape) :=
      (-1 : ℂ)^(m+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, (∫ z, ∏ l, J s.1 l (z + physical D (x (.inr l))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν s]
    (∀ x y : JetLeg, Summable (fun t : Pt => ‖G.value (x,t) (y,0)‖)) →
    (∀ f n, 2 ≤ f → Even f → n ≤ m+1 → ∀ β col, IsFiniteMeasure (U f n β col).variation) →
    (∀ f n, 2 ≤ f → Even f → n ≤ m+1 → ∀ β col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → U f n β col = 0) →
    (∀ s, IsFiniteMeasure (ν s).variation ∧ ∀ H : histories s.2,
      Integrable (fun y : PlacedBlocks s.2.fields s.2.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        selectedPlaneOccurrenceFactor s.2 * planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily s.2)
          s.2.pick (selectedPlaneBlackColour s.2) (selectedPlaneWhiteColour s.2)
          (fun i l => selectedPlaneDirections (s.2.legs i l)) H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily s.2) s.2.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput s.2 U s.1)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    Summable (fun s => ‖F s‖) →
    (∀ e : Fin (m+1) → CoefficientRgEdge,
      Summable (fun u => ‖bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) (List.ofFn e) u‖)) →
    Summable (fun u => ‖tested u‖) →
    Packet9RouteBPreparedIncomingOnBand D j b (m+1) (Q.sourcePrepared j) U →
    HasSum (fun e : Fin (m+1) → CoefficientRgEdge =>
      ((m+1).factorial : ℂ) * 1 * P.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, L i (e i))
      (∑' s, F s) := by
  intro D G Z Q P I L tested Shape J ν F hLine hFin hNeutral hRows hF hWord hTest hIncoming
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k =>
      intro h
      have he : nativeStepRatio D g (k+1) = -1 := by
        simp only [routeBReferenceIncoming] at h
        linear_combination h
      have hb := hz (k+1)
      change ‖nativeStepRatio D g (k+1)‖ ≤ 1/2 at hb
      rw [he] at hb
      norm_num at hb
  have hV := RouteBReferenceOrders.neutral_of_pinnedViaUV hPinned
  refine packet9RouteBReference_hasSum_of_testedFibres A b g c V hfin j m L 1 F hF hWord hTest ?_
  rintro ⟨r,d,owner⟩
  exact packet9RouteB_signedAllocation_eq_of_incoming A b g c V hfin hV hRatio
    j (hz j) d owner ha k hBand hSmall U hLine hNeutral hFin
    ⟨fun s col => (hRows (col,s)).1, fun s col => (hRows (col,s)).2⟩ hWord hTest hIncoming

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

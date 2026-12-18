-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarDegreeCut
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarTransportAssembly
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum

/-! # The selected scalar Fourier read from the incoming identity and regrouping -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- Assemble the scalar Fourier read on one state, using the prepared incoming
identity for each allocation and the signed regrouping at fixed degrees and owners. -/
theorem routeB_selectedScalarOccurrenceFourier_of_incoming_and_exchangedRegroup
    (D₀ : AdaptedInfraredCutoffData) (band g κ r : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (cReceiver : Fin 3 → Bool → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f n hf χ α, (∑' a, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart D₀)).discriminant)^a •
      V f n hf χ α a).variation Set.univ) ≠ ⊤)
    (hPin : V.PinnedViaUV (physicalNativeShellChart D₀)) (hr : r ≤ band)
    (U : State) (hκ : 0 ≤ κ) :
    let D := physicalNativeShellChart D₀
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic D₀ g {Z with source := -Z.source}
    let R j := receiverWords D g cReceiver j (U j)
    let B j := routeBReceiverAlternated (prepared D g j (U j))
    (hRatio : ∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j col E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory =>
      selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E) (U j 0 2 Fin.elim0 col E)) →
    (∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖)) →
    (∀ (j : ℕ) (x y : JetLeg), Summable (fun z : Pt =>
      ‖(sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)).value
        (x,z) (y,0)‖)) →
    (∀ j f m, 2 ≤ f → Even f → m ≤ 2 → ∀ (β : ReceiverLegs f) col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B j f m β col = 0) →
    (∀ j W, W ∈ ({R j, B j} : Set SelectedPlaneWords) → ∀ s : SelectedP180ScalarShape, ∀ col,
      routeBReceiverHistoryIntegrable D g j W s col) →
    (hIncoming : ∀ j, Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.toPrimitive.sourcePrepared j) (B j)) →
    (hRegroup : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        routeB_scalarDegreeOwnerExchangedSum D g j (R j) ![i,t] q d owner =
          routeB_scalarDegreeOwnerExchangedSum D g j (B j) ![i,t] q d owner) →
    RouteBSelectedScalarOccurrenceFourier D g r cReceiver U Q := by
  intro D Z Q R B hRatio hRows hScalar hMass hLine hNeutral hHistory hIncoming hRegroup
  have hPrepared (j : ℕ) (i t : Fin 3) (p : ReferenceSamplingPlane) (hp : p ∈ Metric.ball 0 r)
      (n : ℕ) (a : SourceRGVacuumColorDatum (n+1)) (owner : Fin 2 → Fin (n+1)) :=
    routeB_occurrenceFourier_allocation_eq_of_preparedIncoming D₀ band g c V hfin hPin hRatio
      j p ![i,t] (B j) hp hr a owner (hLine j) (hNeutral j)
      (fun s => hHistory j (B j) (by simp) s ![i,t]) (hIncoming j)
  refine routeB_selectedScalarOccurrenceFourier_of_preparedAllocations_and_orderTransport
    D g κ r cReceiver U Q hκ B hRows hScalar hMass ?_ ?_
  · intro j i t p hp k q e n a owner
    exact hPrepared j i t p hp n a owner
  · intro j i t p hp k q n
    refine routeB_scalarOrderTransport_of_exchangedRegroup D g j n (R j) (B j) ![i,t] q (hRatio j)
      (fun W _ s v => complexMeasure_isFiniteMeasure_variation (selectedPlaneVertexInput s W ![i,t] v))
      (fun W hW s => hHistory j W hW s ![i,t]) ?_ ?_ (hRegroup j i t p hp n)
    · let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
      let F (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
      have hF : Measurable F :=
        (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
      have hs := receivingWord_hasSum_integral_of_setwise
        (fun o => selectedP180PlaneOccurrenceTerm D g j (R j) ![i,t] (.inr 1) o)
        (U j 0 2 Fin.elim0 ![i,t])
        (routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j ![i,t])
        (hScalar j ![i,t]) F hF (fun x => (norm_forwardPhase q (displacement D x)).le)
      exact (hs.mul_left _).summable.comp_injective Subtype.val_injective
    · exact (routeB_item5OrderFourier_hasSum_allocations_of_summable Q j i t k n
        (hMass j i t)).summable.congr fun a => (hPrepared j i t p hp n a.1 a.2).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

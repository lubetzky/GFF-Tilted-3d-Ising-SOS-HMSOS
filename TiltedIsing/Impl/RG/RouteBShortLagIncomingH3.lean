-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedH3
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarIncomingAssembly
import TiltedIsing.Impl.RG.RouteBReferenceScalarState
import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverTransport
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPairingReadout
import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport

/-! # The selected H₃ probe using the incoming Fourier identity and the physical exit -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Height
open scoped ENNReal Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

namespace PlaneContract

/-- The selected physical exit retains the finite variation of its actual plane words. -/
@[expose] noncomputable def RouteBSelectedPhysicalScalarExitWithVariation (D : AdaptedInfraredCutoffData)
    (g ρ : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ Y : ℕ → SelectedPlaneWords,
      (∀ j col, (∑' o : SelectedP180ShapeHistory,
        (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤) ∧
      ∀ (V : State) (κV : ℝ), 0 ≤ κV →
        let R j := receiverWords D g c j (V j)
        let row (W : SelectedPlaneWords) j col o :=
          selectedP180PlaneOccurrenceTerm D g j W col (.inr 1) o
        absoluteRowsTaylorLocalized D g κV R →
        (∀ j col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation ∧
          ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory => row (R j) j col o E)
            (V j 0 2 Fin.elim0 col E)) →
        RouteBColourOrderAgreement D g ρ Y R →
        ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
          let J := coupled c a
          Packet9PlaneShellLimits D g J ∧
          ∀ j, let μ := V j 0 2 Fin.elim0
            (∀ col, IsFiniteMeasure (μ col).variation) ∧
            packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
              ∑ col : Colour, ∫ᵛ x,
                (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col]

end PlaneContract

private theorem scalarDegreeOwnerExchangedSum_congr_positiveFields
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {A B : SelectedPlaneWords} (h : ∀ f, 0 < f → A f = B f)
    (col : Colour) (q : Pl) {n : ℕ} (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)) :
    routeB_scalarDegreeOwnerExchangedSum D g j A col q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j B col q d owner := by
  unfold routeB_scalarDegreeOwnerExchangedSum
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  let s := (packet9RouteBVacuumShapeFibreEquiv a.val owner l).val
  have hVertex : selectedPlaneVertexInput s A col = selectedPlaneVertexInput s B col := by
    funext v
    simp only [selectedPlaneVertexInput, h _ (s.fields_positive v)]
  dsimp only
  rw [hVertex]

/-- Realize H₃ on one scalar extension of the selected localized state.
The Fourier regrouping and physical colour-order agreement use the same
predecessor. -/
theorem routeB_shortLagH3_of_incoming_and_regrouping
    (A : AdaptedInfraredCutoffData) (band ρ g κ r : ℝ)
    (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (T Uord : State) (k w C : ℝ) (hκ : 0 ≤ κ) (hrρ : r ≤ ρ) (hrBand : r ≤ band) :
    let D := physicalNativeShellChart A
    let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    V.PinnedViaUV D →
    absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (T j)) →
    (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
    RouteBSelectedPhysicalScalarExitWithVariation D g ρ c →
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}
    let R j := receiverWords D g c j (T j)
    let B j := routeBReceiverAlternated (prepared D g j (T j))
    (hMass : ∀ j (i t : Fin 3), Summable (fun y : Pt × BulkVacuumRowIndex 2 =>
      ‖bulkVacuumBBFRow (Q.toPrimitive.paired j) (Q.toPrimitive.sourcePrepared j)
        [(0,i),(-y.1,t)] y.2‖)) →
    (hLine : ∀ (j : ℕ) (x y : JetLeg), Summable (fun z : Pt =>
      ‖(sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)).value
        (x,z) (y,0)‖)) →
    (hHistory : ∀ j (s : SelectedP180ScalarShape) col,
      routeBReceiverHistoryIntegrable D g j (R j) s col) →
    (hIncoming : ∀ j, Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.toPrimitive.sourcePrepared j) (B j)) →
    (hRegroup : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        routeB_scalarDegreeOwnerExchangedSum D g j (R j) ![i,t] q d owner =
          routeB_scalarDegreeOwnerExchangedSum D g j (B j) ![i,t] q d owner) →
    ∃ Y : ℕ → SelectedPlaneWords,
      (hOrders : RouteBColourOrderAgreement D g ρ Y R) →
      ∀ ℓ : ℝ, 0 < ℓ →
        let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g cL V hfin)
        Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
          (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ) := by
  intro D c hPin hRows hLocalized hExit Z Q R B hMass hLine hHistory hIncoming hRegroup
  obtain ⟨Y, hPhysical, hExit⟩ := hExit
  obtain ⟨U, hPos, hWords, hScalar⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c T hκ hRows
  let R' j := receiverWords D g c j (U j)
  let B' j := routeBReceiverAlternated (prepared D g j (U j))
  have hWords' : R' = R := funext hWords
  have hRows' : absoluteRowsTaylorLocalized D g κ R' := hWords'.symm ▸ hRows
  have hLocalized' j := routeBReceiverLocalizedAt_of_positiveFields hPos (hLocalized j)
  have hB' (j f : ℕ) (hf : 0 < f) : B' j f = B j f := by
    funext n β col
    simp only [B', B, routeBReceiverAlternated, prepared, hPos j f hf]
  have hIncoming' j := (hIncoming j).congr_positiveFields (hB' j)
  have hInt j W (hW : W ∈ ({R' j, B' j} : Set SelectedPlaneWords)) (s : SelectedP180ScalarShape) col :
      routeBReceiverHistoryIntegrable D g j W s col := by
    rcases (mem_insert_iff.mp hW) with h | h
    · rw [h, hWords']
      exact hHistory j s col
    · rw [mem_singleton_iff.mp h]
      exact (hLocalized' j).2.2.2.1 Fin.elim0 col s (by omega)
        ⟨.inr 1⟩
  have hNeutral (j f m : ℕ) (hf : 2 ≤ f) (he : Even f) (hm : m ≤ 2)
      (β : ReceiverLegs f) col (hn : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) : B' j f m β col = 0 := by
    obtain ⟨_, hSuccessor, _⟩ := (hLocalized' j).2.2.2.2.2.2
    exact (hSuccessor f m hf he hm β col).2.2.2.2.2.2.2 hn
  have hFourier := routeB_selectedScalarOccurrenceFourier_of_incoming_and_exchangedRegroup
    A band g κ r cL c V hfin hPin hrBand U hκ (fun j => (hLocalized' j).1)
    hRows' (fun j col => (hScalar j col).2) hMass hLine hNeutral hInt hIncoming' ?_
  · have hTested := routeB_selectedTestedPairing_of_occurrenceFourier D g κ r c U 1 Q hκ
      hRows' hScalar hFourier
    refine ⟨Y, fun hOrders ℓ hℓ => ?_⟩
    have hOrders' : RouteBColourOrderAgreement D g ρ Y R' := hWords'.symm ▸ hOrders
    have hPlane := packet9RouteB_restoredWardReceiver_of_scalarExit_and_testedPairing
      A band g ρ r cL V hfin 1 U hrρ (hExit U κ hκ hRows' hScalar hOrders') hTested
    have hColour : packet9ChiralityTransport D cL = c := by
      funext a χ
      rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
    rw [hColour]
    exact packet8F54PlaneIdentity_routeBScale_of_planeIdentity hℓ hPlane
  · intro j i t p hp k q n d owner
    change routeB_scalarDegreeOwnerExchangedSum D g j (R' j) ![i,t] q d owner =
      routeB_scalarDegreeOwnerExchangedSum D g j (B' j) ![i,t] q d owner
    rw [hWords', scalarDegreeOwnerExchangedSum_congr_positiveFields D g j (hB' j)]
    exact hRegroup j i t p hp n d owner

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

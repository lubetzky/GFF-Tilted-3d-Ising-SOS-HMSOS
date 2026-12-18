-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagRetainedLeafH3ForWordsCert
import TiltedIsing.Impl.RG.RouteBShortLagExchangedRegrouping
import TiltedIsing.Impl.RG.RouteBSelectedUVFirstAnnularOrders
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedReadout
import all TiltedIsing.Impl.RG.RouteBShortLagIncomingH3
import TiltedIsing.Impl.RG.RouteBReferenceScalarState
import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverTransport
import TiltedIsing.Impl.RG.RouteBReferenceSelectedPairingReadout
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFourier
import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport
public import TiltedIsing.Impl.RG.RouteBReferenceIncomingH3ScaleCap
import TiltedIsing.Impl.RG.RouteBShortLagRetainedReceiverWords
import TiltedIsing.Impl.RG.StoppedRemergeShortLagInnerR0Cap
import TiltedIsing.Impl.RG.RouteBReferenceSelectedShellLineMass
import TiltedIsing.Impl.RG.RouteBReferenceSelectedTrimHistory

/-! # H₃ on the canonical selection with the certified physical scalar exit -/

public section

open MeasureTheory Set TiltedIsing.Impl.Height
open scoped ENNReal
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem shortLagH3_of_incoming_and_regroupedWordsCert
    (A : AdaptedInfraredCutoffData) (band g κ r : ℝ)
    (cL : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^n •
      V f m hf χ α n).variation univ) ≠ ⊤)
    (T Uord : State) (k w C : ℝ) (hκ : 0 ≤ κ) (hrBand : r ≤ band)
    (Y : ℕ → SelectedPlaneWords) :
    let D := physicalNativeShellChart A
    let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}
    let R j := receiverWords D g c j (T j)
    let B j := routeBReceiverAlternated (prepared D g j (T j))
    V.PinnedViaUV D →
    T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin →
    absoluteRowsTaylorLocalized D g κ R →
    (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
    RouteBSelectedPhysicalScalarExitAtWordsCert D g r cL Y →
    RouteBColourOrderAgreement D g r Y R →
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
    ∀ ℓ : ℝ, 0 < ℓ →
      let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g cL V hfin)
      Packet8F54PlaneIdentity D g r (packet9ChiralityTransport D cL)
        (((ℓ : ℂ)^2)⁻¹) (X.routeBScale ℓ) := by
  intro D c Z Q R B hPin hSeed hRows hLocalized hExitAt hOrders hMass hLine hHistory hIncoming hRegroup
  obtain ⟨U, hPos, hWords, hScalar⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c T hκ hRows
  let R' j := receiverWords D g c j (U j)
  let B' j := routeBReceiverAlternated (prepared D g j (U j))
  have hWords' : R' = R := funext hWords
  have hRows' : absoluteRowsTaylorLocalized D g κ R' := by
    rw [hWords']
    exact hRows
  have hLocalized' (j : ℕ) : RouteBReceiverLocalizedAt D g k w C 2 U Uord j :=
    routeBReceiverLocalizedAt_of_positiveFields hPos (hLocalized j)
  have hB' (j f : ℕ) (hf : 0 < f) : B' j f = B j f := by
    funext n β col
    simp only [B', B, routeBReceiverAlternated, prepared, hPos j f hf]
  have hIncoming' (j : ℕ) :
      Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.toPrimitive.sourcePrepared j) (B' j) :=
    (hIncoming j).congr_positiveFields (hB' j)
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
  have hRegroup' : ∀ j i t (p : ReferenceSamplingPlane), p ∈ Metric.ball 0 r →
      let k := packet8Refl p
      let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
      ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
        routeB_scalarDegreeOwnerExchangedSum D g j (R' j) ![i,t] q d owner =
          routeB_scalarDegreeOwnerExchangedSum D g j (B' j) ![i,t] q d owner := by
    intro j i t p hp k q n d owner
    rw [hWords', scalarDegreeOwnerExchangedSum_congr_positiveFields D g j (hB' j)]
    exact hRegroup j i t p hp n d owner
  have hFourier : RouteBSelectedScalarOccurrenceFourier D g r c U Q :=
    routeB_selectedScalarOccurrenceFourier_of_incoming_and_exchangedRegroup
      A band g κ r cL c V hfin hPin hrBand U hκ (fun j => (hLocalized' j).1)
      hRows' (fun j col => (hScalar j col).2) hMass hLine hNeutral hInt hIncoming' hRegroup'
  have hTested : RouteBSelectedTestedPairing D r 1 Q U :=
    routeB_selectedTestedPairing_of_occurrenceFourier D g κ r c U 1 Q hκ hRows' hScalar hFourier
  have hOrders' : RouteBColourOrderAgreement D g r Y R' := by
    rw [hWords']
    exact hOrders
  let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A band g cL V hfin)
  have hColour : packet9ChiralityTransport D cL = c := by
    funext a χ
    rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
  have hSeedU (f : ℕ) (hf : 0 < f) :
      U 0 f = packet9RouteBReferencePlaneSeed D g cL V hfin f := by
    rw [hPos 0 f hf, hSeed]
  have hExit := hExitAt.2 V hfin hPin U Uord k w C hSeedU hLocalized' κ hκ
  rw [hColour] at hExit
  have hPlane : Packet8F54PlaneIdentity D g r c 1 X :=
    packet9RouteB_restoredWardReceiver_of_scalarExit_and_testedPairing
      A band g r r cL V hfin 1 U le_rfl (hExit hRows' hScalar hOrders') hTested
  intro ℓ hℓ
  rw [hColour]
  exact packet8F54PlaneIdentity_routeBScale_of_planeIdentity hℓ hPlane

/-- The retained member caps produce the seeded receiver before the
physical words and their exchanged-sum proof are supplied. -/
theorem routeB_transportedLeafH3ForWordsCert_on_member_of_retainedCaps
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support.val s b)
    (hIncoming : Packet9RouteBSelectedLocalizedIncoming support.val)
    (hReceiverCap : s.val ≤ (routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
      support.val support.property hPrinted hIncoming).choose)
    (hMassCap : s.val ≤ (routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
      support.val support.property hPrinted).choose)
    (hCompactCap : s.val ≤ (packet8RouteBReferenceCompactScaleCap support hPrinted).val)
    (band ρ : ℝ) (hb : 0 < band) (hbπ : 2 * band < Real.pi) :
    RouteBTransportedLeafH3AtForWordsCert P band ρ := by
  let HReceiver := routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
    support.val support.property hPrinted hIncoming
  let HMass := routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
    support.val support.property hPrinted
  obtain ⟨κ, hκ, dR, hdR, hReceiver⟩ :=
    HReceiver.choose_spec.2 P (hReceiverCap) band hb hbπ
  obtain ⟨dC, hdC, hLine⟩ := routeB_referenceShellLine_summable_on_selectedCompact
    support hPrinted P hCompactCap band hb hbπ
  obtain ⟨dM, hdM, hMass⟩ :=
    HMass.choose_spec.2 P (hMassCap) band hb hbπ
  obtain ⟨dT, hdT, hTransport⟩ :=
    routeB_shortLagReceiverWordsTransport_on_retainedCompactCap support hPrinted P
      hCompactCap band hb hbπ
  unfold RouteBTransportedLeafH3AtForWordsCert
  refine ⟨min (min dR (min dC dM)) dT,
    lt_min (lt_min hdR (lt_min hdC hdM)) hdT, ?_⟩
  as_aux_lemma =>
    intro i A D g hg cL V hfin hPin
    let c (a : Fin 3) (χ : Bool) := cL a (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    obtain ⟨hg, hgT⟩ := lt_min_iff.mp hg
    have hgR := hg.trans_le (min_le_left ..)
    have hgC := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
    have hgM := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
    obtain ⟨T, Uord, k, w, C, hk, hw, _, _, hSeed, hRows, hLocalized, hIncomingAt⟩ :=
      hReceiver i g hgR V hfin cL hPin
    have hTransportAt := hTransport i g hgT V hfin cL hPin T Uord k w C hk
      (zero_lt_one.trans_le hw) hSeed hLocalized hIncomingAt
    have hC : packet9ChiralityTransport D cL = c := by
      funext a χ
      rw [packet9ChiralityTransport, packet9FlavorChiralityEquiv_symm]
    have hRegroup (r : ℝ) (j a t) (p : ReferenceSamplingPlane) (_ : p ∈ Metric.ball 0 r) :
        let z := packet8Refl p
        let q : ReferenceSamplingPlane := WithLp.toLp 2 ![z.1,z.2]
        ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
          routeB_scalarDegreeOwnerExchangedSum D g j (receiverWords D g c j (T j)) ![a,t] q d owner =
            routeB_scalarDegreeOwnerExchangedSum D g j
              (routeBReceiverAlternated (prepared D g j (T j))) ![a,t] q d owner := by
      intro z q n d owner
      rw [← hC]
      exact hTransportAt j ![a,t] q d owner
    have hHistory := routeB_selectedTrimHistory_integrable_of_localized P i g k w C c T Uord
      hk (zero_lt_one.trans_le hw) hLocalized
    refine ⟨T, Uord, k, w, C, hSeed, hLocalized, ?_⟩
    intro r _ hrBand Y hExitAt B hRegroupY
    let R j := receiverWords D g c j (T j)
    have hYR (j : ℕ) (col : Colour) (p : ReferenceSamplingPlane) (hp : p ∈ Metric.ball 0 r) :
        let z := packet8Refl p
        let q : ReferenceSamplingPlane := WithLp.toLp 2 ![z.1,z.2]
        ∀ n (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
          routeB_scalarDegreeOwnerExchangedSum D g j (Y j) col q d owner =
            routeB_scalarDegreeOwnerExchangedSum D g j (R j) col q d owner := by
      intro z q n d owner
      have hcol : (![col 0,col 1] : Colour) = col := by
        funext l
        fin_cases l <;> rfl
      have he := hRegroupY j (col 0) (col 1) p hp n d owner
      rw [hcol] at he
      rw [show R j = receiverWords D g (packet9ChiralityTransport D cL) j (T j) by
        rw [hC]]
      exact he.trans (hTransportAt j col q d owner).symm
    have hR := routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ.le hRows
    have hRatio (j : ℕ) := (hLocalized j).1
    have hGroup := routeB_colourOrderRegrouping_of_exchangedSums D g r Y R hRatio
      (fun j col sh => routeB_scalarHistoryIntegrable_of_finiteVariation P i g j
        (hRatio j) (Y j) sh col) (fun j col sh => hHistory j sh col) hExitAt.1 hR hYR
    have hOrders := routeB_colourOrderAgreement_of_regroup D g r Y R hExitAt.1 hR hGroup
    exact shortLagH3_of_incoming_and_regroupedWordsCert A band g κ r cL V hfin T Uord k w C hκ.le hrBand Y
      hPin hSeed hRows hLocalized hExitAt hOrders
      (fun j a t => (hMass i g hgM V hfin cL hPin j a t 0).1) (hLine i g hgC)
      hHistory hIncomingAt (hRegroup r)

/-- The retained scale caps supply the receiver transport. The supplied
physical exit and exchanged sums give the identity on that receiver. -/
theorem routeB_shortLagLeafH3_of_incoming_and_physicalExitForWordsCert_at_retainedCap
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let I := (packet8_shortLagSelected_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted
      ε hε hsmall).choose
    let sel := I.hRun.selection
    ∀ hIncoming : Packet9RouteBSelectedLocalizedIncoming I.hRun.support.val,
    sel.s.val ≤ (packet8RouteBReferenceIncomingH3ScaleCap
      I.hRun.support hPrinted hIncoming).val →
    ∀ (band ρ : ℝ), 0 < band → 2 * band < Real.pi →
    RouteBTransportedLeafH3AtForWordsCert sel.P band ρ := by
  intro ε hε hsmall I sel hIncoming hScale band ρ hb hbπ
  have hCompactCap := packet10_selectedShortLagFamily_scale_le_routeBCompactCap
    hBulk hL hksw hPrinted F hF
  have hCaps : sel.s.val ≤ min
      (routeB_selectedReceiverAbsoluteRows_of_localizedIncoming
        I.hRun.support.val I.hRun.support.property hPrinted hIncoming).choose
      (routeB_selectedItem5Plane_hasSum_BBFRows_of_proposition10
        I.hRun.support.val I.hRun.support.property hPrinted).choose := hScale
  exact routeB_transportedLeafH3ForWordsCert_on_member_of_retainedCaps I.hRun.support hPrinted sel.P hIncoming
    (le_min_iff.mp hCaps).1 (le_min_iff.mp hCaps).2 hCompactCap band ρ hb hbπ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

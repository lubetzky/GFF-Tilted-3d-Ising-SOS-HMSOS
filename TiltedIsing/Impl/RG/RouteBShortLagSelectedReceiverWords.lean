-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagIncomingH3
public import TiltedIsing.Impl.RG.RouteBShortLagSingletonSeedContact
import TiltedIsing.Impl.RG.RouteBShortLagQuadraticContactRead
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
import TiltedIsing.Impl.RG.SelectedReceiverMoments
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.RG.RouteBShortLagOrdinaryQuarticRead
import TiltedIsing.Impl.RG.RouteBShortLagReceiverWordsTransport
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarSingletonContact

/-! # Two-source receiving-word transport on the selected L4 state -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The L4 incoming identity and the calibrated seed carry supply the
two-source exchanged allocation equality on the same selected receiver. -/
theorem routeB_shortLagReceiverWordsTransport_of_pinnedCarry_and_bulkFinite
    (A : AdaptedInfraredCutoffData) (band g k w C : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (T Uord : State) (hb : 0 < band)
    (hbπ : 2 * band < Real.pi) (hk : 0 < k) (hw : 0 < w) :
    let D := physicalNativeShellChart A
    let c := packet9ChiralityTransport D cL
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}
    let ν : OrdinaryEndpoint := fun f a =>
      if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
        routeBReferenceUVMeasure D g V f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
      else 0
    let B j := prepared D g j (T j)
    V.PinnedViaUV D →
    (∀ ω, packet9InitialDensity D g ω ≠ 0) →
    T 0 = packet9RouteBReferencePlaneSeed D g cL V hfin →
    (∀ e i, (routeBOrientedTaylorRun A band g cL V hfin).toPrimitive.sourceCarry 0 e i i = cL e.2 i) →
    (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
    (∀ j, Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.toPrimitive.sourcePrepared j)
      (routeBReceiverAlternated (B j))) →
    (∀ j, ∃ κ > 0, ∃ ρ > 0, (bulk D (fun _ => ν) g j).FiniteAt κ ρ (infraredScale D.shell j)) →
    ∀ j (col : Colour) (q : Plane) {n : ℕ} (d : Fin (n+1) → ℕ) (owner : Fin 2 → Fin (n+1)),
      routeB_scalarDegreeOwnerExchangedSum D g j (receiverWords D g c j (T j)) col q d owner =
        routeB_scalarDegreeOwnerExchangedSum D g j (routeBReceiverAlternated (B j)) col q d owner := by
  classical
  intro D c Z Q ν B hPin hDen hSeed hCarry hLocal hIn hFin
  have hDiv j := nativeDivisor_ne_zero_of_stepRatio_le D g j (hLocal j).1
  have hRatio (j : ℕ) : 1 + routeBReferenceIncoming D g j ≠ 0 := by
    cases j with
    | zero => simp [routeBReferenceIncoming]
    | succ l => exact hDiv (l+1)
  have hBulk j : Q.toPrimitive.sourcePrepared j [] = (bulk D (fun _ => ν) g j).value :=
    (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g cL V hfin hRatio j).1
  have hNeutral (j n : ℕ) (hn : n ≤ 2) (col : Fin n → Fin 3) (β : ReceiverLegs 2)
      (hβ : ¬ PlaneFlavourNeutral D (Prod.fst ∘ β)) :
      routeBReceiverAlternated (B j) 2 n β col = 0 := by
    obtain ⟨_, hSuccessor, _⟩ := (hLocal j).2.2.2.2.2.2
    exact (hSuccessor 2 n (by decide) (by decide) hn β col).2.2.2.2.2.2.2 hβ
  have hMass := routeB_incomingMass_of_preparedDegreeSums D g k w T hk.le hw
    (fun j m hm => (hLocal j).2.2.1 m hm)
  have hMom j (β : ReceiverLegs 2) :=
    ((receiverActionMassInputs_of_incomingMass D g k T hk hMass).1 j 2 0
      (by decide) (by decide) (by decide) Fin.elim0 β).2
  have hQuad j (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) (hp : ∑ i, p i = 0) :
      receiverLocalAction D (B j) Fin.elim0 α p = 0 := by
    by_cases hα : PlaneFlavourNeutral D α
    · obtain ⟨κ, hκ, ρ, hρ, hK⟩ := hFin j
      let a := labelOfColour D ∘ α
      have hColour : planeColourOfLabel D ∘ a = α := by
        funext i
        exact planeColourOfLabel_labelOfColour D _
      rw [← hColour]
      exact routeB_preparedQuadraticLocal_zero_of_incoming D g j 2 band (fun _ => ν)
        (Q.toPrimitive.sourcePrepared j) (B j) (hBulk j) (hIn j) hκ hρ hK a hα p hp (hMom j)
    · exact routeB_preparedQuadraticLocal_zero_of_alternated_neutral D (B j) α hα p hp (hMom j)
        (hNeutral j 0 (by decide) Fin.elim0)
  have hQuartic j (α : Fin 4 → Bool × Bool) :
      receiverAction D (B j) Fin.elim0 α 0 = receiverAction D (receiverContact D g c j) Fin.elim0 α 0 :=
    routeB_preparedQuarticContact_of_incoming A band g cL V hfin j (B j) α hRatio (hIn j)
  have hSingleton j (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) :
      receiverAction D (B j) col α 0 = receiverAction D (receiverContact D g c j) col α 0 := by
    cases j with
    | zero =>
      have hB : B 0 = prepared D g 0 (packet9RouteBReferencePlaneSeed D g cL V hfin) :=
        congrArg (prepared D g 0) hSeed
      rw [hB]
      exact routeB_preparedSingletonContact_zero_of_pinnedCarry A band g cL V hfin hb hbπ col α
        hPin (hDiv 0) hDen hCarry (hB ▸ hNeutral 0 1 (by decide) col)
    | succ l =>
      have hColour : c = fun r χ => cL r (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) := by
        funext r χ
        rw [show c = packet9ChiralityTransport D cL from rfl, packet9ChiralityTransport,
          packet9FlavorChiralityEquiv_symm]
      rw [hColour]
      exact routeB_preparedSingletonContact_succ_of_incoming A band g cL V hfin l hb.le
        (B (l+1)) col α (hLocal (l+1)).1 (hIn (l+1)) (hNeutral (l+1) 1 (by decide) col)
  exact routeB_scalarDegreeOwnerExchangedSum_eq_of_localizedReceiverContacts D g k w C c
    T Uord hk hw hLocal hQuad hQuartic hSingleton

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

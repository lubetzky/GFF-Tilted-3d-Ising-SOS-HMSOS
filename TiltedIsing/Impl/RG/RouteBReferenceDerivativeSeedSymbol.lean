-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinarySymbolPrefix
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedIncomingSeed
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryIncomingSymbol
import TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTrackGrouping
import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreMass
import TiltedIsing.Impl.RG.RouteBReferenceSplitSeedFibre
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral

/-! # The initial symbol on the selected derivative-labelled ordinary track -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The setwise grouping of the actual derivative seed gives the incoming
symbol needed to start the ordinary prefix induction. The four kinetic
atoms and all bare orders are those of the same seed witness. -/
theorem packet9RouteB_derivativeSeedSymbol_of_incomingRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g band : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (F : RouteBReferenceOrders) (hfin) (M : ℕ)
    (v : NativePositionWords packet9RouteBDerivativeSeedBase.2)
    {κ ρ κK ρK : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hκK : 0 ≤ κK) (hρK : 0 < ρK) :
    let A := movingNativeChart (P.O i.1 i.2)
    let D := packet7C3SelectedChart P i
    let L := packet9RouteBDerivativeSeedBase.2
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
    let K := bulk D (selectedOrdinaryUVEndpoint P i) g 0
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c F hfin)
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    F.PinnedViaUV D →
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    K.FiniteAt κK ρK (infraredScale D.shell 0) →
    (∀ l : NativePositionLocalLabel 0,
      v 0 (.inr l) = VectorMeasure.dirac 0 (-nativePositionKineticContacts D g 0 0 l)) →
    (∀ f (hf : 2 ≤ f) (he : Even f) (β : Fin f → Bool × Bool) (E : Set (Pos f 0)),
      HasSum (fun r : ℕ => v 0 (.inl ⟨⟨f,hf,he⟩,r,β⟩) E)
        (B f 0 (fun l => (β l, JetMultiIndex.zero)) Fin.elim0 E)) →
    nativeJetPlaneFamilyMass (L.degree 0) κ ρ 1 1 (L.directions 0) (v 0) < ⊤ →
    (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ v 0 l = 0) →
    Packet9RouteBPreparedIncomingOnBand D 0 band M (Q.sourcePrepared 0) U →
    PlaneLeafSymbolInv D (L.degree 0) (L.colors 0) (L.directions 0) (v 0) 0
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) K := by
  intro A D L Z Q K B U hPin hRatio hFinite hAtom hBare hMass hNeutral hIncoming
  let : Countable (packet9RouteBDerivativeSeedBase.1 0) :=
    packet9RouteB_derivativeTrackLabels_countable 0 0
  let hd := packet9RouteB_derivativeSeedBase_directions_le_two 0
  let ν : OrdinaryEndpoint := fun f a =>
    if hf : 2 ≤ f then (packet7C3SeedPhysicalFactor D f : ℂ) •
      routeBReferenceUVMeasure D g F f 0 hf Fin.elim0 a (hfin f 0 hf Fin.elim0 a)
    else 0
  have hν : ν = selectedOrdinaryUVEndpoint P i g :=
    packet9RouteBReferenceSeed_ordinaryEndpoint_eq_selected_of_pinnedViaUV P i g F _ hPin
  have hValue : K.value = Q.sourcePrepared 0 [] := by
    have h := (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g c F hfin hRatio 0).1
    change Q.sourcePrepared 0 [] = (bulk D (fun _ => ν) g 0).value at h
    rw [hν] at h
    exact h.symm
  obtain ⟨V,hV,_⟩ := packet9RouteB_groupedOrdinaryTrack_of_planeMass L hd v κ ρ 0 M
    hκ.le hρ (by simpa only [pow_zero, inv_one] using hMass)
  have hSet := packet9RouteB_groupedOrdinaryFibre_hasSum_of_sector L hd v V hV
  have hEq := packet9RouteB_groupedDerivativeSeed_eq_prepared D g c F hfin v hAtom hBare V hV
  refine packet9RouteB_nativeOrdinarySymbolInv_of_preparedIncoming L v hd D B 0 M band
    (Q.sourcePrepared 0) K hValue (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g 0)
    hκK hρK (div_pos D.shell.dStar.property (by positivity)) hFinite 1 κ (by norm_num) hκ hNeutral
    (packet9RouteB_groupedOrdinaryFibre_spatial_lt_top L hd v κ ρ 1 hρ (by norm_num) hMass)
    ?_ hIncoming
  intro q E hE
  have h := hSet q E hE
  rw [hEq q Fin.elim0] at h
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

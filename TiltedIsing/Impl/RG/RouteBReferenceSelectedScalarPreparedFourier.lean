-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarFixedCut
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import all TiltedIsing.Impl.RG.RouteBReferenceShapeFibre
import TiltedIsing.Impl.RG.SelectedReceiverBridge
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The scalar Fourier sum on the prepared incoming words -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- On one ordered vacuum allocation, the prepared lattice Fourier sum
equals the history sum of the plane words in the incoming identity. -/
theorem routeB_occurrenceFourier_allocation_eq_of_preparedIncoming
    (D₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart D₀)).discriminant)^r •
      V f n hf χ α r).variation Set.univ) ≠ ⊤)
    (hPin : V.PinnedViaUV (physicalNativeShellChart D₀))
    (hRatio : ∀ l, ‖nativeStepRatio (physicalNativeShellChart D₀) g l‖ ≤ 1/2)
    (j : ℕ) (p : ReferenceSamplingPlane) (col : Colour) (B : SelectedPlaneWords)
    {r : ℝ} (hp : p ∈ Metric.ball 0 r) (hr : r ≤ band)
    {n : ℕ} (datum : SourceRGVacuumColorDatum (n+1)) (owner : Fin 2 → Fin (n+1)) :
    let D := physicalNativeShellChart D₀
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D₀ g {Z with source := -Z.source}).toPrimitive
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let e (z : Pt) : SourceWord := [(0,col 0),(-z,col 1)]
    let key (d : SelectedP180ScalarShape) :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
      ⟨d.r, packet9RouteBVacuumDatum d, fun l => (d.sourceSlots l).1⟩
    (∀ x y : JetLeg, Summable (fun z : Pt => ‖G.value (x,z) (y,0)‖)) →
    (∀ f m, 2 ≤ f → Even f → m ≤ 2 → ∀ (β : ReceiverLegs f) col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B f m β col = 0) →
    (∀ d : SelectedP180ScalarShape, routeBReceiverHistoryIntegrable D g j B d col) →
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.sourcePrepared j) B) →
    (∑' o : {o : SelectedP180ShapeHistory // key o.1 = ⟨n,datum,owner⟩},
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180PlaneOccurrenceTerm D g j B col (.inr 1) o.val]) =
    ∑' z, heightTestPhase (packet8ReflInv k) (-z) * 2 *
      ((((n+1).factorial : ℂ)⁻¹ * ((e z).length.factorial : ℂ)⁻¹ *
        ∏ l, (((subword (e z) owner l).length.factorial : ℕ) : ℂ)) *
        sourceRGVacuumContraction (Q.paired j) (n+1) datum
          (fun l => Q.sourcePrepared j (subword (e z) owner l))) := by
  classical
  intro D G Z Q k q e key hLine hNeutral hHistory hIncoming
  let L := {legs : ∀ i, Fin (datum.degree i + 2) → SelectedPlaneLeg //
    ∀ i l, (legs i l).1.2 = datum.color i l}
  let zero : L := ⟨fun i l => ((false, datum.color i l), JetMultiIndex.zero), fun _ _ => rfl⟩
  let E := packet9RouteBVacuumShapeFibreEquiv datum owner
  let base := (E zero).val
  have hKey : key base = ⟨n,datum,owner⟩ := (E zero).property
  have hKey' : (⟨n, (packet9RouteBVacuumDatum base, fun l => (base.sourceSlots l).1)⟩ :
      Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1))) = ⟨n,datum,owner⟩ :=
    hKey
  have hPair := eq_of_heq (Sigma.mk.inj_iff.mp hKey').2
  have hDatum : packet9RouteBVacuumDatum base = datum := congrArg Prod.fst hPair
  have hOwner : (fun l => (base.sourceSlots l).1) = owner := congrArg Prod.snd hPair
  have hGroup := routeB_occurrenceFourier_allocation_eq_fixedCut D g j B col q datum owner
  refine hGroup.trans ?_
  have hf (v : Fin (base.r+1)) : 2 ≤ base.fields v := by
    have ⟨a, ha⟩ := base.fields_even v
    have hp := base.fields_positive v
    omega
  have hm := selectedP180Shape_sourceCount_le_two base
  have hRatio' (l : ℕ) : 1 + routeBReferenceIncoming D g l ≠ 0 := by
    cases l with
    | zero => simp [routeBReferenceIncoming]
    | succ l =>
      change 1 + nativeStepRatio D g (l+1) ≠ 0
      intro h
      have hNeg : nativeStepRatio D g (l+1) = -1 := by
        rw [add_comm] at h
        exact eq_neg_of_add_eq_zero_left h
      have hBound := hRatio (l+1)
      change ‖nativeStepRatio D g (l+1)‖ ≤ 1/2 at hBound
      norm_num [hNeg] at hBound
  have hCut := routeB_pairHeightTest_incomingAllocation_eq_plane D₀ band g c V hfin
    (Packet3.RouteBReferenceOrders.neutral_of_pinnedViaUV hPin) hRatio'
    j base p col B hp hr (hRatio j) hLine
    (fun v => hNeutral _ _ (hf v) (base.fields_even v) (hm v))
    (fun v β col => complexMeasure_isFiniteMeasure_variation (B (base.fields v) (base.sources v) β col))
    (fun l H => hHistory (vacuumShapeWithLegs base l.val l.property) H) hIncoming
  dsimp only at hCut
  rw [hDatum, hOwner] at hCut
  refine Eq.trans ?_ hCut.symm
  apply congrArg (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [vacuumShapeFibre_fixedCut datum owner l]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

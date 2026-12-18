-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarAllocations
public import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreFourier
import TiltedIsing.Impl.RG.RouteBReferenceScalarShapeFourier
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceMatchedChildCoordinates
import TiltedIsing.Impl.RG.RouteBReferencePreparedNeutralFlavour
import TiltedIsing.Impl.RG.SelectedRouteBAllocationNormalization

/-! # Signed two-source vacuum comparison on the incoming words -/

public section

open MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

variable (D₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
  (V : RouteBReferenceOrders) (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
    (packet7C3Parameters (physicalNativeShellChart D₀)).discriminant)^r •
    V f n hf χ α r).variation Set.univ) ≠ ⊤)
  (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
    (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
    ∀ n, V f m hf χ α n = 0)
  (hRatio : ∀ j, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g j ≠ 0)

include hV hRatio

/-- For a complete two-source vacuum cut, the incoming identities identify the
lattice Fourier sum with the signed sum over the corresponding plane rows. -/
theorem routeB_pairHeightTest_incomingAllocation_eq_plane
    (j : ℕ) (d : SelectedP180ScalarShape) (p : ReferenceSamplingPlane) (col : Colour)
    (B : SelectedPlaneWords) {r : ℝ} (hp : p ∈ Metric.ball 0 r) (hr : r ≤ band) :
    let D := physicalNativeShellChart D₀
    let G := sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D₀ g {Z with source := -Z.source}).toPrimitive
    let U := Q.sourcePrepared j
    let owner (l : Fin 2) := (d.sourceSlots l).1
    let L := {legs : ∀ v, Fin (d.fields v) → SelectedPlaneLeg //
      ∀ v l, (legs v l).1.2 = (d.legs v l).1.2}
    let shape (legs : L) := vacuumShapeWithLegs d legs.val legs.property
    let A := selectedPlaneOccurrenceFamily d
    let factor := selectedPlaneOccurrenceFactor d
    let k := packet8Refl p
    let q : ReferenceSamplingPlane := WithLp.toLp 2 ![k.1,k.2]
    let scale := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    (∀ x y : JetLeg, Summable (fun z : Pt => ‖G.value (x,z) (y,0)‖)) →
    (∀ v (β : ReceiverLegs (d.fields v)) c,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → B (d.fields v) (d.sources v) β c = 0) →
    (∀ v (β : ReceiverLegs (d.fields v)) c, IsFiniteMeasure (B (d.fields v) (d.sources v) β c).variation) →
    (∀ l : L, ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        factor * planeHistoryDensityAt D g j A d.pick (selectedPlaneBlackColour (shape l))
          (selectedPlaneWhiteColour (shape l)) (fun v k => selectedPlaneDirections (l.val v k))
          H.1.val H.2.val (nativePositionHistoryPlacement A d.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct (selectedPlaneVertexInput (shape l) B col)).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) →
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band 2 U B) →
    (∑' z : Pt, let e : SourceWord := [(0,col 0),(-z,col 1)]
      heightTestPhase (packet8ReflInv k) (-z) * 2 *
        ((((d.r+1).factorial : ℂ)⁻¹ * ((e.length).factorial : ℂ)⁻¹ *
          ∏ v, ((subword e owner v).length.factorial : ℂ)) *
          sourceRGVacuumContraction (Q.paired j) (d.r+1) (packet9RouteBVacuumDatum d)
            (fun v => U (subword e owner v)))) =
      scale * ∑ l : L, ∫ᵛ x, packet8ForwardPhase q (displacement D x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow (shape l) D g j B col (.inr 1)] := by
  classical
  intro D G Z Q U owner L shape A factor k q scale hz hLine hPlane hFin hInt hIncoming
  let N := ((d.r+1).factorial : ℂ)⁻¹ * ∏ v, ((d.sources v).factorial : ℂ)
  obtain ⟨b,w,hCut⟩ := routeB_pairHeightTest_vacuumCut_eq_rooted
    D₀ band g c V hfin hV hRatio j d (packet8ReflInv k) col hLine
  let A' := relabelledFamily A b w (Equiv.refl (Fin 0))
  let pick := relabelPick d.pick b w (Equiv.refl (Fin 0))
  let u : ReferenceSamplingPlane := (2 * Real.pi)⁻¹ • q
  let η : Fin 2 → ReferenceSamplingPlane := ![u,-u]
  let μ : Fin 0 ⊕ Fin 2 → ReferenceSamplingPlane := Sum.elim Fin.elim0 η
  have hμ : ∑ i, μ i = 0 := by simp [μ, η, Fintype.sum_sum_type, Fin.sum_univ_two]
  let pivot (v : Fin (d.r+1)) : Fin (A'.words v).length :=
    ⟨0, (vacuumMatchedChildFieldCoordinates D d b w (Equiv.refl _) (fun _ => 0)
      (fun _ => JetMultiIndex.zero) (fun _ => 0) η v).1 ▸ d.fields_positive v⟩
  have hb := (norm_nonneg _).trans (routeB_scalarSourceMomenta_mem_band hp hr 0)
  have hRaw (e : SourceWord) (f : ℕ) (α : Fin f → JetLeg) (x : Fin f → Pt)
      (hn : (∑ l, referenceFlavorCharge (α l).1) ≠ 0) : U e f α x = 0 := by
    dsimp only [U, Q, Z]
    rw [packet9RouteBReferenceAllOrderRun_negatedContacts D₀ band g c V hfin]
    exact packet9RouteBReferenceAllOrderRun_prepared_neutral D₀ band g (-c) V hfin hV hRatio j e f α x hn
  have hChild := routeB_pairCutChildMass_of_preparedIncomingOnBand D j hb d b w U B
    hRaw hIncoming pivot (fun _ => rfl)
  have hLattice := hCut pivot hChild
  have hRead := vacuumPlaneFibre_fourier_of_integrable D g j hz d b w (owner 0)
    B col (.inr 1) μ hμ (fun _ v => hFin v _ _) hInt
  have hPhase (x : Pos 0 2) :
      planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) μ x =
        packet8ForwardPhase q (displacement D x) :=
    routeB_scalarRetainedTest_eq_forwardPhase D q x
  simp_rw [hPhase] at hRead
  have hPair : Q.paired j = G := by
    dsimp only [Q, Z]
    rw [packet9RouteBReferenceAllOrderRun_negatedContacts D₀ band g c V hfin]
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell D₀ band g (-c) V hfin j (hRatio j)).1
  have hAlloc : (∑' z : Pt, let e : SourceWord := [(0,col 0),(-z,col 1)]
      heightTestPhase (packet8ReflInv k) (-z) * 2 *
        ((((d.r+1).factorial : ℂ)⁻¹ * ((e.length).factorial : ℂ)⁻¹ *
          ∏ v, ((subword e owner v).length.factorial : ℂ)) *
          sourceRGVacuumContraction (Q.paired j) (d.r+1) (packet9RouteBVacuumDatum d)
            (fun v => U (subword e owner v)))) =
      N * (∑' z : Pt, heightTestPhase (packet8ReflInv k) (-z) *
        sourceRGVacuumContraction G (d.r+1) (packet9RouteBVacuumDatum d)
          (fun v => U (subword [(0,col 0),(-z,col 1)] owner v))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    let e : SourceWord := [(0,col 0),(-z,col 1)]
    have hWeight := routeBSelectedPlaneShape_twoSourceFactorialCancellation e d rfl
    change ((2 : ℕ).factorial : ℂ) * (sourceAllocationFactor owner : ℂ) =
      ∏ v, ((d.sources v).factorial : ℂ) at hWeight
    rw [sourceAllocationFactor_eq_subword e owner,
      show ((2 : ℕ).factorial : ℂ) = 2 by norm_num] at hWeight
    rw [hPair]
    let phase := heightTestPhase (packet8ReflInv k) (-z)
    let order := ((d.r+1).factorial : ℂ)⁻¹
    let marks := ((e.length).factorial : ℂ)⁻¹
    let counts := ∏ v, ((subword e owner v).length.factorial : ℂ)
    let cut := sourceRGVacuumContraction G (d.r+1) (packet9RouteBVacuumDatum d)
      (fun v => U (subword e owner v))
    change 2 * (marks * counts) = ∏ v, ((d.sources v).factorial : ℂ) at hWeight
    change phase * 2 * ((order * marks * counts) * cut) =
      (order * ∏ v, ((d.sources v).factorial : ℂ)) * (phase * cut)
    rw [← hWeight]
    ring
  rw [hAlloc, hLattice, hRead]
  let norm := jetKernelOneStepDatumNormalization (packet9RouteBVacuumDatum d).family
  rw [show ∀ x : ℂ, N * (norm * A'.wickSign * x) = A'.wickSign * ((N * norm) * x) from fun x => by ring,
    show ∀ x : ℂ, scale * (factor * (A'.wickSign * x)) = A'.wickSign * ((scale * factor) * x) from
      fun x => by ring]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let A₀ := relabelledFamily (selectedPlaneOccurrenceFamily d) b w (Equiv.refl (Fin 0))
  have hCast : (Fin.castAdd 0 : Fin (d.q+d.q) → Fin (d.q+d.q+0)) = id :=
    funext fun l => Fin.ext rfl
  by_cases hc₀ : (diracWickContractionGraph A₀.blackVertex A₀.whiteVertex σ).reachableSetoid = ⊤
  · have hs := routeB_pairRootedMatching_fourier_eq_plane_of_incoming
      D₀ g j p hp hr d b w σ col U B hz hLine hRaw hPlane hFin hIncoming hc₀
    dsimp only [A₀] at hc₀
    rw [ite_eq_left hc₀]
    simp only [hCast, Function.comp_id]
    refine hs.trans ?_
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    let E := Equiv.piCurry (fun v : Fin (d.r+1) => fun _ : Fin (d.fields v) => JetMultiIndex)
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro δ _
    have hLeg (v : Fin (d.r+1)) (l : Fin (d.fields v)) :
        vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,l⟩) =
          ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1, E δ v l) := by
      have hh := pick.apply_symm_apply ⟨v,l⟩
      rcases hSlot : pick.symm ⟨v,l⟩ with t | t | t
      · simp only [hSlot, vacuumMatchingLegs, Function.comp_apply] at hh ⊢
        exact congrArg (fun i : Σ v, Fin (d.fields v) => (_, δ i)) hh
      · simp only [hSlot, vacuumMatchingLegs, Function.comp_apply] at hh ⊢
        exact congrArg (fun i : Σ v, Fin (d.fields v) => (_, δ i)) hh
      · exact t.elim0
    simp only [Sigma.eta, Equiv.symm_apply_apply, vacuumMatchingLegs] at hLeg ⊢
    simp only [hLeg, pick]
    rfl
  · dsimp only [A₀] at hc₀
    rw [ite_eq_right hc₀, mul_zero]
    simp only [planeRoutedReadoutTerm, hc₀, dite_false, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

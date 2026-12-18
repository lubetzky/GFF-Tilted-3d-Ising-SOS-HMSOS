-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootedTupleFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedMatching
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # The short-row comparison on the complete rooted history carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

noncomputable section

/-- The signed native principal contraction in quotient occurrence order.
The line uses the actual lifted endpoint positions on the plane, with the
original connected factorial and the original planar endpoint amplitudes. -/
@[expose] def physicalT3NativeUVPrincipalHistoryRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (line : HexCoord → ℂ) {T : RGTorusShape} {k : ℕ}
    {p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumTorusTupleHistory p)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords p))) → HexCoord) : ℂ :=
  let words := physicalTorusOuterWords p
  let label := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h.1.property)
  let bs := firstTreeRoleBlackSlot role h.1.property
  let ws := firstTreeRoleWhiteSlot role h.1.property
  let C a b := line (torusFirstStepModeCoordinates (x (bs a)) -
    torusFirstStepModeCoordinates (x (ws b)))
  let amp v := vacuumPlanarAllocatedAmplitude D β ξ w (P v) []
  outerBBFProduct h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val
    (physicalVacuumOrderSign 0 ⟨p,h⟩) amp C

/-- The tree length on a lifted quotient history. The endpoint trees
are from the fixed reference tuple, and the selected lines use the
actual positions at the given lift. -/
@[expose] def physicalT3NativeUVLiftedHistoryLength
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    {p : Fin (k+1) → TorusFirstTreesInput T J}
    (ref : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumTorusTupleHistory p)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords p))) → HexCoord) : ℝ :=
  let label := firstTreeInputSlotLabel (physicalTorusOuterWords p)
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
  let bs := firstTreeRoleBlackSlot role h.1.property
  let ws := firstTreeRoleWhiteSlot role h.1.property
  let i := h.2.2.1.val
  (∑ v, vacuumInputConnectingLength (ref v)) +
    ∑ l, momentumNorm (rgIntegerDisplacement
      (x (bs (jetKernelOneStepHistoryBlackEmbedding i l)) -
        x (ws (jetKernelOneStepHistoryWhiteEmbedding i l))))

private theorem uvHistoryMatch_of_equal_inputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (P P' : Fin (k+1) → TorusFirstTreesPlanarInput) (hP : P' = P)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (ref : Fin (k+1) → TorusFirstTreesPlanarInput)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords p))) → HexCoord)
    (hx : ∀ j, let label := firstTreeInputSlotLabel (physicalTorusOuterWords p) j
      let owner := (firstTreeInputSlotEnum (physicalTorusOuterWords p) j).1
      (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T label.1 ∧
        (x j, decide (label.2 = 0)) ∈ ((P owner).support : Set HexVertex)) :
    ∃ e : VacuumTorusTupleHistory p ≃ VacuumBarePlanarHistory P', ∀ h,
      physicalT3NativeUVPrincipalHistoryRow D β ξ w line P h x =
        physicalT3NativeUVPlanarRow D β ξ w line P' (e h) ∧
      physicalT3NativeUVLiftedHistoryLength ref h x =
        (∑ v, vacuumInputConnectingLength (ref v)) +
        ∑ l, momentumNorm
          (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement P' (e h) l)) := by
  subst P'
  obtain ⟨e, he⟩ := physicalT3_nativeUVProjectedRows_eq_planar_with_length D β ξ w line
    p P hi hproj ref x hx
  exact ⟨e, fun h => ⟨(he h).2.1, (he h).2.2.symm⟩⟩

private theorem uvPlanarRootedRow_eq_div_of_mem
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (line : HexCoord → ℂ) {k : ℕ}
    (P : Fin (k+1) → TorusFirstTreesPlanarInput) (h : VacuumBarePlanarHistory P)
    (hroot : 0 ∈ physicalT3NativeUVPlanarCells P) :
    physicalT3NativeUVPlanarRootedRow D β ξ w line P h =
      physicalT3NativeUVPlanarRow D β ξ w line P h / ((physicalT3NativeUVPlanarCells P).card : ℂ) := by
  unfold physicalT3NativeUVPlanarRootedRow
  split
  · rfl
  · exact (‹¬ _› hroot).elim

/-- Across all regular rooted tuples, the embedded pinned lifts of the
quotient histories and the independently rooted planar histories are
bijective. Their signed contributions with the root divisor agree, and
they satisfy the same length test using the transported endpoint trees. -/
theorem physicalT3_nativeUVRootedHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (k : ℕ) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let Torus := PhysicalT3NativeUVRegularTorusTuple D T k
    let Planar := PhysicalT3NativeUVRegularPlanarTuple D T k
    let torusInputs (p : Torus) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (p.val v)
    let torusCells (p : Torus) := witnessFirstStepVacuumCells ⟨k, torusInputs p⟩
    let planarInputs (p : Planar) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (p.val v)
    let planarCells (p : Planar) := physicalT3NativeUVPlanarCells (planarInputs p)
    let Rooted := {p : Torus // q 0 ∈ torusCells p}
    let Embedded := {p : Planar // 0 ∈ planarCells p ∧ Set.InjOn q (planarCells p : Set HexCoord)}
    let words (p : Torus) := physicalTorusOuterWords (torusInputs p)
    ∃ (ref : Torus → Fin (k+1) → RGPlanarPattern)
      (pin : Rooted → Fin (k+1)) (period : Rooted → Γ)
      (x : (p : Torus) → Fin (Fintype.card (FirstTreeInputSlot (words p))) → HexCoord),
      (∀ p v, torusFirstStepPlanarPatternProjection T (ref p v) = some (p.val v)) ∧
      (∀ p v, Set.InjOn q (torusFirstTreesLiftChart
        (rgPlanarPatternSupportFinset (ref p v)) : Set HexCoord)) ∧
      (∀ p j, let slot := firstTreeInputSlotEnum (words p) j
        let label := firstTreeInputSlotLabel (words p) j
        (x p j : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T label.1 ∧
          (x p j, decide (label.2 = 0)) ∈ rgPlanarPatternSupportFinset (ref p slot.1)) ∧
      let refInput (p : Torus) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (ref p v)
      let translate (p : Torus) (u : Fin (k+1) → Γ) :=
        fun v => lastModeUVTranslateInput (u v).val (refInput p v)
      let positions (p : Torus) (u : Fin (k+1) → Γ) j :=
        x p j + (u (firstTreeInputSlotEnum (words p) j).1).val
      let lifts (p : Rooted) :=
        {u : Fin (k+1) → Γ // u (pin p) = period p ∧
          Set.InjOn q (physicalT3NativeUVPlanarCells (translate p.val u) : Set HexCoord)}
      let A := Σ p : Rooted, Σ _ : lifts p, VacuumTorusTupleHistory (torusInputs p.val)
      let B := Σ p : Embedded, VacuumBarePlanarHistory (planarInputs p.val)
      ∃ e : A ≃ B, ∀ a,
        planarInputs (e a).1.val = translate a.1.val a.2.1.val ∧
        let H := (e a).2
        let h := a.2.2
        let pos := positions a.1.val a.2.1.val
        (physicalT3NativeUVPrincipalHistoryRow D β ξ w line (translate a.1.val a.2.1.val) h pos /
          ((torusCells a.1.val).card : ℂ) =
          physicalT3NativeUVPlanarRootedRow D β ξ w line (planarInputs (e a).1.val) H) ∧
        (physicalT3NativeUVLiftedHistoryLength (refInput a.1.val) h pos =
          (∑ v, vacuumInputConnectingLength (refInput a.1.val v)) +
          ∑ l, momentumNorm (rgIntegerDisplacement
            (physicalT3NativeUVPlanarDisplacement (planarInputs (e a).1.val) H l))) := by
  intro Γ q Torus Planar torusInputs torusCells planarInputs planarCells Rooted Embedded words
  obtain ⟨ref, pin, period, hproj, hchart, E, hE⟩ := physicalT3_nativeUVRootedTupleEquiv D hT k 0
  have hRef (p : Torus) (v : Fin (k+1)) :=
    (torusFirstStepPlanarPatternProjection_eq_some_iff T _ _).mp (hproj p v)
  choose hi hp using hRef
  let refInput (p : Torus) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (ref p v)
  have hRefProj (p : Torus) (v : Fin (k+1)) :
      (torusInputs p v).map id Subtype.val = (refInput p v).project T (hi p v) :=
    congrArg Sum.inl (hp p v).symm
  have hLift (p : Torus) :=
    physicalT3_nativeUVSlotLifts_of_projection (torusInputs p) (refInput p) (hi p) (hRefProj p)
  choose x hx _ hShift using hLift
  refine ⟨ref, pin, period, x, hproj, hchart, hx, ?_⟩
  intro R translate positions lifts A B
  let Tuple := Σ p : Rooted, lifts p
  have hInputs (a : Tuple) :
      planarInputs (E a).val = translate a.1.val a.2.val :=
    funext fun v => congrArg Sum.inl ((hE a).1 v)
  have hHist (a : Tuple) :
      ∃ e : VacuumTorusTupleHistory (torusInputs a.1.val) ≃
          VacuumBarePlanarHistory (planarInputs (E a).val),
        ∀ h,
          physicalT3NativeUVPrincipalHistoryRow D β ξ w line (translate a.1.val a.2.val) h
            (positions a.1.val a.2.val) =
            physicalT3NativeUVPlanarRow D β ξ w line (planarInputs (E a).val) (e h) ∧
          physicalT3NativeUVLiftedHistoryLength (R a.1.val) h (positions a.1.val a.2.val) =
            (∑ v, vacuumInputConnectingLength (R a.1.val v)) +
            ∑ l, momentumNorm (rgIntegerDisplacement
              (physicalT3NativeUVPlanarDisplacement (planarInputs (E a).val) (e h) l)) := by
    let p := a.1.val
    let u := a.2.val
    have hi' (v : Fin (k+1)) := lastModeUVTranslateInput_injOn T (u v) (R p v) (hi p v)
    have hp' (v : Fin (k+1)) : (torusInputs p v).map id Subtype.val =
        (translate p u v).project T (hi' v) :=
      (hRefProj p v).trans (lastModeUVTranslateInput_project T (u v) (R p v) (hi p v)).symm
    exact uvHistoryMatch_of_equal_inputs D β ξ w line (torusInputs p) (translate p u)
      (planarInputs (E a).val) (hInputs a) hi' hp' (R p) (positions p u) (hShift p u)
  choose e he using hHist
  let assoc : A ≃ (Σ a : Tuple, VacuumTorusTupleHistory (torusInputs a.1.val)) :=
    (Equiv.sigmaAssoc (fun p : Rooted => fun _ : lifts p =>
      VacuumTorusTupleHistory (torusInputs p.val))).symm
  let total : A ≃ B := assoc.trans
    (Equiv.sigmaCongr (β₂ := fun p : Embedded => VacuumBarePlanarHistory (planarInputs p.val)) E e)
  refine ⟨total, ?_⟩
  rintro ⟨p,u,h⟩
  change planarInputs (E ⟨p,u⟩).val = _ ∧ _
  refine ⟨hInputs ⟨p,u⟩, ?_⟩
  have hroot : 0 ∈ physicalT3NativeUVPlanarCells (planarInputs (E ⟨p,u⟩).val) :=
    (E ⟨p,u⟩).property.1
  have hcard : (physicalT3NativeUVPlanarCells (planarInputs (E ⟨p,u⟩).val)).card =
      (torusCells p.val).card := (hE ⟨p,u⟩).2
  have hsigned := (he ⟨p,u⟩ h).1
  have hlength := (he ⟨p,u⟩ h).2
  refine ⟨?_, hlength⟩
  let P := planarInputs (E ⟨p,u⟩).val
  let H := e ⟨p,u⟩ h
  let value := physicalT3NativeUVPlanarRow D β ξ w line P H
  change _ = physicalT3NativeUVPlanarRootedRow D β ξ w line P H
  calc
    _ = value / ((torusCells p.val).card : ℂ) := congrArg (· / ((torusCells p.val).card : ℂ)) hsigned
    _ = value / ((physicalT3NativeUVPlanarCells P).card : ℂ) :=
      congrArg (fun n : ℕ => value / (n : ℂ)) hcard.symm
    _ = _ := (uvPlanarRootedRow_eq_div_of_mem D β ξ w line P H hroot).symm

end

end TiltedIsing.Impl.RG.Packet3

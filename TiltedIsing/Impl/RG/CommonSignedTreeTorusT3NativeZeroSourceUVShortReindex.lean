-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortestHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTorusTails
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # Matching the two complete short ultraviolet history sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

noncomputable section

/-- The independently rooted regular planar histories below the common
tree cutoff are indexed exactly once by the original rooted quotient
histories whose shortest lifted tree is below that cutoff. The signed
row on the planar side includes its original root divisor. -/
theorem physicalT3_nativeUVShortHistoriesEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (k : ℕ) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let cutoff := vacuumTreeSystole T / 4
    let Torus := PhysicalT3NativeUVRegularTorusTuple D T k
    let Planar := PhysicalT3NativeUVRegularPlanarTuple D T k
    let torusInputs (p : Torus) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (p.val v)
    let torusCells (p : Torus) := witnessFirstStepVacuumCells ⟨k, torusInputs p⟩
    let planarInputs (p : Planar) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (p.val v)
    let planarCells (p : Planar) := physicalT3NativeUVPlanarCells (planarInputs p)
    let Rooted := {p : Torus // q 0 ∈ torusCells p}
    let Embedded := {p : Planar // 0 ∈ planarCells p ∧ Set.InjOn q (planarCells p : Set HexCoord)}
    let X := Σ p : Rooted, VacuumTorusTupleHistory (torusInputs p.val)
    let Y := Σ p : Embedded, VacuumBarePlanarHistory (planarInputs p.val)
    let words (p : Torus) := physicalTorusOuterWords (torusInputs p)
    ∃ (ref : Torus → Fin (k+1) → RGPlanarPattern)
      (pin : Rooted → Fin (k+1)) (period : Rooted → Γ)
      (x : (p : Torus) → Fin (Fintype.card (FirstTreeInputSlot (words p))) → HexCoord)
      (u₀ : X → Fin (k+1) → Γ) (refPlanar : Y → Fin (k+1) → RGPlanarPattern),
      (∀ p v, torusFirstStepPlanarPatternProjection T (ref p v) = some (p.val v)) ∧
      (∀ p v, Set.InjOn q (torusFirstTreesLiftChart
        (rgPlanarPatternSupportFinset (ref p v)) : Set HexCoord)) ∧
      (∀ p j, let slot := firstTreeInputSlotEnum (words p) j
        let label := firstTreeInputSlotLabel (words p) j
        (x p j : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T label.1 ∧
          (x p j, decide (label.2 = 0)) ∈ rgPlanarPatternSupportFinset (ref p slot.1)) ∧
      let R (p : Torus) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (ref p v)
      let position (p : Torus) (u : Fin (k+1) → Γ) j :=
        x p j + (u (firstTreeInputSlotEnum (words p) j).1).val
      let len (a : X) (u : Fin (k+1) → Γ) :=
        physicalT3NativeUVLiftedHistoryLength (p := torusInputs a.1.val) (R a.1.val) a.2 (position a.1.val u)
      let planarLen (b : Y) := (∑ v, vacuumInputConnectingLength (.inl (refPlanar b v))) +
        ∑ l, momentumNorm (rgIntegerDisplacement
          (physicalT3NativeUVPlanarDisplacement (planarInputs b.1.val) b.2 l))
      let translated (a : X) (v : Fin (k+1)) :=
        lastModeUVTranslateInput (u₀ a v).val (R a.1.val v)
      let principal (a : X) := physicalT3NativeUVPrincipalHistoryRow D β ξ w line
        (p := torusInputs a.1.val) (translated a) a.2 (position a.1.val (u₀ a)) /
        ((torusCells a.1.val).card : ℂ)
      let plane (b : Y) := physicalT3NativeUVPlanarRootedRow D β ξ w line (planarInputs b.1.val) b.2
      (∀ a, u₀ a (pin a.1) = period a.1 ∧ ∀ u, u (pin a.1) = period a.1 →
        len a (u₀ a) ≤ len a u) ∧
      (∀ a, len a (u₀ a) = (∑ v, vacuumInputConnectingLength (R a.1.val v)) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVTorusDisplacement a.2 l))) ∧
      (∀ a, len a (u₀ a) < cutoff →
        let label := firstTreeInputSlotLabel (words a.1.val)
        let role := firstTreeChoiceRole (fun l => (label l).2 != 0) a.2.1.val
        let bs := firstTreeRoleBlackSlot role a.2.1.property
        let ws := firstTreeRoleWhiteSlot role a.2.1.property
        let pos := position a.1.val (u₀ a)
        ∀ s t, momentumNorm (rgIntegerDisplacement
          (torusFirstStepModeCoordinates (pos (bs s)) - torusFirstStepModeCoordinates (pos (ws t)))) ≤
          cutoff) ∧
      (∀ b v, rgPlanarPatternSize (refPlanar b v) = rgPlanarPatternSize (b.1.val.val v)) ∧
      ∃ e : {a : X // len a (u₀ a) < cutoff} ≃ {b : Y // planarLen b < cutoff},
        ∀ a, planarInputs (e a).val.1.val = translated a.val ∧
          principal a.val = plane (e a).val := by
  intro Γ q cutoff Torus Planar torusInputs torusCells planarInputs planarCells Rooted Embedded
    X Y words
  obtain ⟨ref,pin,period,x,hproj,hchart,hx,E,hE⟩ := physicalT3_nativeUVRootedHistoryEquiv D β ξ w line hT k
  let R (p : Torus) (v : Fin (k+1)) : TorusFirstTreesPlanarInput := .inl (ref p v)
  let position (p : Torus) (u : Fin (k+1) → Γ) j :=
    x p j + (u (firstTreeInputSlotEnum (words p) j).1).val
  let U (a : X) := {u : Fin (k+1) → Γ // u (pin a.1) = period a.1}
  let len (a : X) (u : Fin (k+1) → Γ) :=
    physicalT3NativeUVLiftedHistoryLength (p := torusInputs a.1.val) (R a.1.val) a.2 (position a.1.val u)
  let translate (p : Torus) (u : Fin (k+1) → Γ) :=
    fun v => lastModeUVTranslateInput (u v).val (R p v)
  let Lifts (p : Rooted) :=
    {u : Fin (k+1) → Γ // u (pin p) = period p ∧
      Set.InjOn q (physicalT3NativeUVPlanarCells (translate p.val u) : Set HexCoord)}
  let A := Σ p : Rooted, Σ _ : Lifts p, VacuumTorusTupleHistory (torusInputs p.val)
  have hGeo (a : X) := physicalT3_nativeUVShortestHistory_of_slotLifts
    (ref a.1.val) a.2 (pin a.1) (period a.1) (x a.1.val) (fun j => (hx a.1.val j).2)
  choose uMin hMin hShort hLengthMin hEmbed using hGeo
  let u₀ (a : X) := (uMin a).val
  let refPlanar (b : Y) := ref (E.symm b).1.val
  let planarLen (b : Y) := (∑ v, vacuumInputConnectingLength (.inl (refPlanar b v))) +
    ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement
      (planarInputs b.1.val) b.2 l))
  refine ⟨ref,pin,period,x,u₀,refPlanar,hproj,hchart,hx,?_,?_,?_,?_,?_⟩
  · exact fun a => ⟨(uMin a).property, fun u hu => hMin a ⟨u,hu⟩⟩
  · intro a
    change len a (u₀ a) = _
    rw [show len a (u₀ a) = _ from hLengthMin a]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    let label := firstTreeInputSlotLabel (words a.1.val)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) a.2.1.val
    let bs := firstTreeRoleBlackSlot role a.2.1.property
    let ws := firstTreeRoleWhiteSlot role a.2.1.property
    let b := bs (jetKernelOneStepHistoryBlackEmbedding a.2.2.2.1.val l)
    let w := ws (jetKernelOneStepHistoryWhiteEmbedding a.2.2.2.1.val l)
    exact (physicalT3_nativeUV_shortestModeLength_eq_of_positions T
      (x a.1.val b) (x a.1.val w)
      (rgBerezinCoordinateIndex T (label b).1).out (rgBerezinCoordinateIndex T (label w).1).out
      ((hx a.1.val b).1.trans (Quotient.out_eq _).symm)
      ((hx a.1.val w).1.trans (Quotient.out_eq _).symm)).symm
  · exact fun a ha => (hEmbed a (uMin a) ha).2
  · intro b v
    have h := (hE (E.symm b)).1
    rw [E.apply_symm_apply] at h
    have hp := Sum.inl.inj (congrFun h v)
    change b.1.val.val v =
      firstBulkTranslatePattern ((E.symm b).2.1.val v).val (refPlanar b v) at hp
    exact (torusFirstStep_translatePattern_size _ _).symm.trans (congrArg rgPlanarPatternSize hp.symm)
  · let shortTorus (a : X) := len a (u₀ a) < cutoff
    let shortLift (a : A) := len ⟨a.1,a.2.2⟩ a.2.1.val < cutoff
    have hLength (a : A) : shortLift a ↔ planarLen (E a) < cutoff := by
      have h := (hE a).2.2
      change len ⟨a.1,a.2.2⟩ a.2.1.val =
        (∑ v, vacuumInputConnectingLength (R a.1.val v)) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement
          (planarInputs (E a).1.val) (E a).2 l)) at h
      have hRef : refPlanar (E a) = ref a.1.val :=
        congrArg (fun b : A => ref b.1.val) (E.symm_apply_apply a)
      let length (s : Fin (k+1) → RGPlanarPattern) :=
        (∑ v, vacuumInputConnectingLength (.inl (s v))) +
          ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement
            (planarInputs (E a).1.val) (E a).2 l))
      have hLen : planarLen (E a) = length (ref a.1.val) := congrArg length hRef
      exact Iff.of_eq (congrArg (· < cutoff) (h.trans hLen.symm))
    let chooseLift (a : {a : X // shortTorus a}) : {a : A // shortLift a} :=
      ⟨⟨a.val.1, ⟨u₀ a.val, (uMin a.val).property, (hEmbed a.val (uMin a.val) a.property).1⟩,
        a.val.2⟩, a.property⟩
    let collapse (a : {a : A // shortLift a}) : {a : X // shortTorus a} :=
      let H : X := ⟨a.val.1,a.val.2.2⟩
      ⟨H, ((hShort H ⟨a.val.2.1.val,a.val.2.1.property.1⟩).mp a.property).2⟩
    let e₀ : {a : X // shortTorus a} ≃ {a : A // shortLift a} :=
      ⟨chooseLift, collapse, fun _ => rfl, by
        rintro ⟨⟨p,u,h⟩,hs⟩
        have hu := ((hShort ⟨p,h⟩ ⟨u.val,u.property.1⟩).mp hs).1
        have hU : (uMin ⟨p,h⟩).val = u.val := congrArg (fun v : U ⟨p,h⟩ => v.val) hu.symm
        have h₀ : (chooseLift (collapse ⟨⟨p,u,h⟩,hs⟩)).val.2.1 = u := Subtype.ext hU
        exact Subtype.ext (congrArg (Sigma.mk p) (congrArg (fun v => Sigma.mk v h) h₀))⟩
    let e₁ : {a : A // shortLift a} ≃ {b : Y // planarLen b < cutoff} :=
      E.subtypeEquiv hLength
    exact ⟨e₀.trans e₁, fun a => ⟨(hE (chooseLift a).val).1, (hE (chooseLift a).val).2.1⟩⟩

end

end TiltedIsing.Impl.RG.Packet3

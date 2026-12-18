-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortDifference
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrdinary
import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
import Mathlib.Tactic

/-! # The native short-order correspondence on the original vacuum carriers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

noncomputable section

/-- The common short-history split on the complete torus and planar
orders. Outside the paired short sets, the original nonzero torus
rows are long or exceptional. The original nonzero planar rows are
long, exceptional, or have a nonembedded footprint. -/
theorem physicalT3_nativeUVOrderGeometry_of_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let Γ := rgPeriodLattice T.basis
    let quotient := QuotientAddGroup.mk' Γ
    let sizeCut := min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)
    let cutoff := vacuumTreeSystole T / 4
    let input (u : Fin (k+1) → RGTorusPattern T) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (u v)
    let H u := VacuumTorusTupleHistory (input u)
    let cells u := witnessFirstStepVacuumCells ⟨k,input u⟩
    let reg (u : Fin (k+1) → RGTorusPattern T) := ∀ v, (rgTorusPatternSize (u v) : ℝ) < sizeCut
    let words u := physicalTorusOuterWords (input u)
    let A := Σ u, H u
    let B := Σ v : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory v
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let line := physicalVacuumNativeLatticeRow S.family S.member O 0
    let torus (a : A) := if (0 : HexCoord ⧸ Γ) ∈ cells a.1 then
        physicalTorusOuterHistoryRow D β ξ hT cut G.twist 0 C 0 ∅ ⟨input a.1,a.2⟩ /
          ((cells a.1).card : ℂ) else 0
    let planar (b : B) := physicalT3NativeUVPlanarRootedRow D β ξ cut.cutoff.weights line b.1 b.2
    (∀ a b (x y : HexCoord),
      (x : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T a →
      (y : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T b →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 0 x y γ‖) ∧
        HasSum (physicalVacuumNativeSiteImage S O 0 x y) (C a b)) →
    ∃ (ref : (Fin (k+1) → RGTorusPattern T) → Fin (k+1) → RGPlanarPattern)
      (x : (u : Fin (k+1) → RGTorusPattern T) →
        Fin (Fintype.card (FirstTreeInputSlot (words u))) → HexCoord)
      (shift : A → Fin (k+1) → Γ)
      (refPlane : B → Fin (k+1) → TorusFirstTreesPlanarInput)
      (short : A → Prop) (shortPlane : B → Prop)
      (e : {a // short a} ≃ {b // shortPlane b}),
    (∀ u, reg u → ∀ v, torusFirstStepPlanarPatternProjection T (ref u v) = some (u v)) ∧
    (∀ a, short a → reg a.1 ∧ (0 : HexCoord ⧸ Γ) ∈ cells a.1) ∧
    (∀ a, short a → ∀ l, let label := firstTreeInputSlotLabel (words a.1) l
      let owner := (firstTreeInputSlotEnum (words a.1) l).1
      (x a.1 l : HexCoord ⧸ Γ) = rgBerezinCoordinateIndex T label.1 ∧
        (x a.1 l, decide (label.2 = 0)) ∈ rgPlanarPatternSupportFinset (ref a.1 owner)) ∧
    (∀ a, short a →
      let label := firstTreeInputSlotLabel (words a.1)
      let role := firstTreeChoiceRole (fun l => (label l).2 != 0) a.2.1.val
      let bs := firstTreeRoleBlackSlot role a.2.1.property
      let ws := firstTreeRoleWhiteSlot role a.2.1.property
      let pos l := x a.1 l + (shift a (firstTreeInputSlotEnum (words a.1) l).1).val
      ∀ b w, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates (pos (bs b)) - torusFirstStepModeCoordinates (pos (ws w)))) ≤
        cutoff) ∧
    (∀ a : {a // short a},
      ‖torus a.val - planar (e a).val‖ ≤ physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r
        ⟨input a.val.1,a.val.2⟩ (x a.val.1) (shift a.val)) ∧
    (∀ a, ¬ short a → (0 : HexCoord ⧸ Γ) ∈ cells a.1 → reg a.1 →
      cutoff ≤ (∑ v, vacuumInputConnectingLength (.inl (ref a.1 v))) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVTorusDisplacement a.2 l))) ∧
    (∀ b v, (refPlane b v).edges.card = (b.1 v).edges.card) ∧
    (∀ b, ¬ shortPlane b →
      planar b = 0 ∨ (∃ v, sizeCut ≤ ((b.1 v).edges.card : ℝ)) ∨
      (¬ Set.InjOn quotient (physicalT3NativeUVPlanarCells b.1 : Set HexCoord)) ∨
      cutoff ≤ (∑ v, vacuumInputConnectingLength (refPlane b v)) +
        ∑ l, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement b.1 b.2 l))) := by
  intro Γ quotient sizeCut cutoff input H cells reg words A B C line torus planar hImage
  obtain ⟨reference, pin, period, slot, u₀, planarReference, hproj, hchart, hslot, _, hLen,
    hNear, hSize, E, hE⟩ := physicalT3_nativeUVShortHistoriesEquiv D β ξ cut.cutoff.weights line hT k
  let U := PhysicalT3NativeUVRegularTorusTuple D T k
  let V := PhysicalT3NativeUVRegularPlanarTuple D T k
  let ordinary (v : Fin (k+1) → RGPlanarPattern) : Fin (k+1) → TorusFirstTreesPlanarInput :=
    fun l => .inl (v l)
  let Rooted := {u : U // (0 : HexCoord ⧸ Γ) ∈ cells u.val}
  let Embedded := {v : V // 0 ∈ physicalT3NativeUVPlanarCells (ordinary v.val) ∧
    Set.InjOn quotient (physicalT3NativeUVPlanarCells (ordinary v.val) : Set HexCoord)}
  let X := Σ u : Rooted, H u.val.val
  let Y := Σ v : Embedded, VacuumBarePlanarHistory (ordinary v.val.val)
  let j (a : X) : A := ⟨a.1.val.val,a.2⟩
  let l (b : Y) : B := ⟨ordinary b.1.val.val,b.2⟩
  have hj : Function.Injective j := by
    rintro ⟨a,h⟩ ⟨b,h'⟩ he
    have hab : a = b := Subtype.ext (Subtype.ext (congrArg Sigma.fst he))
    subst b
    exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hl : Function.Injective l := by
    rintro ⟨a,h⟩ ⟨b,h'⟩ he
    have hab : a = b := Subtype.ext (Subtype.ext (funext fun v =>
      Sum.inl.inj (congrFun (congrArg Sigma.fst he) v)))
    subst b
    exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  let len (a : X) :=
    physicalT3NativeUVLiftedHistoryLength (fun v => .inl (reference a.1.val v)) a.2
      (fun t => slot a.1.val t +
        (u₀ a (firstTreeInputSlotEnum (words (j a).1) t).1).val)
  let lenPlane (b : Y) :=
    (∑ v, vacuumInputConnectingLength (.inl (planarReference b v))) +
      ∑ t, momentumNorm (rgIntegerDisplacement (physicalT3NativeUVPlanarDisplacement (l b).1 (l b).2 t))
  let jt (a : {a : X // len a < cutoff}) := j a.val
  let lp (b : {b : Y // lenPlane b < cutoff}) := l b.val
  let et := Equiv.ofInjective jt (hj.comp Subtype.val_injective)
  let ep := Equiv.ofInjective lp (hl.comp Subtype.val_injective)
  let e := et.symm.trans (E.trans ep)
  let pack (a : A) (hreg : reg a.1) (hroot : (0 : HexCoord ⧸ Γ) ∈ cells a.1) : X :=
    ⟨⟨⟨a.1,hreg⟩,hroot⟩,a.2⟩
  let ref u := if h : reg u then reference ⟨u,h⟩ else fun _ => firstSourceFreePattern (0,0)
  let x (u : Fin (k+1) → RGTorusPattern T) :
      Fin (Fintype.card (FirstTreeInputSlot (words u))) → HexCoord :=
    if h : reg u then slot ⟨u,h⟩ else fun _ => 0
  let shift (a : A) : Fin (k+1) → Γ := if h : reg a.1 ∧ (0 : HexCoord ⧸ Γ) ∈ cells a.1
    then u₀ (pack a h.1 h.2) else fun _ => 0
  let refPlane (b : B) (v : Fin (k+1)) : TorusFirstTreesPlanarInput :=
    if h : b ∈ Set.range l then .inl (planarReference ((Equiv.ofInjective l hl).symm ⟨b,h⟩) v)
    else b.1 v
  have hrp (b : Y) (v : Fin (k+1)) : refPlane (l b) v = .inl (planarReference b v) := by
    let g := Equiv.ofInjective l hl
    have hm : l b ∈ Set.range l := ⟨b,rfl⟩
    rw [show refPlane (l b) v = _ from dite_eq_left hm]
    exact congrArg (fun a : Y => Sum.inl (planarReference a v)) (g.symm_apply_apply b)
  have hShift (a : X) : shift (j a) = u₀ a :=
    dite_eq_left ⟨a.1.val.property,a.1.property⟩
  refine ⟨ref,x,shift,refPlane,Set.range jt,Set.range lp,e,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu v
    rw [show ref u = _ from dite_eq_left hu]
    exact hproj ⟨u,hu⟩ v
  · rintro _ ⟨a,rfl⟩
    exact ⟨a.val.1.val.property,a.val.1.property⟩
  · rintro _ ⟨a,rfl⟩
    rw [show ref (jt a).1 = _ from dite_eq_left a.val.1.val.property,
      show x (jt a).1 = _ from dite_eq_left a.val.1.val.property]
    exact hslot a.val.1.val
  · rintro _ ⟨a,rfl⟩
    rw [show x (jt a).1 = _ from dite_eq_left a.val.1.val.property, hShift a.val]
    exact hNear a.val a.property
  · as_aux_lemma =>
      intro a
      obtain ⟨o,rfl⟩ := et.surjective a
      have he : (e (et o)).val = l (E o).val :=
        congrArg (fun b => l (E b).val) (et.symm_apply_apply o)
      have hPrincipal := (hE o).2
      dsimp only at hPrincipal
      have hP := (congrArg planar he).trans hPrincipal.symm
      refine (congrArg (fun q : ℂ => ‖torus (j o.val) - q‖) hP).le.trans ?_
      have hDiff := physicalT3_nativeUVShortRootedDifference_of_periodization D β hβ ξ hξ hT
        G hy S O cut r o.val.1.val (reference o.val.1.val) (hproj o.val.1.val)
        (hchart o.val.1.val) o.val.1.property hImage o.val.2 (slot o.val.1.val)
        (hslot o.val.1.val) (u₀ o.val)
      dsimp only at hDiff
      have hRoot : (0 : HexCoord ⧸ Γ) ∈ cells (j o.val).1 := o.val.1.property
      have hx' : x (j o.val).1 = slot o.val.1.val :=
        dite_eq_left o.val.1.val.property
      change ‖torus (j o.val) - _‖ ≤
        physicalT3NativeUVShortChangeMass D β ξ hT G S O cut r
          ⟨input (j o.val).1,(j o.val).2⟩ (x (j o.val).1) (shift (j o.val))
      rw [hx', hShift o.val]
      simpa only [torus, ite_eq_left hRoot] using hDiff
  · intro a ha hRoot hReg
    have hn : ¬ len (pack a hReg hRoot) < cutoff := by
      intro h
      exact ha ⟨⟨pack a hReg hRoot,h⟩,rfl⟩
    rw [show ref a.1 = _ from dite_eq_left hReg]
    exact (not_lt.mp hn).trans_eq (hLen (pack a hReg hRoot))
  · intro b v
    by_cases h : b ∈ Set.range l
    · obtain ⟨u,rfl⟩ := h
      rw [hrp]
      change (rgPlanarPatternEdges (planarReference u v)).card =
        (rgPlanarPatternEdges (u.1.val.val v)).card
      simpa only [rgPlanarPatternEdges_card] using hSize u v
    · rw [show refPlane b v = b.1 v from dite_eq_right h]
  · intro b hb
    by_cases hRoot : 0 ∈ physicalT3NativeUVPlanarCells b.1
    swap
    · exact Or.inl (ite_eq_right hRoot)
    by_cases hOrd : ∀ v, ∃ p : RGPlanarPattern, b.1 v = .inl p
    swap
    · obtain ⟨v,hv⟩ := not_forall.mp hOrd
      have hRight : (b.1 v).isRight := by
        cases hV : b.1 v with
        | inl p => exact (hv ⟨p,hV⟩).elim
        | inr r => simp
      exact Or.inl (by simp [planar, physicalT3NativeUVPlanarRootedRow,
        physicalT3_nativeUVPlanarRow_eq_zero_of_freeSource D β ξ cut.cutoff.weights line b.1 b.2 v hRight])
    rcases b with ⟨P,h⟩
    choose p hp using hOrd
    have hP : P = ordinary p := funext hp
    subst P
    by_cases hReg : ∀ v, (rgPlanarPatternSize (p v) : ℝ) < sizeCut
    swap
    · obtain ⟨v,hv⟩ := not_forall.mp hReg
      exact Or.inr (Or.inl ⟨v, by
        change sizeCut ≤ ((rgPlanarPatternEdges (p v)).card : ℝ)
        rwa [rgPlanarPatternEdges_card, ← not_lt]⟩)
    by_cases hEmb : Set.InjOn quotient (physicalT3NativeUVPlanarCells (ordinary p) : Set HexCoord)
    swap
    · exact Or.inr (Or.inr (Or.inl hEmb))
    let o : Y := ⟨⟨⟨p,hReg⟩,hRoot,hEmb⟩,h⟩
    have hn : ¬ lenPlane o < cutoff := by
      intro hs
      exact hb ⟨⟨o,hs⟩,rfl⟩
    refine Or.inr (Or.inr (Or.inr ?_))
    change cutoff ≤ (∑ v, vacuumInputConnectingLength (refPlane (l o) v)) + _
    simp_rw [hrp]
    exact not_lt.mp hn

end

end TiltedIsing.Impl.RG.Packet3

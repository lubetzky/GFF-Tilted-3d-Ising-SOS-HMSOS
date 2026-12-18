-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedPlacement

/-! # Fibrewise child labels at a retained-field pin -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Fixing the complete occurrence labels and ordered source colours
restricts the pinned placement equivalence to independent child fibres.
The only shared spatial constraint is the root center at zero. -/
@[expose] noncomputable def routeBFieldMatchingLabelledPlacementEquiv
    {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (labels : Fin N → Fin 4) (col : Fin m → Fin 3) :
    let X (v : Fin r) := {y :
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge) //
      (∀ i, (y.1.val i).1.1 = labels ((A.words v).get i)) ∧
        (∀ l, (y.2 l).2 = col l.val)}
    {w : {z : Fin N → JetLeg × Pt // (z ((A.words root).get (pivot root))).2 = 0} ×
        (Fin m → CoefficientRgEdge) //
      (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)} ≃
      ((v : Fin r) → X v) × {x : Fin r → Pt // x root = 0} := by
  intro X
  let E := routeBFieldPinnedPlacementEquiv A root pivot owner
  let P (w : {z : Fin N → JetLeg × Pt // (z ((A.words root).get (pivot root))).2 = 0} ×
      (Fin m → CoefficientRgEdge)) :=
    (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)
  let Q (y : ((v : Fin r) →
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge)) × {x : Fin r → Pt // x root = 0}) :=
    ∀ v, (∀ i, ((y.1 v).1.val i).1.1 = labels ((A.words v).get i)) ∧
      (∀ l, ((y.1 v).2 l).2 = col l.val)
  have hRestrict (y) : P (E.symm y) ↔ Q y := by
    obtain ⟨y,x⟩ := y
    obtain ⟨hField,hSource⟩ := routeBFieldPinnedPlacementEquiv_symm_word A root pivot owner y x
    change (∀ v i, (E.symm (y,x)).1.val ((A.words v).get i) =
      (((y v).1.val i).1, ((y v).1.val i).2 + x.val v)) at hField
    change (∀ l, (E.symm (y,x)).2 l =
      item5TranslateSource (x.val (owner l)) ((y (owner l)).2 ⟨l,rfl⟩)) at hSource
    constructor
    · intro ⟨hLabels,hColors⟩ v
      refine ⟨fun i => ?_, fun l => ?_⟩
      · simpa only [hField v i] using hLabels ((A.words v).get i)
      · obtain ⟨l,hl⟩ := l
        subst v
        simpa only [hSource, item5TranslateSource, item5SourceAt_direction] using hColors l
    · intro h
      refine ⟨fun l => ?_, fun l => ?_⟩
      · have h := (h (A.owner l)).1 (A.wordSlot l)
        simpa only [A.get_wordSlot] using
          (congrArg (fun z : JetLeg × Pt => z.1.1) (hField (A.owner l) (A.wordSlot l))).trans h
      · rw [hSource]
        exact (h (owner l)).2 ⟨l,rfl⟩
  let pack : {y // Q y} ≃ ((v : Fin r) → X v) × {x : Fin r → Pt // x root = 0} :=
    { toFun := fun y => (fun v => ⟨y.val.1 v,y.property v⟩, y.val.2)
      invFun := fun y => ⟨(fun v => (y.1 v).val,y.2), fun v => (y.1 v).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ((E.subtypeEquivOfSubtype' (p := P)).trans (Equiv.subtypeEquivRight hRestrict)).trans pack

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

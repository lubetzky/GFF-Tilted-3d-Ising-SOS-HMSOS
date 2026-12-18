-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibres

import Mathlib.Tactic

/-! # Spatial coordinates on the support of a sine Wick row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The two possible displaced sites are distinct. -/
theorem sineWickSite_zero_injective (a : Fin 2) :
    Function.Injective (sineWickSite (some a) 0) := by
  intro b c h
  cases b <;> cases c
  · rfl
  · exfalso
    fin_cases a
    · have h' := congrArg Prod.fst h
      norm_num [sineWickSite, sineAxis] at h'
    · have h' := congrArg Prod.snd h
      norm_num [sineWickSite, sineAxis] at h'
  · exfalso
    fin_cases a
    · have h' := congrArg Prod.fst h
      norm_num [sineWickSite, sineAxis] at h'
    · have h' := congrArg Prod.snd h
      norm_num [sineWickSite, sineAxis] at h'
  · rfl

/-- Adding the common center to a relative displacement restores its site. -/
theorem sineWickSite_add_center (a : Fin 2) (t : Pt) (b : Bool) :
    sineWickSite (some a) 0 b + t = sineWickSite (some a) t b := by
  cases b <;> simp [sineWickSite, sub_eq_add_neg, add_comm]

/-- With the pivot pinned at zero, only the moving relative site changes.
The original coefficient support is a product of the centered positions
and a binary choice. The leg labels at every position are preserved. -/
@[expose] noncomputable def sineRelativeSupportEquiv {m : ℕ}
    (fixed moving : Fin m) (hne : fixed ≠ moving) (a : Fin 2) :
    {y : {x : Fin m → JetLeg × Pt // (x fixed).2 = 0} //
      ∃ b : Bool, (y.val moving).2 = sineWickSite (some a) 0 b} ≃
    {y : {x : Fin m → JetLeg × Pt // (x fixed).2 = 0} // (y.val moving).2 = 0} × Bool := by
  let update (y : {x : Fin m → JetLeg × Pt // (x fixed).2 = 0}) (x : Pt) :
      {x : Fin m → JetLeg × Pt // (x fixed).2 = 0} :=
    ⟨Function.update y.val moving ((y.val moving).1, x), by
      rw [Function.update_of_ne hne]
      exact y.property⟩
  have hsite (y) (x) : ((update y x).val moving).2 = x := by simp [update]
  have hdouble (y) (x t) : update (update y x) t = update y t := by
    apply Subtype.ext
    funext k
    by_cases hk : k = moving
    · subst k
      simp [update]
    · simp [update, hk]
  have hself (y) : update y (y.val moving).2 = y := by
    apply Subtype.ext
    funext k
    by_cases hk : k = moving
    · subst k
      simp [update]
    · simp [update, hk]
  refine
    { toFun := fun y => (⟨update y.val 0, hsite _ _⟩, y.property.choose)
      invFun := fun z => ⟨update z.1.val (sineWickSite (some a) 0 z.2), ⟨z.2, hsite _ _⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro y
    apply Subtype.ext
    change update (update y.val 0) (sineWickSite (some a) 0 y.property.choose) = y.val
    rw [hdouble, ← y.property.choose_spec, hself]
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      change update (update z.1.val (sineWickSite (some a) 0 z.2)) 0 = z.1.val
      rw [hdouble]
      exact (congrArg (update z.1.val) z.1.property.symm).trans (hself _)
    · let hz : ∃ b : Bool,
          ((update z.1.val (sineWickSite (some a) 0 z.2)).val moving).2 =
            sineWickSite (some a) 0 b := ⟨z.2, hsite _ _⟩
      change hz.choose = z.2
      exact sineWickSite_zero_injective a (hz.choose_spec.symm.trans (hsite _ _))

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- Choose the pivot of a sine child at its fixed slot. Other children
keep the pivots of the ordinary spatial sum. -/
abbrev wickSinePivot (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (i : Fin (r + 1)) : Fin (d.words i).length :=
  (L i).elim (pivot i) WickSineLeaf.fixed

/-- The choice is a bit only on a sine child occurrence. -/
@[expose] def wickSineChoice {i : Fin (r + 1)} : Option (WickSineLeaf d i) → Type
  | none => Unit
  | some _ => Bool

instance wickSineChoiceFintype {i : Fin (r + 1)} (leaf : Option (WickSineLeaf d i)) :
    Fintype (wickSineChoice leaf) := by
  cases leaf
  · exact inferInstanceAs (Fintype Unit)
  · exact inferInstanceAs (Fintype Bool)

/-- The support of the original slope coefficient in one relative word.
An ordinary child keeps its full relative word. -/
@[expose] def wickSineRelativeSupport {i : Fin (r + 1)} (leaf : Option (WickSineLeaf d i))
    (y : Fin (d.words i).length → JetLeg × Pt) : Prop :=
  leaf.elim True (fun a => ∃ b : Bool, (y a.moving).2 = sineWickSite (some a.axis) 0 b)

/-- Centering a slope leaf collapses its moving relative position. -/
@[expose] def wickSineRelativeCenter {i : Fin (r + 1)} (leaf : Option (WickSineLeaf d i))
    (y : Fin (d.words i).length → JetLeg × Pt) : Prop :=
  leaf.elim True (fun a => (y a.moving).2 = 0)

/-- Center an individual child word and record the choice of its moved site. -/
@[expose] noncomputable def wickSineRelativeEquiv {i : Fin (r + 1)}
    (leaf : Option (WickSineLeaf d i)) (pivot : Fin (d.words i).length) :
    {y : {y : Fin (d.words i).length → JetLeg × Pt //
        (y (leaf.elim pivot WickSineLeaf.fixed)).2 = 0} //
      wickSineRelativeSupport leaf y.val} ≃
    {y : {y : Fin (d.words i).length → JetLeg × Pt //
        (y (leaf.elim pivot WickSineLeaf.fixed)).2 = 0} //
      wickSineRelativeCenter leaf y.val} × wickSineChoice leaf := by
  cases leaf with
  | none =>
    exact (Equiv.prodPUnit _).symm
  | some leaf =>
    exact sineRelativeSupportEquiv leaf.fixed leaf.moving leaf.fixed_ne_moving leaf.axis

/-- The support in complete spatial coordinates, after the exact
occurrence-to-relative-word reindexing. The anchors stay in the same
carrier and there is a separate signed choice for every slope child. -/
@[expose] noncomputable def wickSineSpatialSupportEquiv
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length) :
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    {z : {z : Fin (q + q + n) → JetLeg × Pt // (z ((d.words root).get (k root))).2 = 0} //
      ∀ i, wickSineRelativeSupport (L i) ((e z).1 i).val} ≃
    ((i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (k i)).2 = 0} //
      wickSineRelativeCenter (L i) y.val}) ×
      ((i : Fin (r + 1)) → wickSineChoice (L i)) × {x : Fin (r + 1) → Pt // x root = 0} := by
  intro k e
  let e₁ := e.subtypeEquiv
    (q := fun z => ∀ i, wickSineRelativeSupport (L i) (z.1 i).val)
    (fun _ => Iff.rfl)
  let e₂ : {z : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d k ×
        {x : Fin (r + 1) → Pt // x root = 0} //
        ∀ i, wickSineRelativeSupport (L i) (z.1 i).val} ≃
      {y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d k //
        ∀ i, wickSineRelativeSupport (L i) (y i).val} × {x : Fin (r + 1) → Pt // x root = 0} :=
    { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
      invFun := fun z => ⟨(z.1.val, z.2), z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₃ := Equiv.subtypePiEquivPi
    (β := fun i => {y : Fin (d.words i).length → JetLeg × Pt // (y (k i)).2 = 0})
    (p := fun i y => wickSineRelativeSupport (L i) y.val)
  let e₄ := Equiv.piCongrRight (fun i => wickSineRelativeEquiv (L i) (pivot i))
  let e₅ {A B : Fin (r + 1) → Type} : ((i : Fin (r + 1)) → A i × B i) ≃
      ((i : Fin (r + 1)) → A i) × ((i : Fin (r + 1)) → B i) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun z i => (z.1 i, z.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e₁.trans (e₂.trans ((Equiv.prodCongr (e₃.trans (e₄.trans e₅))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

end Row

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OuterConfinement

/-! # Copying and lifting an embedded modification

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. This is the underlying configuration equivalence, before
the history admissibility, footprint and witness tests are imposed. It applies
to each of the physical and transverse projections in `sosSmallLocality_chooseEta`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
namespace LocalCopy
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

variable {X Y : Type*} (π : X → Y) (f : Y → Bool) (S : Set X)

/-- Configurations obtained by changing the lifted reference only in the chosen
embedded patch (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def LiftedState := {σ : X → Bool // ∀ x, x ∉ S → σ x = f (π x)}

/-- Quotient configurations changed only on the projected patch. Periodicity
is encoded by using the quotient itself as the configuration domain. -/
def QuotientState := {σ : Y → Bool // ∀ y, y ∉ π '' S → σ y = f y}

/-- Copy a lifted modification to the quotient. The embedded-patch hypothesis
ensures that the selected representative has the prescribed value. -/
def copy (σ : LiftedState π f S) : QuotientState π f S :=
  ⟨fun y => if h : ∃ x ∈ S, π x = y then σ.1 (Classical.choose h) else f y, by
    intro y hy
    exact dif_neg (by simpa only [Set.mem_image] using hy)⟩

/-- Lift a quotient modification on one chosen sheet, keeping the planar
reference on every other cube (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def lift (σ : QuotientState π f S) : LiftedState π f S :=
  ⟨fun x => if x ∈ S then σ.1 (π x) else f (π x), by
    intro x hx
    exact if_neg hx⟩

theorem copy_on_patch (hπ : Set.InjOn π S) (σ : LiftedState π f S)
    {x : X} (hx : x ∈ S) : (copy π f S σ).1 (π x) = σ.1 x := by
  have hh : ∃ z ∈ S, π z = π x := ⟨x, hx, rfl⟩
  change (if h : ∃ z ∈ S, π z = π x then σ.1 (Classical.choose h)
    else f (π x)) = _
  rw [dif_pos hh]
  exact congrArg σ.1 (hπ (Classical.choose_spec hh).1 hx (Classical.choose_spec hh).2)

/-- An embedded patch gives inverse copying and lifting maps on the entire
configuration carriers, rather than just equality of their cardinalities. -/
def equiv (hπ : Set.InjOn π S) : LiftedState π f S ≃ QuotientState π f S where
  toFun := copy π f S
  invFun := lift π f S
  left_inv σ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact (if_pos hx).trans (copy_on_patch π f S hπ σ hx)
    · exact (if_neg hx).trans (σ.2 x hx).symm
  right_inv σ := by
    apply Subtype.ext
    funext y
    by_cases hh : ∃ x ∈ S, π x = y
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_pos hh]
      change (if Classical.choose hh ∈ S then σ.1 (π (Classical.choose hh))
        else f (π (Classical.choose hh))) = _
      rw [if_pos (Classical.choose_spec hh).1, (Classical.choose_spec hh).2]
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_neg hh]
      exact (σ.2 y (by simpa only [Set.mem_image] using hh)).symm

/-- The copied field agrees with the whole original field on any enlarged
patch whose projection is injective. This includes unchanged boundary columns,
and rules out an interaction with a different translated copy. -/
theorem copy_on_neighborhood {T : Set X} (hST : S ⊆ T)
    (hπ : Set.InjOn π T) (σ : LiftedState π f S) {x : X} (hx : x ∈ T) :
    (copy π f S σ).1 (π x) = σ.1 x := by
  by_cases hs : x ∈ S
  · exact copy_on_patch π f S (hπ.mono hST) σ hs
  · have hh : ¬ ∃ z ∈ S, π z = π x := by
      rintro ⟨z, hz, he⟩
      exact hs ((hπ (hST hz) hx he) ▸ hz)
    change (if h : ∃ z ∈ S, π z = π x then σ.1 (Classical.choose h)
      else f (π x)) = _
    exact (dif_neg hh).trans (σ.2 x hs).symm

/-- Any predicate of finitely or infinitely many values inside an embedded
neighborhood is preserved literally. In particular this applies to local spin
constraints and direction-labelled bond energies; no values off the chosen
neighborhood are assumed to agree. -/
theorem copy_preserves_test {T : Set X} (hST : S ⊆ T)
    (hπ : Set.InjOn π T) (σ : LiftedState π f S)
    (test : (T → Bool) → Prop) :
    test (fun x => (copy π f S σ).1 (π x)) ↔ test (fun x => σ.1 x) := by
  have he : (fun x : T => (copy π f S σ).1 (π x)) = fun x : T => σ.1 x := by
    funext x
    exact copy_on_neighborhood π f S hST hπ σ x.2
  rw [he]

/-- The disagreement support is exactly the image of the lifted disagreement
support. Copying neither inserts an empty defect nor loses a changed cube. -/
theorem copy_disagreement_support (hπ : Set.InjOn π S) (σ : LiftedState π f S) :
    {y | (copy π f S σ).1 y ≠ f y} = π '' {x | σ.1 x ≠ f (π x)} := by
  ext y
  constructor
  · intro hy
    have hm : y ∈ π '' S := by
      by_contra hn
      exact hy ((copy π f S σ).2 y hn)
    obtain ⟨x, hx, rfl⟩ := hm
    refine ⟨x, ?_, rfl⟩
    change (copy π f S σ).1 (π x) ≠ f (π x) at hy
    change σ.1 x ≠ f (π x)
    rwa [copy_on_patch π f S hπ σ hx] at hy
  · rintro ⟨x, hx, rfl⟩
    have hs : x ∈ S := by
      by_contra hn
      exact hx (σ.2 x hn)
    change (copy π f S σ).1 (π x) ≠ f (π x)
    rw [copy_on_patch π f S hπ σ hs]
    exact hx

/-- Copying and lifting remain inverse after imposing any predicate of the
configuration on the embedded neighborhood. This is the restriction operation
needed for locally specified admissibility and coefficient carrier tests. -/
def restrictedEquiv {T : Set X} (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (test : (T → Bool) → Prop) :
    {σ : LiftedState π f S // test (fun x : T => σ.1 x)} ≃
      {σ : QuotientState π f S // test (fun x : T => σ.1 (π x))} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv
    (fun σ => (copy_preserves_test π f S hST hπ σ test).symm)

/-- Reindexing a nonnegative local weight along the explicit copying
equivalence preserves the whole sum. ENNReal sums need no separate
summability premise, and no multiplicity of encodings is introduced. -/
theorem restricted_weight_sum {T : Set X} (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (test : (T → Bool) → Prop) (weight : (T → Bool) → ENNReal) :
    (∑' σ : {σ : LiftedState π f S // test (fun x : T => σ.1 x)},
      weight (fun x : T => σ.1.1 x)) =
    ∑' σ : {σ : QuotientState π f S // test (fun x : T => σ.1 (π x))},
      weight (fun x : T => σ.1.1 (π x)) := by
  rw [← (restrictedEquiv π f S hST hπ test).tsum_eq]
  apply tsum_congr
  intro σ
  apply congrArg weight
  funext x
  exact (copy_on_neighborhood π f S hST hπ σ.1 x.2).symm

end
end LocalCopy
end TiltedIsing.Impl.Sos
end

/-!
## Continuation helpers

Lean statement, verbatim:

```lean
theorem copy_on_neighborhood {T : Set X} (hST : S ⊆ T)
    (hπ : Set.InjOn π T) (σ : LiftedState π f S) {x : X} (hx : x ∈ T) :
    (copy π f S σ).1 (π x) = σ.1 x
```

Lean statement, verbatim:

```lean
theorem copy_preserves_test {T : Set X} (hST : S ⊆ T)
    (hπ : Set.InjOn π T) (σ : LiftedState π f S)
    (test : (T → Bool) → Prop) :
    test (fun x => (copy π f S σ).1 (π x)) ↔ test (fun x => σ.1 x)
```

Lean statement, verbatim:

```lean
theorem copy_disagreement_support (hπ : Set.InjOn π S) (σ : LiftedState π f S) :
    {y | (copy π f S σ).1 y ≠ f y} = π '' {x | σ.1 x ≠ f (π x)}
```

Lean statement, verbatim:

```lean
theorem restricted_weight_sum {T : Set X} (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (test : (T → Bool) → Prop) (weight : (T → Bool) → ENNReal) :
    (∑' σ : {σ : LiftedState π f S // test (fun x : T => σ.1 x)},
      weight (fun x : T => σ.1.1 x)) =
    ∑' σ : {σ : QuotientState π f S // test (fun x : T => σ.1 (π x))},
      weight (fun x : T => σ.1.1 (π x))
```

* Underlying copying/lifting, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `equiv` is an explicit equivalence between fields equal to the reference off `S` and quotient fields equal to the quotient reference off `π '' S`.
* Embedded neighborhoods, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `hST` and `hπ` ensure that the whole neighborhood has one-sheet values, including boundary columns.
* Local constraints, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `copy_preserves_test` preserves any predicate on all neighborhood values. `restrictedEquiv` restricts the explicit equivalence to that predicate.
* Exact support: `copy_disagreement_support` identifies the entire changed-cube set with its projected image, rather than a containment.
* Summation, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `restricted_weight_sum` reindexes the exact ENNReal sum with an arbitrary neighborhood weight and needs no summability premise.
* Scope: these are configuration-level helpers. Identifying actual history admissibility, support components, carried footprints and witness tests with these restrictions remains separate work; the `#lift-bijection` node is not claimed.

-/

/-!
## Explicit equivalence definitions

```lean
def equiv (hπ : Set.InjOn π S) : LiftedState π f S ≃ QuotientState π f S where
  toFun := copy π f S
  invFun := lift π f S
  left_inv σ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact (if_pos hx).trans (copy_on_patch π f S hπ σ hx)
    · exact (if_neg hx).trans (σ.2 x hx).symm
  right_inv σ := by
    apply Subtype.ext
    funext y
    by_cases hh : ∃ x ∈ S, π x = y
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_pos hh]
      change (if Classical.choose hh ∈ S then σ.1 (π (Classical.choose hh))
        else f (π (Classical.choose hh))) = _
      rw [if_pos (Classical.choose_spec hh).1, (Classical.choose_spec hh).2]
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_neg hh]
      exact (σ.2 y (by simpa only [Set.mem_image] using hh)).symm
```

```lean
def restrictedEquiv {T : Set X} (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (test : (T → Bool) → Prop) :
    {σ : LiftedState π f S // test (fun x : T => σ.1 x)} ≃
      {σ : QuotientState π f S // test (fun x : T => σ.1 (π x))} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv
    (fun σ => (copy_preserves_test π f S hST hπ σ test).symm)
```

These are the transparent maps used in the corresponding statements.
-/

/-!
## Explicit equivalence definitions

```lean
def equiv (hπ : Set.InjOn π S) : LiftedState π f S ≃ QuotientState π f S where
  toFun := copy π f S
  invFun := lift π f S
  left_inv σ := by
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ S
    · exact (if_pos hx).trans (copy_on_patch π f S hπ σ hx)
    · exact (if_neg hx).trans (σ.2 x hx).symm
  right_inv σ := by
    apply Subtype.ext
    funext y
    by_cases hh : ∃ x ∈ S, π x = y
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_pos hh]
      change (if Classical.choose hh ∈ S then σ.1 (π (Classical.choose hh))
        else f (π (Classical.choose hh))) = _
      rw [if_pos (Classical.choose_spec hh).1, (Classical.choose_spec hh).2]
    · change (if h : ∃ x ∈ S, π x = y then
        (lift π f S σ).1 (Classical.choose h) else f y) = σ.1 y
      rw [dif_neg hh]
      exact (σ.2 y (by simpa only [Set.mem_image] using hh)).symm
```

```lean
def restrictedEquiv {T : Set X} (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (test : (T → Bool) → Prop) :
    {σ : LiftedState π f S // test (fun x : T => σ.1 x)} ≃
      {σ : QuotientState π f S // test (fun x : T => σ.1 (π x))} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv
    (fun σ => (copy_preserves_test π f S hST hπ σ test).symm)
```

These are the transparent maps used in the corresponding statements.
-/

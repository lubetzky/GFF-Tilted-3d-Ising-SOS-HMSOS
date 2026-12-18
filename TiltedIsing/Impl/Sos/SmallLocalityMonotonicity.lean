-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityCopy

/-! # Monotonicity under embedded copying

The remaining coordinate monotonicities in the proof of Lemma 4.13 [`lem:sos-small-locality`] are genuine
constraints on the copied field. They are preserved on the whole carrier,
including bonds crossing the boundary of the modified patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.LocalCopy
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Periodic copying preserves a directional monotonicity. Injection on a
neighborhood containing both boundary bonds prevents interaction between
different translated copies of the modification. -/
theorem copy_direction_antitone (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (δ : X)
    (hT : ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ y, f (y + π δ) ≤ f y) (σ : LiftedState π f S)
    (hσ : ∀ x, σ.1 (x + δ) ≤ σ.1 x) :
    ∀ y, (copy π f S σ).1 (y + π δ) ≤ (copy π f S σ).1 y := by
  intro y
  by_cases hy : y ∈ π '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [← map_add]
    rw [copy_on_neighborhood π f S hST hπ σ (hT x hx).1,
      copy_on_patch π f S (hπ.mono hST) σ hx]
    exact hσ x
  · by_cases hy' : y + π δ ∈ π '' S
    · obtain ⟨x, hx, he⟩ := hy'
      have hp : π (x - δ) = y := by rw [map_sub, he]; abel
      have hb : π x = π (x - δ) + π δ := by rw [hp, he]
      rw [← he, ← hp, copy_on_patch π f S (hπ.mono hST) σ hx,
        copy_on_neighborhood π f S hST hπ σ (hT x hx).2]
      simpa only [sub_add_cancel] using hσ (x - δ)
    · rw [(copy π f S σ).2 _ hy', (copy π f S σ).2 _ hy]
      exact hf y

/-- On an embedded neighborhood the lifted quotient state retains every value
of the original quotient state, including unchanged boundary values. -/
theorem lift_on_neighborhood (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (σ : QuotientState π f S) {x : X} (hx : x ∈ T) :
    (lift π f S σ).1 x = σ.1 (π x) := by
  have hh := copy_on_neighborhood π f S hST hπ (lift π f S σ) hx
  have he : copy π f S (lift π f S σ) = σ :=
    (equiv π f S (hπ.mono hST)).apply_symm_apply σ
  rw [he] at hh
  exact hh.symm

/-- Lifting also preserves directional monotonicity. The unmodified bonds use
the reference inequality; every boundary bond lies in the embedded neighborhood. -/
theorem lift_direction_antitone (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (δ : X)
    (hT : ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ y, f (y + π δ) ≤ f y) (σ : QuotientState π f S)
    (hσ : ∀ y, σ.1 (y + π δ) ≤ σ.1 y) :
    ∀ x, (lift π f S σ).1 (x + δ) ≤ (lift π f S σ).1 x := by
  intro x
  by_cases hx : x ∈ S
  · rw [lift_on_neighborhood π f S T hST hπ σ (hT x hx).1,
      lift_on_neighborhood π f S T hST hπ σ (hST hx), map_add]
    exact hσ (π x)
  · by_cases hx' : x + δ ∈ S
    · have hxp : x ∈ T := by simpa only [add_sub_cancel_right] using (hT (x + δ) hx').2
      rw [lift_on_neighborhood π f S T hST hπ σ (hST hx'),
        lift_on_neighborhood π f S T hST hπ σ hxp, map_add]
      exact hσ (π x)
    · change (if x + δ ∈ S then σ.1 (π (x + δ)) else f (π (x + δ))) ≤
        (if x ∈ S then σ.1 (π x) else f (π x))
      rw [if_neg hx', if_neg hx, map_add]
      exact hf (π x)

/-- The explicit copying equivalence retains any collection of coordinate
monotonicities simultaneously. Directions are kept as directions, even when
their quotient images coincide. -/
def antitoneEquiv (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (Δ : Set X)
    (hT : ∀ δ ∈ Δ, ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ δ ∈ Δ, ∀ y, f (y + π δ) ≤ f y) :
    {σ : LiftedState π f S // ∀ δ ∈ Δ, ∀ x, σ.1 (x + δ) ≤ σ.1 x} ≃
    {σ : QuotientState π f S // ∀ δ ∈ Δ, ∀ y, σ.1 (y + π δ) ≤ σ.1 y} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv (fun σ => by
    constructor
    · intro h δ hd
      exact copy_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd) σ (h δ hd)
    · intro h δ hd
      have hh := lift_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd)
        (copy π f S σ) (h δ hd)
      have he : lift π f S (copy π f S σ) = σ :=
        (equiv π f S (hπ.mono hST)).symm_apply_apply σ
      rwa [he] at hh)

end
end TiltedIsing.Impl.Sos.LocalCopy
end

/-!
## Continuation helpers

Lean statement, verbatim:

```lean
theorem copy_direction_antitone (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (δ : X)
    (hT : ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ y, f (y + π δ) ≤ f y) (σ : LiftedState π f S)
    (hσ : ∀ x, σ.1 (x + δ) ≤ σ.1 x) :
    ∀ y, (copy π f S σ).1 (y + π δ) ≤ (copy π f S σ).1 y
```

Lean statement, verbatim:

```lean
theorem lift_on_neighborhood (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T)
    (σ : QuotientState π f S) {x : X} (hx : x ∈ T) :
    (lift π f S σ).1 x = σ.1 (π x)
```

Lean statement, verbatim:

```lean
theorem lift_direction_antitone (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (δ : X)
    (hT : ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ y, f (y + π δ) ≤ f y) (σ : QuotientState π f S)
    (hσ : ∀ y, σ.1 (y + π δ) ≤ σ.1 y) :
    ∀ x, (lift π f S σ).1 (x + δ) ≤ (lift π f S σ).1 x
```

* Remaining coordinate monotonicity, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `δ` is a direction and the displayed inequalities express the source order on Bool spins on every bond in that direction.
* Boundary columns: `hT` includes both neighbors of every modified cube, and `hπ` prevents interaction between translated patch copies.
* Unchanged region: `hf` is monotonicity of the reference, and `LiftedState`/`QuotientState` fix every value outside the modified patch.
* Two directions of the correspondence: copying preserves monotonicity on the whole quotient; lifting preserves it on the whole cover, including all boundary-crossing bonds.
* Multiple monotonicities: `antitoneEquiv` is the explicit equivalence retaining every direction in `Δ` simultaneously. Coincident quotient images of directions do not erase direction information.
* Scope: configuration-level helpers for `#lift-bijection`, not the full history correspondence or coefficient agreement.

-/

/-!
## Explicit equivalence definitions

```lean
def antitoneEquiv (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (Δ : Set X)
    (hT : ∀ δ ∈ Δ, ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ δ ∈ Δ, ∀ y, f (y + π δ) ≤ f y) :
    {σ : LiftedState π f S // ∀ δ ∈ Δ, ∀ x, σ.1 (x + δ) ≤ σ.1 x} ≃
    {σ : QuotientState π f S // ∀ δ ∈ Δ, ∀ y, σ.1 (y + π δ) ≤ σ.1 y} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv (fun σ => by
    constructor
    · intro h δ hd
      exact copy_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd) σ (h δ hd)
    · intro h δ hd
      have hh := lift_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd)
        (copy π f S σ) (h δ hd)
      have he : lift π f S (copy π f S σ) = σ :=
        (equiv π f S (hπ.mono hST)).symm_apply_apply σ
      rwa [he] at hh)
```

These are the transparent maps used in the corresponding statements.
-/

/-!
## Explicit equivalence definitions

```lean
def antitoneEquiv (π : X →+ Y) (f : Y → Bool)
    (S T : Set X) (hST : S ⊆ T) (hπ : Set.InjOn π T) (Δ : Set X)
    (hT : ∀ δ ∈ Δ, ∀ x ∈ S, x + δ ∈ T ∧ x - δ ∈ T)
    (hf : ∀ δ ∈ Δ, ∀ y, f (y + π δ) ≤ f y) :
    {σ : LiftedState π f S // ∀ δ ∈ Δ, ∀ x, σ.1 (x + δ) ≤ σ.1 x} ≃
    {σ : QuotientState π f S // ∀ δ ∈ Δ, ∀ y, σ.1 (y + π δ) ≤ σ.1 y} :=
  (equiv π f S (hπ.mono hST)).subtypeEquiv (fun σ => by
    constructor
    · intro h δ hd
      exact copy_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd) σ (h δ hd)
    · intro h δ hd
      have hh := lift_direction_antitone π f S T hST hπ δ (hT δ hd) (hf δ hd)
        (copy π f S σ) (h δ hd)
      have he : lift π f S (copy π f S σ) = σ :=
        (equiv π f S (hπ.mono hST)).symm_apply_apply σ
      rwa [he] at hh)
```

These are the transparent maps used in the corresponding statements.
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslationFamily

/-! # Inverse translation on actual intrinsic histories

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Translation has inverse on
both complete spin fields, hence on both canonical unordered families.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Reference proofs introduce no additional equality data. -/
theorem planarHistory_reference_eq_of_spin_eq (φ ψ : PlanarFootprintReference)
    (he : φ.spin = ψ.spin) : φ = ψ := by
  cases φ
  cases ψ
  dsimp only at he
  cases he
  rfl

/-- Opposite physical translations recover the same planar reference. -/
theorem planarHistory_referenceShift_inverse (v : Cube) (φ : PlanarFootprintReference) :
    planarHistory_referenceShift (-v) (planarHistory_referenceShift v φ) = φ := by
  apply planarHistory_reference_eq_of_spin_eq
  funext c
  change φ.spin (c + -v + v) = φ.spin c
  simp

/-- Identify equal references in the complete intrinsic history carrier. -/
def planarHistory_castReference {φ ψ : PlanarFootprintReference} (he : φ = ψ)
    (h : SosFinitePlanarHistory φ) : SosFinitePlanarHistory ψ := he ▸ h

theorem planarHistory_castReference_states {φ ψ : PlanarFootprintReference} (he : φ = ψ)
    (h : SosFinitePlanarHistory φ) :
    (planarHistory_castReference he h).intermediate.1 = h.intermediate.1 ∧
      (planarHistory_castReference he h).finalState.1 = h.finalState.1 := by
  cases he
  exact ⟨rfl, rfl⟩

/-- Physical translation acts bijectively on the whole intrinsic history
carrier, with both full configurations and actual defect families retained. -/
def planarHistory_translationEquiv (v : Cube) (φ : PlanarFootprintReference) :
    SosFinitePlanarHistory φ ≃ SosFinitePlanarHistory (planarHistory_referenceShift v φ) where
  toFun h := h.shift v
  invFun h := planarHistory_castReference (planarHistory_referenceShift_inverse v φ) (h.shift (-v))
  left_inv h := by
    apply planarHistory_eq_of_states
    · rw [(planarHistory_castReference_states _ _).1]
      funext c
      change h.intermediate.1 (c + -v + v) = h.intermediate.1 c
      simp
    · rw [(planarHistory_castReference_states _ _).2]
      funext c
      change h.finalState.1 (c + -v + v) = h.finalState.1 c
      simp
  right_inv h := by
    apply planarHistory_eq_of_states
    · change sosLocalitySpinShift v
        (planarHistory_castReference (planarHistory_referenceShift_inverse v φ) (h.shift (-v))).intermediate.1 =
          h.intermediate.1
      rw [(planarHistory_castReference_states _ _).1]
      funext c
      change h.intermediate.1 (c + v + -v) = h.intermediate.1 c
      simp
    · change sosLocalitySpinShift v
        (planarHistory_castReference (planarHistory_referenceShift_inverse v φ) (h.shift (-v))).finalState.1 =
          h.finalState.1
      rw [(planarHistory_castReference_states _ _).2]
      funext c
      change h.finalState.1 (c + v + -v) = h.finalState.1 c
      simp

/-- Each physical stage energy is preserved by the translation equivalence. -/
theorem planarHistory_translationEquiv_excess (v : Cube) (φ : PlanarFootprintReference)
    (h : SosFinitePlanarHistory φ) :
    (planarHistory_translationEquiv v φ h).excess1 = h.excess1 ∧
    (planarHistory_translationEquiv v φ h).excess2 = h.excess2 ∧
    (planarHistory_translationEquiv v φ h).excess = h.excess := h.shift_excess v

end
end TiltedIsing.Impl.Sos
end

/-!
## Physical translation

Statements are verbatim in the declared namespace and section variables.

* `v` is any physical cube translation; `i` retains the actual sorting axis.
* `τ`, `hτ` provide exactly the sorting ends needed by the source Tetris
 translation lemma; no periodicity or chosen finite slab is assumed.
* `F`, `hF`, `hp` are the actual unordered finite family, its separation,
 and both clauses of its full patch equation. Their translated versions
 preserve those exact constraints on every sorting fiber.
* `φ`, `h` range over all actual ended planar references and intrinsic
 finite histories. The translated intermediate is the inner reference.
* `Equiv` supplies actual inverse operations on both full spin fields and
 both canonical unordered families. Reference proof casts carry no labels.
* The three energy conclusions preserve each actual stage and its total
 physical Boltzmann weight. No coefficient-test covariance is claimed by
 these carrier/energy lemmas alone.

### `planarHistory_reference_eq_of_spin_eq`

```lean
theorem planarHistory_reference_eq_of_spin_eq (φ ψ : PlanarFootprintReference)
 (he: φ.spin = ψ.spin): φ = ψ
```

### `planarHistory_referenceShift_inverse`

```lean
theorem planarHistory_referenceShift_inverse (v: Cube) (φ : PlanarFootprintReference):
 planarHistory_referenceShift (-v) (planarHistory_referenceShift v φ) = φ
```

### `planarHistory_castReference`

```lean
def planarHistory_castReference {φ ψ : PlanarFootprintReference} (he: φ = ψ)
 (h: SosFinitePlanarHistory φ): SosFinitePlanarHistory ψ
```

### `planarHistory_castReference_states`

```lean
theorem planarHistory_castReference_states {φ ψ : PlanarFootprintReference} (he: φ = ψ)
 (h: SosFinitePlanarHistory φ):
 (planarHistory_castReference he h).intermediate.1 = h.intermediate.1 ∧
 (planarHistory_castReference he h).finalState.1 = h.finalState.1
```

### `planarHistory_translationEquiv`

```lean
def planarHistory_translationEquiv (v: Cube) (φ : PlanarFootprintReference):
 SosFinitePlanarHistory φ ≃ SosFinitePlanarHistory (planarHistory_referenceShift v φ)
```

### `planarHistory_translationEquiv_excess`

```lean
theorem planarHistory_translationEquiv_excess (v: Cube) (φ : PlanarFootprintReference)
 (h: SosFinitePlanarHistory φ):
 (planarHistory_translationEquiv v φ h).excess1 = h.excess1 ∧
 (planarHistory_translationEquiv v φ h).excess2 = h.excess2 ∧
 (planarHistory_translationEquiv v φ h).excess = h.excess
```

-/

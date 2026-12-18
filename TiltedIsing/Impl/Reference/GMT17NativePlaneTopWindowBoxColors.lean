-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowPlacementSum
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowWordExpansion
import Mathlib.Tactic

/-! # Removing the prescribed output colors from a boxed placement -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- On one fixed external embedding, the required output colors
uniquely extend each independent fast color choice. -/
noncomputable def planeTopColorsOnComplement {α : Type*} {k : ℕ}
    (e : Fin k ↪ α) (c : Fin k → Fin 4) :
    {f : α → Fin 4 // ∀ i, f (e i) = c i} ≃ ({b : α // b ∉ Set.range e} → Fin 4) where
  toFun f b := f.val b.val
  invFun f :=
    ⟨fun b => if h : b ∈ Set.range e then c (Classical.choose h) else f ⟨b,h⟩, fun j => by
      have h : e j ∈ Set.range e := Set.mem_range_self j
      change (if h : e j ∈ Set.range e then c (Classical.choose h) else f ⟨e j,h⟩) = c j
      rw [dite_eq_left h, e.injective (Classical.choose_spec h)]⟩
  left_inv f := by
    apply Subtype.ext
    funext b
    by_cases h : b ∈ Set.range e
    · change (if hb : b ∈ Set.range e then c (Classical.choose hb) else _) = f.val b
      rw [dite_eq_left h, ← f.property (Classical.choose h), Classical.choose_spec h]
    · exact dite_eq_right h
  right_inv f := by
    funext b
    exact dite_eq_right b.property

/-- The finite sum of complete colors whose retained colors match the
probe equals the sum over independent fast colors. -/
theorem planeTopColorSum_eq_fastColors {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (e : Fin k ↪ α) (c : Fin k → Fin 4) (F : (α → Fin 4) → ℂ) :
    (∑ f : α → Fin 4, if ∀ i, f (e i) = c i then F f else 0) =
      ∑ z : {b : α // b ∉ Set.range e} → Fin 4,
        F ((planeTopColorsOnComplement e c).symm z).val := by
  let S : Finset (α → Fin 4) := Finset.univ.filter (fun f => ∀ i, f (e i) = c i)
  rw [← Finset.sum_filter]
  change (∑ f ∈ S, F f) = _
  rw [Finset.sum_subtype (p := fun f => ∀ i, f (e i) = c i) S (by simp [S]) F]
  exact Fintype.sum_equiv (planeTopColorsOnComplement e c) _ _ (fun f => by simp)

end TiltedIsing.Impl.Reference.GMT17Native

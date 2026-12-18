-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepFinitePrimitiveData
import Mathlib.Tactic

/-! # Canonical datum occurrence geometry

Complete input lengths, retained counts, and actual pivots.
All choices below concern occurrences, including coincident physical legs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The external degree is exactly the sum of retained input degrees. -/
theorem JetKernelOneStepColorDatum.external_eq {r : ℕ}
    (d : JetKernelOneStepColorDatum r) : d.external = ∑ i, d.retained i :=
  jetKernelOneStepInputRole_external_count _ _

/-- The canonical pivot is an actual first occurrence of each complete input. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.pivot {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) : Fin (d.family.words i).length :=
  ⟨0, by rw [d.length]; omega⟩

/-- A retained occurrence belongs to a unique complete input word. -/
theorem JetKernelOneStepColorDatum.retained_pivot_exists {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (pin : Fin d.external) :
    ∃ root : Fin r, ∃ pivot : (i : Fin r) → Fin (d.family.words i).length,
      (d.family.words root).get (pivot root) = Fin.natAdd (d.pairs + d.pairs) pin := by
  let j := Fin.natAdd (d.pairs + d.pairs) pin
  let root := d.family.owner j
  refine ⟨root, Function.update d.pivot root (d.family.wordSlot j), ?_⟩
  simp only [Function.update_self]
  exact d.family.get_wordSlot j

/-- In the original complete input coordinates, being external means
exactly membership in the retained occurrence subset. -/
theorem JetKernelOneStepColorDatum.original_external_iff {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (z : JetKernelOneStepInputSlots
      (fun i => d.degree i + 2)) :
    jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
      (jetKernelOneStepInputEnum _ z) = .external ↔ z.2 ∈ (d.selection z.1).val := by
  unfold jetKernelOneStepInputRole
  rw [Equiv.symm_apply_apply]
  dsimp only
  split_ifs <;> simp_all

set_option backward.isDefEq.respectTransparency false in
/-- The contracted complement has exactly the unused complete degree
at each input; this is the capacity needed by the abstract tree count. -/
theorem JetKernelOneStepColorDatum.capacity {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) :
    Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = i} =
        d.degree i + 2 - d.retained i := by
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let en := firstTreeBalancedRoleEnum role d.balanced
  let F := fun j => if ((jetKernelOneStepInputEnum (fun i => d.degree i + 2)).symm j).1 = i then
    (if role j ≠ .external then 1 else 0 : ℕ) else 0
  have hb (j : Fin d.pairs) : role (en (Fin.castAdd d.external (Fin.castAdd d.pairs j))) =
      .fastBlack := firstTreeBalancedRoleEnum_black _ _ j
  have hw (j : Fin d.pairs) : role (en (Fin.castAdd d.external (Fin.natAdd d.pairs j))) =
      .fastWhite := firstTreeBalancedRoleEnum_white _ _ j
  have he (j : Fin d.external) : role (en (Fin.natAdd (d.pairs + d.pairs) j)) =
      .external := firstTreeBalancedRoleEnum_external _ _ j
  have hh : (∑ j, F (en j)) =
      Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = i} := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [F]
    dsimp only [en]
    simp only [firstTreeBalancedRoleEnum_black, firstTreeBalancedRoleEnum_white,
      firstTreeBalancedRoleEnum_external, ne_eq, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, ite_true, ite_false, ite_self, Finset.sum_const_zero, add_zero]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex,
      Sum.elim_inl, Sum.elim_inr]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
    · apply Finset.sum_congr rfl
      intro j _
      congr 1
  rw [← hh, en.sum_comp F]
  rw [← (jetKernelOneStepInputEnum (fun i => d.degree i + 2)).sum_comp F]
  simp only [F, Equiv.symm_apply_apply, Fintype.sum_sigma]
  have hrole (k : Fin (d.degree i + 2)) :
      (if role (jetKernelOneStepInputEnum _ ⟨i,k⟩) ≠ .external then 1 else 0 : ℕ) =
        if k ∉ (d.selection i).val then 1 else 0 := by
    simp only [role, ne_eq, d.original_external_iff]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    simp_rw [hrole]
    rw [Finset.sum_boole]
    change (Finset.univ.filter (fun x : Fin (d.degree i + 2) =>
      x ∉ (d.selection i).val)).card = _
    have hset : (Finset.univ.filter (fun x : Fin (d.degree i + 2) =>
        x ∉ (d.selection i).val)) = (d.selection i).valᶜ := by ext x; simp
    rw [hset, Finset.card_compl, Fintype.card_fin, (d.selection i).property]
  · intro b _ hbi
    simp [hbi]
  · simp

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepColorDatum.external_eq`

```lean
theorem JetKernelOneStepColorDatum.external_eq {r: ℕ}
 (d: JetKernelOneStepColorDatum r): d.external = ∑ i, d.retained i :=
 jetKernelOneStepInputRole_external_count _ _

/-- The canonical pivot is an actual first occurrence of each complete input. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.pivot {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (i: Fin r): Fin (d.family.words i).length :=
 ⟨0, by rw [d.length]; omega⟩

/-- A retained occurrence belongs to a unique complete input word. -/
theorem JetKernelOneStepColorDatum.retained_pivot_exists {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (pin: Fin d.external):
 ∃ root: Fin r, ∃ pivot: (i: Fin r) → Fin (d.family.words i).length,
 (d.family.words root).get (pivot root) = Fin.natAdd (d.pairs + d.pairs) pin
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.retained_pivot_exists`

```lean
theorem JetKernelOneStepColorDatum.retained_pivot_exists {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (pin: Fin d.external):
 ∃ root: Fin r, ∃ pivot: (i: Fin r) → Fin (d.family.words i).length,
 (d.family.words root).get (pivot root) = Fin.natAdd (d.pairs + d.pairs) pin
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.original_external_iff`

```lean
theorem JetKernelOneStepColorDatum.original_external_iff {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (z: JetKernelOneStepInputSlots
 (fun i => d.degree i + 2)):
 jetKernelOneStepInputRole d.selection
 (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
 (jetKernelOneStepInputEnum _ z) = .external ↔ z.2 ∈ (d.selection z.1).val
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.

### `JetKernelOneStepColorDatum.capacity`

```lean
theorem JetKernelOneStepColorDatum.capacity {r: ℕ}
 (d: JetKernelOneStepColorDatum r) (i: Fin r):
 Nat.card {j: Fin d.pairs ⊕ Fin d.pairs //
 Sum.elim d.family.blackVertex d.family.whiteVertex j = i} =
 d.degree i + 2 - d.retained i
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/

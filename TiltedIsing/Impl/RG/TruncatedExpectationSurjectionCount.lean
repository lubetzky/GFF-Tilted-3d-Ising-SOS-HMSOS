-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOrderedPartitions
import Mathlib.Tactic

/-! # The finite surjection recurrence behind cumulant cancellation

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Adding one vertex either fills an already occupied block
or creates its own block. This is the finite counting step needed to
identify the collected ordered-partition coefficients with Möbius inversion.
-/

public section

open Classical

namespace TiltedIsing.Impl.RG

/-- The actual finite carrier of ordered nonempty blocks. -/
abbrev GaussianSurjections (A B : Type*) := {f : A → B // Function.Surjective f}

/-- Adjoin one vertex to a surjection. Its block either already contains
an old vertex, or is excluded from the old surjection's codomain. -/
@[expose] noncomputable def gaussianSurjectionStepMap {A B : Type*} :
    (Σ b : B, GaussianSurjections A B ⊕ GaussianSurjections A {c : B // c ≠ b}) →
      GaussianSurjections (Option A) B
  | ⟨b, Sum.inl g⟩ => ⟨fun x => x.elim b g.val, by
      intro c
      obtain ⟨a, ha⟩ := g.property c
      exact ⟨some a, ha⟩⟩
  | ⟨b, Sum.inr g⟩ => ⟨fun x => x.elim b (fun a => (g.val a).val), by
      intro c
      by_cases hc : c = b
      · exact ⟨none, hc.symm⟩
      · obtain ⟨a, ha⟩ := g.property ⟨c, hc⟩
        exact ⟨some a, congrArg Subtype.val ha⟩⟩

/-- The step construction neither duplicates nor loses ordered partitions. -/
theorem gaussianSurjectionStepMap_bijective {A B : Type*} :
    Function.Bijective (gaussianSurjectionStepMap (A := A) (B := B)) := by
  constructor
  · rintro ⟨b, g⟩ ⟨c, h⟩ he
    have hbc : b = c := by
      have hx := congrArg (fun f : GaussianSurjections (Option A) B => f.val none) he
      cases g <;> cases h <;> exact hx
    subst c
    have he' : ∀ a, (gaussianSurjectionStepMap ⟨b, g⟩).val (some a) =
        (gaussianSurjectionStepMap ⟨b, h⟩).val (some a) :=
      fun a => congrArg (fun f : GaussianSurjections (Option A) B => f.val (some a)) he
    cases g with
    | inl g =>
      cases h with
      | inl h =>
        have hgh : g = h := Subtype.ext (funext he')
        subst h
        rfl
      | inr h =>
        obtain ⟨a, ha⟩ := g.property b
        exact False.elim ((h.val a).property ((he' a).symm.trans ha))
    | inr g =>
      cases h with
      | inl h =>
        obtain ⟨a, ha⟩ := h.property b
        exact False.elim ((g.val a).property ((he' a).trans ha))
      | inr h =>
        have hgh : g = h := Subtype.ext (funext (fun a => Subtype.ext (he' a)))
        subst h
        rfl
  · intro f
    let b := f.val none
    let g : A → B := fun a => f.val (some a)
    by_cases hg : Function.Surjective g
    · refine ⟨⟨b, Sum.inl ⟨g, hg⟩⟩, ?_⟩
      apply Subtype.ext
      funext x
      cases x <;> rfl
    · have hne : ∀ a, g a ≠ b := by
        intro a ha
        apply hg
        intro c
        obtain ⟨x, hx⟩ := f.property c
        cases x with
        | none => exact ⟨a, ha.trans hx⟩
        | some x => exact ⟨x, hx⟩
      let g' : A → {c : B // c ≠ b} := fun a => ⟨g a, hne a⟩
      have hg' : Function.Surjective g' := by
        intro c
        obtain ⟨x, hx⟩ := f.property c.val
        cases x with
        | none => exact False.elim (c.property hx.symm)
        | some a => exact ⟨a, Subtype.ext hx⟩
      refine ⟨⟨b, Sum.inr ⟨g', hg'⟩⟩, ?_⟩
      apply Subtype.ext
      funext x
      cases x <;> rfl

/-- Exact finite counting form of the one-vertex decomposition. -/
theorem gaussianSurjection_option_card {A B : Type*} [Fintype A] [Fintype B] :
    Nat.card (GaussianSurjections (Option A) B) =
      ∑ b : B, (Nat.card (GaussianSurjections A B) +
        Nat.card (GaussianSurjections A {c : B // c ≠ b})) := by
  rw [← Nat.card_congr (Equiv.ofBijective gaussianSurjectionStepMap
    gaussianSurjectionStepMap_bijective)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_sum]

end TiltedIsing.Impl.RG

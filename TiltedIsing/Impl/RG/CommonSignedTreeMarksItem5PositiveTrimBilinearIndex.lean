-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearFiber

import Mathlib.Tactic

/-! # Forward indices for singleton bilinear trim fibres -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The forward requests of a fixed bilinear input. The stored input
positions of a Taylor probe are recovered from the column's input. -/
abbrev Item5BilinearForwardIx :=
  Equiv.Perm (Fin 2) × (Unit ⊕ (Fin 2 × Fin 2 × Pt))

namespace Item5BilinearForwardIx

/-- The original inverse probe label of this forward request. -/
def probe (j : Item5BilinearForwardIx) (x : Fin 2 → Pt) : Item5SourceTrimAddress :=
  .inr (j.1, j.2.map id (fun a => (x, a)))

/-- The complete output of this request with the original exterior
permutation restored. -/
def output (j : Item5BilinearForwardIx) (e : Item5PinnedSources 0 0)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) : Item5RelativeSourceSlot 0 :=
  match j.2 with
  | .inl _ => .bilinear e (l ∘ j.1.symm) (x ∘ j.1.symm)
  | .inr (i, a, y) =>
    let o := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ l) x i a y
    .bilinear e (o.1 ∘ j.1.symm) (o.2 ∘ j.1.symm)

end Item5BilinearForwardIx

namespace Item5PositiveTrimColumn

variable {Z : Item5SamplingWindow}

/-- Drop the input positions stored on a sample request. They can be
recovered from its input slot on a fixed column fibre. -/
def toBilinearForward (c : Item5PositiveTrimColumn 0 Z) : Item5BilinearForwardIx :=
  match c.2.val with
  | .inl _ => (1, .inl ())
  | .inr (π, i) => (π, i.map id Prod.snd)

private theorem bilinear_ext_fields {e e' : Item5PinnedSources 0 0} {l l' : Fin 2 → JetLeg}
    {x x' : Fin 2 → Pt}
    (h : Item5RelativeSourceSlot.bilinear e l x = Item5RelativeSourceSlot.bilinear e' l' x') :
    e = e' ∧ l = l' ∧ x = x' := by
  have heq : ((x, e), l) = ((x', e'), l') :=
    (Sigma.mk.inj_iff.mp h).2.eq
  exact ⟨congrArg (Prod.snd ∘ Prod.fst) heq, congrArg Prod.snd heq,
    congrArg (Prod.fst ∘ Prod.fst) heq⟩

/-- On an actual nonzero column fibre the forward request recovers
both the full output query and the original selected probe. It
keeps columns distinct even when their output fields coincide. -/
theorem recover_bilinear_of_ne_zero (D : KernelChart) (j : ℕ)
    (c : Item5PositiveTrimColumn 0 Z) (e : Item5PinnedSources 0 0)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (hi : c.input D j = .bilinear e l x)
    (hw : (c.1.relativeTrimProbe D j c.2.val).weight ≠ 0) :
    (c.1, c.2.val) = (c.toBilinearForward.output e l x, c.toBilinearForward.probe x) := by
  have hn : c.1.1 = 0 := (c.input_degree D j).symm.trans (congrArg Sigma.fst hi)
  rcases c with ⟨⟨n, ⟨v, f⟩, β⟩, ⟨a, ha⟩⟩
  change n = 0 at hn
  subst n
  let r := Item5RelativeSourceSlot.bilinear f β v
  change a ∈ Item5SourceTrimAddress.window Z r.posWord 2 at ha
  rcases a with u | ⟨π, i⟩
  · cases u
    have hz : (Sum.inl () : Item5SourceTrimAddress) ∉ Item5SourceTrimAddress.window Z r.posWord 2 := by
      have hnil : r.posWord.2 = [] := by simp [Item5RelativeSourceSlot.posWord]
      simp only [Item5SourceTrimAddress.window, hnil, true_and, ite_true, Finset.inl_mem_disjSum,
        Finset.notMem_empty]
      trivial
    exact (hz ha).elim
  · rcases i with u | ⟨y₀, i, a, y⟩
    · cases u
      change r.trimInput D j (.inr (π, .inl ())) = _ at hi
      rw [Item5RelativeSourceSlot.trimInput_bilinear_derivative] at hi
      obtain ⟨rfl, hl, hx⟩ := bilinear_ext_fields hi
      have hl' : β = l ∘ π.symm := by rw [← hl, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      have hx' : v = x ∘ π.symm := by rw [← hx, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact Prod.ext (by rw [hl', hx']; rfl) rfl
    · change r.trimInput D j (.inr (π, .inr (y₀, i, a, y))) = _ at hi
      change (r.relativeTrimProbe D j (.inr (π, .inr (y₀, i, a, y)))).weight ≠ 0 at hw
      rw [Item5RelativeSourceSlot.trimInput_bilinear_sample] at hi
      obtain ⟨rfl, hl, rfl⟩ := bilinear_ext_fields hi
      obtain ⟨hβ, hv⟩ := Item5RelativeSourceSlot.bilinear_sample_output_of_ne_zero
        D j f β v y₀ π i a y hw
      have hout : Item5BilinearForwardIx.output (π, .inr (i, a, y)) f l y₀ =
          Item5RelativeSourceSlot.bilinear f β v := by
        unfold Item5BilinearForwardIx.output
        rw [← hl]
        exact congrArg₂ (Item5RelativeSourceSlot.bilinear f) hβ.symm hv.symm
      exact Prod.ext hout.symm rfl

/-- The forward index is injective on the nonzero fibre of one
bilinear input. -/
theorem toBilinearForward_injective_of_input (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
    Function.Injective (fun c : {c : Item5PositiveTrimColumn 0 Z //
        c.input D j = .bilinear e l x ∧ (c.1.relativeTrimProbe D j c.2.val).weight ≠ 0} =>
      c.val.toBilinearForward) := by
  intro c d h
  have hc := c.val.recover_bilinear_of_ne_zero D j e l x c.property.1 c.property.2
  have hd := d.val.recover_bilinear_of_ne_zero D j e l x d.property.1 d.property.2
  change c.val.toBilinearForward = d.val.toBilinearForward at h
  rw [h] at hc
  have ho := congrArg Prod.fst (hc.trans hd.symm)
  have hp := congrArg Prod.snd (hc.trans hd.symm)
  apply Subtype.ext
  rcases c with ⟨⟨r, a⟩, _⟩
  rcases d with ⟨⟨r', a'⟩, _⟩
  change r = r' at ho
  subst r'
  exact congrArg (Sigma.mk r) (Subtype.ext hp)

end Item5PositiveTrimColumn

end TiltedIsing.Impl.RG.Packet3

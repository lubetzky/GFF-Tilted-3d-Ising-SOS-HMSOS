-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceImages
import Mathlib.Tactic

/-! # Absolute and quotient anchors for the outgoing marked shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Sum the common lifted history over all quotient anchors. The
unrestricted lifted anchors and additional marked periods are equivalent
to absolute marked anchors, quotient ordinary anchors, and the rooted
tree periods. The inverse keeps precisely the periods at marked vertices.
This is the change of variables in the nonprincipal source-image sum
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_outgoingImageAnchorsEquiv
    {V : Type*} [DecidableEq V] (Γ : AddSubgroup (ℤ × ℤ))
    (pins : Finset V) (root : V) (hroot : root ∈ pins) :
    ((Σ u : pins → ℤ × ℤ, {x : V → Q[Γ] // ∀ v : pins, x v.val = u v}) ×
      {η : V → Γ // η root = 0}) ≃
    ((V → ℤ × ℤ) × {δ : V → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}) := by
  let P := Σ u : pins → ℤ × ℤ, {x : V → Q[Γ] // ∀ v : pins, x v.val = u v}
  let I := {η : V → Γ // η root = 0}
  let D := {δ : V → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
  let b (q : Q[Γ]) := infraredTorusImageEquiv Γ (q, 0)
  have hb (q : Q[Γ]) : (b q : Q[Γ]) = q := infraredTorusImageEquiv_quotient Γ q 0
  let base (p : P) (i : V) : ℤ × ℤ :=
    if h : i ∈ pins then p.1 ⟨i, h⟩ else b (p.2.val i)
  have hbase (p : P) (i : V) : (base p i : Q[Γ]) = p.2.val i := by
    by_cases h : i ∈ pins
    · simpa only [base, dite_eq_left h] using (p.2.property ⟨i, h⟩).symm
    · simp only [base, dite_eq_right h, hb]
  let after (p : P × I) (i : V) := base p.1 i + (p.2.val i).val
  have hafter (p : P × I) (i : V) : (after p i : Q[Γ]) = p.1.2.val i := by
    rw [show after p i = base p.1 i + (p.2.val i).val from rfl,
      QuotientAddGroup.mk_add, hbase, (QuotientAddGroup.eq_zero_iff _).2
        (p.2.val i).property, add_zero]
  let kept (p : P × I) : D := ⟨fun i => if i ∈ pins then p.2.val i else 0, by
    refine ⟨by simpa only [ite_eq_left hroot] using p.2.property, ?_⟩
    intro i hi
    simp only [ite_eq_right hi]⟩
  let period (z : (V → ℤ × ℤ) × D) (i : V) : Γ :=
    if i ∈ pins then z.2.val i else ⟨z.1 i - b (z.1 i), by
      apply (QuotientAddGroup.eq_zero_iff _).1
      rw [QuotientAddGroup.mk_sub, hb, sub_self]⟩
  let anchor (z : (V → ℤ × ℤ) × D) (v : pins) := z.1 v.val - (z.2.val v.val).val
  let back (z : (V → ℤ × ℤ) × D) : P :=
    ⟨anchor z, ⟨fun i => z.1 i, fun v => by
      change (z.1 v.val : Q[Γ]) = (anchor z v : Q[Γ])
      rw [show anchor z v = z.1 v.val - (z.2.val v.val).val from rfl,
        QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2
        (z.2.val v.val).property, sub_zero]⟩⟩
  let backPeriod (z : (V → ℤ × ℤ) × D) : I := ⟨period z, by
    simpa only [period, ite_eq_left hroot] using z.2.property.1⟩
  refine ⟨fun p => (after p, kept p), fun z => (back z, backPeriod z), ?_, ?_⟩
  · intro p
    apply Prod.ext
    · have hu : anchor (after p, kept p) = p.1.1 := by
        funext v
        simp only [anchor, after, base, kept, dite_eq_left v.property, ite_eq_left v.property,
          add_sub_cancel_right]
      have hq : (fun i => (after p i : Q[Γ])) = p.1.2.val := funext (hafter p)
      change back (after p, kept p) = p.1
      refine Sigma.ext hu ((Subtype.heq_iff_coe_eq (fun x => ?_)).2 hq)
      change (∀ v : pins, x v.val = (anchor (after p, kept p) v : Q[Γ])) ↔
        (∀ v : pins, x v.val = (p.1.1 v : Q[Γ]))
      rw [hu]
    · apply Subtype.ext
      funext i
      apply Subtype.ext
      by_cases hi : i ∈ pins
      · simp only [backPeriod, period, kept, ite_eq_left hi]
      · change ((period (after p, kept p) i : Γ) : ℤ × ℤ) = (p.2.val i).val
        simp only [period, ite_eq_right hi]
        rw [hafter]
        simp only [after, base, dite_eq_right hi, add_sub_cancel_left]
  · intro z
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ pins
      · simp only [after, base, back, backPeriod, period, anchor, dite_eq_left hi, ite_eq_left hi,
          sub_add_cancel]
      · simp only [after, base, back, backPeriod, period, dite_eq_right hi, ite_eq_right hi]
        abel
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ pins
      · simp only [kept, backPeriod, period, ite_eq_left hi]
      · simp only [kept, ite_eq_right hi, z.2.property.2 i hi]

end TiltedIsing.Impl.Transfer

end

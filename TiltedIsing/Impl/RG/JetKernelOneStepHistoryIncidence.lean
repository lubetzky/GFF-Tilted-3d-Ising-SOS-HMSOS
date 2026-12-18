-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
public import TiltedIsing.Impl.RG.JetKernelOneStepIncidenceAssignments
import Mathlib.Tactic

/-!
# Placing marked black and white slots at the prescribed endpoints
 A compatible pair of original black/white
injections is encoded by an injective assignment of the two incidence
slots of each prescribed edge. The color tag determines the orientation,
so no factor two per edge is paid.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Original-slot injections determine a deletion history. -/
theorem jetKernelOneStep_history_embeddings_injective {q r : ℕ} :
    Function.Injective (fun h : ContractionHistory q r =>
      (jetKernelOneStepHistoryBlackEmbedding h, jetKernelOneStepHistoryWhiteEmbedding h)) := by
  intro h h' he
  apply jetKernelOneStep_history_slots_injective
  apply Prod.ext
  · apply List.ext_get ((contractionHistoryBlack_length h).trans
      (contractionHistoryBlack_length h').symm)
    intro k hk hk'
    have hkr : k < r := by simpa only [contractionHistoryBlack_length] using hk
    have hh := congrArg (fun e : Fin r ↪ Fin q => e ⟨k, hkr⟩) (congrArg Prod.fst he)
    simpa only [jetKernelOneStepHistoryBlackEmbedding, Function.Embedding.coeFn_mk,
      Fin.cast_mk] using hh
  · apply List.ext_get ((contractionHistoryWhite_length h).trans
      (contractionHistoryWhite_length h').symm)
    intro k hk hk'
    have hkr : k < r := by simpa only [contractionHistoryWhite_length] using hk
    have hh := congrArg (fun e : Fin r ↪ Fin q => e ⟨k, hkr⟩) (congrArg Prod.snd he)
    simpa only [jetKernelOneStepHistoryWhiteEmbedding, Function.Embedding.coeFn_mk,
      Fin.cast_mk] using hh

/-- The two incidence slots of an ordered edge are its two endpoints. -/
@[expose] def jetKernelOneStepIncidenceVertex {V : Type*} [LinearOrder V] {r : ℕ}
    (es : Fin r → ForestPair V) (x : Fin r × Bool) : V :=
  if x.2 then (es x.1).val.2 else (es x.1).val.1

/-- Paired distinct original black/white selections with the actual
unordered endpoint constraint at every edge. -/
abbrev JetKernelOneStepPairedAssignment {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V) :=
  {p : (Fin r ↪ Fin q) × (Fin r ↪ Fin q) //
    ∀ k, s(b (p.1 k), w (p.2 k)) = s((es k).val.1, (es k).val.2)}

/-- Choose the endpoint orientation from the color-tagged selected
occurrences. An edge has exactly one black and one white slot. -/
@[expose] def jetKernelOneStepPairedIncidence {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V)
    (p : JetKernelOneStepPairedAssignment es b w) (x : Fin r × Bool) : Fin q ⊕ Fin q :=
  if b (p.val.1 x.1) = (es x.1).val.1 then
    if x.2 then Sum.inr (p.val.2 x.1) else Sum.inl (p.val.1 x.1)
  else
    if x.2 then Sum.inl (p.val.1 x.1) else Sum.inr (p.val.2 x.1)

/-- Incidence normalization preserves the actual endpoint vertex. -/
theorem jetKernelOneStep_paired_incidence_vertex
    {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V)
    (p : JetKernelOneStepPairedAssignment es b w) (x : Fin r × Bool) :
    Sum.elim b w (jetKernelOneStepPairedIncidence es b w p x) =
      jetKernelOneStepIncidenceVertex es x := by
  rcases Sym2.eq_iff.mp (p.property x.1) with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · simp only [jetKernelOneStepPairedIncidence, hb, ite_true, jetKernelOneStepIncidenceVertex]
    cases x.2 <;> simp [hb, hw]
  · have hne : (es x.1).val.2 ≠ (es x.1).val.1 := ne_of_gt (es x.1).property
    simp only [jetKernelOneStepPairedIncidence, hb, hne, ite_false, jetKernelOneStepIncidenceVertex]
    cases x.2 <;> simp [hb, hw]

/-- Distinct tree incidences use distinct occurrences, including
incidences at different vertices with coincident physical positions. -/
theorem jetKernelOneStep_paired_incidence_injective
    {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V)
    (p : JetKernelOneStepPairedAssignment es b w) :
    Function.Injective (jetKernelOneStepPairedIncidence es b w p) := by
  rintro ⟨k, c⟩ ⟨l, d⟩ h
  have hkl : k = l := by
    cases c <;> cases d <;>
      simp only [jetKernelOneStepPairedIncidence, Bool.false_eq_true, ite_true, ite_false] at h <;>
      split_ifs at h <;>
      first | exact p.val.1.injective (Sum.inl.inj h)
            | exact p.val.2.injective (Sum.inr.inj h)
            | contradiction
  subst l
  have hcd : c = d := by
    cases c <;> cases d <;> simp_all [jetKernelOneStepPairedIncidence] <;>
      split_ifs at h <;> contradiction
  subst d
  rfl

/-- Normalizing to incidence slots loses no assignment information.
The color tag determines which of the two endpoints is black. -/
theorem jetKernelOneStep_paired_incidence_assignment_injective
    {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V) :
    Function.Injective (jetKernelOneStepPairedIncidence es b w) := by
  intro p p' h
  apply Subtype.ext
  apply Prod.ext
  · apply Function.Embedding.ext
    intro k
    have h0 := congrFun h (k, false)
    have h1 := congrFun h (k, true)
    simp only [jetKernelOneStepPairedIncidence] at h0 h1
    split_ifs at h0 h1 <;> simp_all
  · apply Function.Embedding.ext
    intro k
    have h0 := congrFun h (k, false)
    have h1 := congrFun h (k, true)
    simp only [jetKernelOneStepPairedIncidence] at h0 h1
    split_ifs at h0 h1 <;> simp_all

/-- An endpoint-compatible black/white pair gives a genuine
vertex-preserving assignment of distinct tree incidence slots. -/
@[expose] def jetKernelOneStepPairedFiberAssignment
    {V : Type*} [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V)
    (p : JetKernelOneStepPairedAssignment es b w) :
    JetKernelOneStepFiberAssignment (jetKernelOneStepIncidenceVertex es) (Sum.elim b w) :=
  ⟨⟨jetKernelOneStepPairedIncidence es b w p,
    jetKernelOneStep_paired_incidence_injective es b w p⟩,
    jetKernelOneStep_paired_incidence_vertex es b w p⟩

/-- The source edges `es` and actual contracted-slot
owners `b,w` determine every carrier and capacity. The conclusion counts
all compatible black/white injections by local falling factorials. There
is no assumed incidence assignment or multiplicity bound. -/
theorem jetKernelOneStep_paired_assignments_card_bound
    {V : Type*} [Fintype V] [LinearOrder V] {q r : ℕ}
    (es : Fin r → ForestPair V) (b w : Fin q → V) :
    Nat.card (JetKernelOneStepPairedAssignment es b w) ≤
      ∏ v, (Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v}).descFactorial
        (Nat.card {x : Fin r × Bool // jetKernelOneStepIncidenceVertex es x = v}) := by
  have hinj : Function.Injective (jetKernelOneStepPairedFiberAssignment es b w) := by
    intro p p' h
    apply jetKernelOneStep_paired_incidence_assignment_injective es b w
    exact congrArg (fun f => f.val.toFun) h
  have h := (Nat.card_le_card_of_injective
    (jetKernelOneStepPairedFiberAssignment es b w) hinj).trans
    (jetKernelOneStep_fiber_assignments_card_bound (jetKernelOneStepIncidenceVertex es) (Sum.elim b w))
  simpa only [← Nat.card_eq_fintype_card] using h

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical

import Mathlib.Tactic

/-! # The positive trim row in full relative occurrence coordinates -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem trim_cast_naturality (A : Item5RemainderSlot → Item5AddressFamily)
    (u : Pt) (h : Item5SlotTransport A u) {a b c d : Item5RemainderSlot}
    (hab : a = b) (hc : c = b.translateSources u) (hd : d = a.translateSources u)
    (hcd : c = d) (v : (A b).Ix) :
    Equiv.cast (congrArg (fun s => (A s).Ix) hcd)
      (Equiv.cast (congrArg (fun s => (A s).Ix) hc.symm) (h b v)) =
      Equiv.cast (congrArg (fun s => (A s).Ix) hd.symm)
        (h a (Equiv.cast (congrArg (fun s => (A s).Ix) hab.symm) v)) := by
  subst b
  subst c
  subst d
  rfl

namespace Item5RelativeSourceSlot

variable {m : ℕ}

/-- Present the canonical origin occurrence as its original source
trim column and the occurrence in its probe input. -/
noncomputable def trimOrigin (r : Item5RelativeSourceSlot m) (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) :
    ((r.atAnchor 0).trimFamily D j A).Ix ≃
      Item5RemainderSlot.SourceTrimIx D j A r.posWord (r.1 + 2) r.2.2 r.2.1.1 :=
  Equiv.cast (congrArg (fun s => (s.trimFamily D j A).Ix) r.atAnchor_zero)

/-- Transport the selected predecessor along the physical translation.
This is the same index as transport through the column before restoring
its relative source query. -/
theorem trimPredecessor_transport (r : Item5RelativeSourceSlot m)
    (D : KernelChart) (j : ℕ) (A : Item5RemainderSlot → Item5AddressFamily)
    (u : Pt) (h : Item5SlotTransport A u) (Z : Item5SamplingWindow)
    (i : Item5SourceTrimAddress) (hi : i ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2))
    (v : (A (r.relativeTrimProbe D j i).slot).Ix) :
    let s := r.trimInput D j i
    let e := congrArg Item5WeightedProbe.slot
      (Item5SourceTrimAddress.probe_translate D (j + 1) r.posWord (r.1 + 2) r.2.2 r.2.1.1 u i)
    let e₀ := r.trimInput_atAnchor_zero D j i Z hi
    let e₁ := congrArg Item5WeightedProbe.slot (r.trimInput_translate D j u i Z hi)
    Equiv.cast (congrArg (fun s => (A s).Ix) e₁)
      (Equiv.cast (congrArg (fun s => (A s).Ix) e.symm) (h (r.relativeTrimProbe D j i).slot v)) =
      Equiv.cast (congrArg (fun s => (A s).Ix) (s.atAnchor_eq_translate_zero u).symm)
        (h (s.atAnchor 0) (Equiv.cast (congrArg (fun s => (A s).Ix) e₀.symm) v)) := by
  intro s e e₀ e₁
  exact trim_cast_naturality A u h e₀ e (s.atAnchor_eq_translate_zero u) e₁ v

end Item5RelativeSourceSlot

namespace Item5RemainderSlot

/-- Replacing an absolute probe by its relative representation
preserves the coefficient, selection and both lists of segments. -/
theorem trimOccurrenceMass_probe_cast (A : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {p p' : Item5WeightedProbe} (eq : p = p') (i : (A p.slot).Ix) :
    trimOccurrenceMass ((A p.slot).scale p.weight) F w W i =
      trimOccurrenceMass ((A p'.slot).scale p'.weight) F w W
        (Equiv.cast (congrArg (fun p => (A p.slot).Ix) eq) i) := by
  subst p'
  rfl

/-- Compute the canonical transported row, allowing the origin and the
translated query to be given by equalities to their concrete forms. -/
theorem trimOccurrenceMass_translate_cons (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (u : Pt) (h : Item5SlotTransport A u)
    (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (s₀ s₁ : Item5RemainderSlot) (h₀ : s₀ = ⟨e.1 :: e.2, n, l, x⟩)
    (h₁ : s₁ = s₀.translateSources u) (v : (s₀.trimFamily D j A).Ix) :
    let i : SourceTrimIx D j A e n l x :=
      Equiv.cast (congrArg (fun s => (s.trimFamily D j A).Ix) h₀) v
    let p := Item5SourceTrimAddress.probe D (j + 1) e n l x i.1
    let p' := Item5SourceTrimAddress.probe D (j + 1)
      (item5TranslateSource u e.1, e.2.map (item5TranslateSource u)) n l (fun k => x k + u) i.1
    let eq := congrArg Item5WeightedProbe.slot
      (Item5SourceTrimAddress.probe_translate D (j + 1) e n l x u i.1)
    let dest := Equiv.cast (congrArg (fun s => (s.trimFamily D j A).Ix) h₁.symm)
      (s₀.translateTrimAddresses D j h v)
    trimOccurrenceMass (s₁.trimFamily D j A) F w W dest =
      if i.1 ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) e n then
        trimOccurrenceMass ((A p'.slot).scale p'.weight) F w W
          (Equiv.cast (congrArg (fun s => (A s).Ix) eq.symm) (h p.slot i.2))
      else 0 := by
  subst s₁
  subst s₀
  let e' : PosWord := (item5TranslateSource u e.1, e.2.map (item5TranslateSource u))
  let x' := fun k => x k + u
  let p := Item5SourceTrimAddress.probe D (j + 1) e n l x v.1
  let eq := congrArg Item5WeightedProbe.slot
    (Item5SourceTrimAddress.probe_translate D (j + 1) e n l x u v.1)
  let i : SourceTrimIx D j A e' n l x' :=
    ⟨v.1, Equiv.cast (congrArg (fun s => (A s).Ix) eq.symm) (h p.slot v.2)⟩
  let T := (⟨e'.1 :: e'.2, n, l, x'⟩ : Item5RemainderSlot).trimFamily D j A
  let p' := Item5SourceTrimAddress.probe D (j + 1) e' n l x' i.1
  change trimOccurrenceMass T F w W i =
    (if v.1 ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) e n then
      trimOccurrenceMass ((A p'.slot).scale p'.weight) F w W i.2 else 0)
  have he := trimFamily_cons_row D j A F e' n l x' w W i
  refine Eq.trans he ?_
  have hw : Item5SourceTrimAddress.window (F.1.sourceTrim j) e' n =
      Item5SourceTrimAddress.window (F.1.sourceTrim j) e n :=
    Item5SourceTrimAddress.window_translate ..
  rw [hw]
  by_cases hi : v.1 ∈ Item5SourceTrimAddress.window (F.1.sourceTrim j) e n
  · simp only [i, hi, true_and, ite_true, trimOccurrenceMass, Item5AddressFamily.scale]
    by_cases hm : i.2 ∈ (A p'.slot).select F
    · exact (ite_eq_left hm).trans (ite_eq_left hm).symm
    · exact (ite_eq_right hm).trans (ite_eq_right hm).symm
  · simp only [i, hi, false_and, ite_false]

end Item5RemainderSlot

end TiltedIsing.Impl.RG.Packet3

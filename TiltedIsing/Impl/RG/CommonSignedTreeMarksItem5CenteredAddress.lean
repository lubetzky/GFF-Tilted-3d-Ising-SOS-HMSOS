-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredAtoms

import Mathlib.Tactic

/-! # Complete centered mark addresses

A cutoff selects addresses by their centers and their allowed child
components. The coefficient at a selected address is independent of that
selection. It already contains the complete signed displacement sum.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The labels of one signed atom before a degree or position window is
selected. The dependent mark keeps the original tree and cofactor slots. -/
abbrev Item5CenteredAddress {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (e : SourceWord) :=
  (_ : Fin e.length → Fin (r + 1)) ×
    ((h : ChannelIx a) ×
      ((_ : Fin (q + q) → JetLeg × Pt) ×
        ((_ : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) × Item5WickMark h)))

namespace Item5CenteredAddress

variable {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- Window membership keeps each complete signed atom whole. -/
def selected (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent) (v : Item5CenteredAddress a e) : Prop :=
  v.2.2.1 ∈ Z ∧ ∀ i, v.2.2.2.1 i (Finset.mem_univ i) ∈ S (subword e v.1 i)

/-- The actual signed coefficient, with the occurrence and allocation
factorials attached to this address. -/
noncomputable def coefficient
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (v : Item5CenteredAddress a e) : ℂ :=
  (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a *
    (∏ i, ((subword e v.1 i).length.factorial : ℂ)) *
    item5CenteredAtom a v.2.1 mask g g'
      (fun i => U (subword e v.1 i) i (v.2.2.2.1 i (Finset.mem_univ i)))
      (fun i => U' (subword e v.1 i) i (v.2.2.2.1 i (Finset.mem_univ i)))
      (jetKernelOneStepOccurrences v.2.2.1 l x) v.2.2.2.2

/-- Enumerate the selected labels without inspecting any amplitude. -/
noncomputable def window (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent) : Finset (Item5CenteredAddress a e) :=
  (Finset.univ : Finset (Fin e.length → Fin (r + 1))).sigma
    (fun owner => (Finset.univ : Finset (ChannelIx a)).sigma
      (fun h => Z.sigma (fun _ => (Finset.univ.pi (fun i => S (subword e owner i))).sigma
        (fun _ => (Finset.univ : Finset (Item5WickMark h))))))

/-- The only restrictions on a whole address are the center window
and the permitted components of its allocated child words. -/
theorem mem_window (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent) (v : Item5CenteredAddress a e) :
    v ∈ window (a := a) (e := e) Z S ↔ selected Z S v := by
  simp only [window, selected, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_pi, and_true]
  constructor
  · rintro ⟨hz, hc⟩
    exact ⟨hz, fun i => hc i trivial⟩
  · rintro ⟨hz, hc⟩
    exact ⟨hz, fun i _ => hc i⟩

/-- Summation over the address window agrees with the existing signed Wick
evaluator. The occurrence normalizations are unchanged by flattening the
nested finite sums. -/
theorem sum_window
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (S : SourceWord → Finset Item5InputComponent)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ v ∈ window (a := a) (e := e) Z S, coefficient mask g g' U U' l x v) =
      item5CenteredContractionChange a mask Z e g g' S U U' l x := by
  rw [item5_centeredContractionChange_eq_sum_atoms]
  simp only [window, Finset.sum_sigma,
    coefficient]

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3

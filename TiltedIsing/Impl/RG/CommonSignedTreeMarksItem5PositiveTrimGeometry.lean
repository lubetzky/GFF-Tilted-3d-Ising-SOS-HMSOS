-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimIdentity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGap

import Mathlib.Tactic

/-! # Relative input queries of the actual positive trim columns -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5SourceTrimAddress

/-- Every positive trim column has the output degree as its input degree. -/
theorem probe_degree (D : KernelChart) (k : ℕ) (e : PosWord) (n : ℕ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Item5SourceTrimAddress) :
    (probe D k e n l x i).slot.degree = n := by
  rcases i with _ | ⟨π, i⟩
  · rfl
  · by_cases h : n = 2
    · subst n
      cases i <;> rfl
    · simp only [probe, dite_eq_right h]

/-- The nonzero columns chosen by the original window preserve the
whole ordered source word. -/
theorem probe_word_of_mem (D : KernelChart) (k : ℕ) (e : PosWord) (n : ℕ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Item5SourceTrimAddress) (Z : Item5SamplingWindow)
    (hi : i ∈ window Z e n) :
    (probe D k e n l x i).slot.word = e.1 :: e.2 := by
  rcases i with _ | ⟨π, i⟩
  · rfl
  · by_cases h : e.2 = [] ∧ n = 2
    · rcases e with ⟨e, es⟩
      obtain ⟨rfl, rfl⟩ := h
      cases i <;> rfl
    · simp only [window, ite_eq_right h, Finset.mem_singleton, reduceCtorEq] at hi

end Item5SourceTrimAddress

namespace Item5RelativeSourceSlot

variable {m : ℕ}

/-- Head and ordered tail of the relative source word. -/
def posWord (r : Item5RelativeSourceSlot m) : PosWord :=
  (r.2.1.2.val 0, List.ofFn (fun i : Fin m => r.2.1.2.val i.succ))

/-- At anchor zero the stored source word and fields need no shift. -/
theorem atAnchor_zero (r : Item5RelativeSourceSlot m) :
    r.atAnchor 0 = ⟨r.posWord.1 :: r.posWord.2, r.1 + 2, r.2.2, r.2.1.1⟩ := by
  rw [r.atAnchor_eq_translate 0]
  simp only [Item5RemainderSlot.translateSources, add_zero, item5SourceAt_reconstruct,
    List.ofFn_succ, posWord]
  rw [show (fun e : CoefficientRgEdge => e) = id from rfl, List.map_id]

/-- The actual positive source probe at zero, before reading its
predecessor occurrence. -/
noncomputable def relativeTrimProbe (D : KernelChart) (j : ℕ)
    (r : Item5RelativeSourceSlot m) (i : Item5SourceTrimAddress) : Item5WeightedProbe :=
  Item5SourceTrimAddress.probe D (j + 1) r.posWord (r.1 + 2) r.2.2 r.2.1.1 i

/-- The relative predecessor slot of a trim probe. Its source offsets,
directions and order are those of its output query. -/
noncomputable def trimInput (D : KernelChart) (j : ℕ)
    (r : Item5RelativeSourceSlot m) (i : Item5SourceTrimAddress) : Item5RelativeSourceSlot m :=
  let p := r.relativeTrimProbe D j i
  let cast := Fin.cast (Item5SourceTrimAddress.probe_degree D (j + 1)
    r.posWord (r.1 + 2) r.2.2 r.2.1.1 i).symm
  ⟨r.1, (p.slot.positions ∘ cast, r.2.1.2), p.slot.legs ∘ cast⟩

/-- An allowed column in the original cutoff queries the stated
relative predecessor slot at zero. -/
theorem trimInput_atAnchor_zero (D : KernelChart) (j : ℕ)
    (r : Item5RelativeSourceSlot m) (i : Item5SourceTrimAddress) (Z : Item5SamplingWindow)
    (hi : i ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)) :
    (r.trimInput D j i).atAnchor 0 = (r.relativeTrimProbe D j i).slot := by
  rw [atAnchor_zero]
  let p := r.relativeTrimProbe D j i
  have hd : p.slot.degree = r.1 + 2 := Item5SourceTrimAddress.probe_degree ..
  have hw : p.slot.word = r.posWord.1 :: r.posWord.2 := Item5SourceTrimAddress.probe_word_of_mem
    D (j + 1) r.posWord (r.1 + 2) r.2.2 r.2.1.1 i Z hi
  change (⟨r.posWord.1 :: r.posWord.2, r.1 + 2,
    p.slot.legs ∘ Fin.cast hd.symm, p.slot.positions ∘ Fin.cast hd.symm⟩ : Item5RemainderSlot) =
      p.slot
  generalize p.slot = slot at hd hw ⊢
  rcases slot with ⟨word, degree, legs, positions⟩
  dsimp only at hd hw
  subst degree
  subst word
  rfl

/-- Translating the actual probe uses the same input occurrence and
complex weight, independent of the physical source anchor. -/
theorem trimInput_translate (D : KernelChart) (j : ℕ)
    (r : Item5RelativeSourceSlot m) (u : Pt) (i : Item5SourceTrimAddress) (Z : Item5SamplingWindow)
    (hi : i ∈ Item5SourceTrimAddress.window Z r.posWord (r.1 + 2)) :
    Item5SourceTrimAddress.probe D (j + 1)
      (item5TranslateSource u r.posWord.1, r.posWord.2.map (item5TranslateSource u))
      (r.1 + 2) r.2.2 (fun k => r.2.1.1 k + u) i =
      ⟨(r.trimInput D j i).atAnchor u, (r.relativeTrimProbe D j i).weight⟩ := by
  rw [Item5SourceTrimAddress.probe_translate, (r.trimInput D j i).atAnchor_eq_translate_zero u,
    trimInput_atAnchor_zero D j r i Z hi]
  rfl

end Item5RelativeSourceSlot

end TiltedIsing.Impl.RG.Packet3

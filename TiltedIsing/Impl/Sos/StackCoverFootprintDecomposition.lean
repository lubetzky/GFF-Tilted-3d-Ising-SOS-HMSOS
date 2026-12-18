-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverIncidence
public import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris

/-! # The carried stack-cover footprint decomposition

The source's footprint decomposition and its dot/complete-wall counts are in the proof of Lemma 3.20 [`lem:sos-stack-cover`]. -/

/-- The actual outer dot occurrences belonging to one defect in a carried component.
Kind `0` is the dot; kinds `1` and `2` are its two complete wall-stack orientations
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def sosStackCoverOuterDotOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    Finset (SosStackCoverActualOuterPieceIndex h C) := by
  classical
  exact Finset.univ.filter fun i =>
    i.1.1.1 = a ∧ i.1.1.2.2 = 0

/-- The actual complete-wall-stack occurrences belonging to one outer defect. The two wall
orientations are kinds `1` and `2` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def sosStackCoverOuterWallOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    Finset (SosStackCoverActualOuterPieceIndex h C) := by
  classical
  exact Finset.univ.filter fun i =>
    i.1.1.1 = a ∧ i.1.1.2.2 ≠ 0

/-- The actual intermediate-surface dot occurrences belonging to one inner defect
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def sosStackCoverInnerDotOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    Finset (SosStackCoverActualInnerPieceIndex h C) := by
  classical
  exact Finset.univ.filter fun i =>
    i.1.1.1 = g ∧ i.1.1.2.2 = 0

/-- The actual complete wall-stack occurrences in one inner footprint on the intermediate
surface (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def sosStackCoverInnerWallOccurrences {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    Finset (SosStackCoverActualInnerPieceIndex h C) := by
  classical
  exact Finset.univ.filter fun i =>
    i.1.1.1 = g ∧ i.1.1.2.2 ≠ 0

private def sosStackCoverWallKind (k : Fin 3) : Fin 2 := if k = 1 then 0 else 1

private theorem sosStackCoverWallKind_injective_nonzero {k l : Fin 3}
    (hk : k ≠ 0) (hl : l ≠ 0)
    (h : sosStackCoverWallKind k = sosStackCoverWallKind l) : k = l := by
  fin_cases k <;> fin_cases l <;> simp_all [sosStackCoverWallKind]

private theorem sosStackCover_outerDotOccurrences_card_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    (sosStackCoverOuterDotOccurrences h C a).card ≤
      25 * a.1.support.ncard := by
  classical
  let D := sosStackCoverOuterDotOccurrences h C a
  let Slots := {s : AxisSquareTorus n Θ₁ Θ₂ 0 // s ∈ axisDefectStackCoverSlots a.1}
  let f : ↥D → Slots := fun i => by
    have ha := (Finset.mem_filter.mp i.2).2.1
    exact ⟨i.1.1.1.2.1, by simpa [ha] using i.1.1.2.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hslot := congrArg Subtype.val hxy
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    have hdef : x.1.1.1.1 = y.1.1.1.1 := hx.1.trans hy.1.symm
    have hkind : x.1.1.1.2.2 = y.1.1.1.2.2 := hx.2.trans hy.2.symm
    exact Prod.ext hdef (Prod.ext hslot hkind)
  have hcard : Fintype.card ↥D ≤ Fintype.card Slots := Fintype.card_le_of_injective f hf
  calc
    D.card = Fintype.card ↥D := (Fintype.card_coe D).symm
    _ ≤ Fintype.card Slots := hcard
    _ = (axisDefectStackCoverSlots a.1).card := by simp [Slots]
    _ ≤ 25 * a.1.support.ncard := axisDefectStackCoverSlots_card_le a.1

private theorem sosStackCover_outerWallOccurrences_card_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (a : Interface.HistoryOuterDefect h) :
    (sosStackCoverOuterWallOccurrences h C a).card ≤
      50 * a.1.support.ncard := by
  classical
  let D := sosStackCoverOuterWallOccurrences h C a
  let Slots := {s : AxisSquareTorus n Θ₁ Θ₂ 0 // s ∈ axisDefectStackCoverSlots a.1}
  let K := Fin 2
  let f : ↥D → Slots × K := fun i => by
    have ha := (Finset.mem_filter.mp i.2).2.1
    exact (⟨i.1.1.1.2.1, by simpa [ha] using i.1.1.2.2⟩,
      sosStackCoverWallKind i.1.1.1.2.2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    have hslot := congrArg (fun z : Slots × K => z.1.1) hxy
    have hkind := congrArg Prod.snd hxy
    have hdef : x.1.1.1.1 = y.1.1.1.1 := hx.1.trans hy.1.symm
    have hslot' : x.1.1.1.2.1 = y.1.1.1.2.1 := hslot
    have hkind' : x.1.1.1.2.2 = y.1.1.1.2.2 :=
      sosStackCoverWallKind_injective_nonzero hx.2 hy.2 hkind
    exact Prod.ext hdef (Prod.ext hslot' hkind')
  have hcard : Fintype.card ↥D ≤ Fintype.card (Slots × K) :=
    Fintype.card_le_of_injective f hf
  have hslot : Fintype.card Slots ≤ 25 * a.1.support.ncard := by
    rw [Fintype.card_coe]
    exact axisDefectStackCoverSlots_card_le a.1
  calc
    D.card = Fintype.card ↥D := (Fintype.card_coe D).symm
    _ ≤ Fintype.card (Slots × K) := hcard
    _ = Fintype.card Slots * 2 := by simp [K]
    _ ≤ (25 * a.1.support.ncard) * 2 := Nat.mul_le_mul_right 2 hslot
    _ = 50 * a.1.support.ncard := by omega

private theorem sosStackCover_innerDotOccurrences_card_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    (sosStackCoverInnerDotOccurrences h C g).card ≤
      25 * g.1.support.ncard := by
  classical
  let D := sosStackCoverInnerDotOccurrences h C g
  let Slots := {s : AxisSquareTorus n Θ₁ Θ₂ 1 // s ∈ axisDefectStackCoverSlots g.1}
  let f : ↥D → Slots := fun i => by
    have hg := (Finset.mem_filter.mp i.2).2.1
    exact ⟨i.1.1.1.2.1, by simpa [hg] using i.1.1.2.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hslot := congrArg Subtype.val hxy
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    have hdef : x.1.1.1.1 = y.1.1.1.1 := hx.1.trans hy.1.symm
    have hkind : x.1.1.1.2.2 = y.1.1.1.2.2 := hx.2.trans hy.2.symm
    exact Prod.ext hdef (Prod.ext hslot hkind)
  have hcard : Fintype.card ↥D ≤ Fintype.card Slots := Fintype.card_le_of_injective f hf
  calc
    D.card = Fintype.card ↥D := (Fintype.card_coe D).symm
    _ ≤ Fintype.card Slots := hcard
    _ = (axisDefectStackCoverSlots g.1).card := by simp [Slots]
    _ ≤ 25 * g.1.support.ncard := axisDefectStackCoverSlots_card_le g.1

private theorem sosStackCover_innerWallOccurrences_card_le {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (g : Interface.HistoryInnerDefect h) :
    (sosStackCoverInnerWallOccurrences h C g).card ≤
      50 * g.1.support.ncard := by
  classical
  let D := sosStackCoverInnerWallOccurrences h C g
  let Slots := {s : AxisSquareTorus n Θ₁ Θ₂ 1 // s ∈ axisDefectStackCoverSlots g.1}
  let K := Fin 2
  let f : ↥D → Slots × K := fun i => by
    have hg := (Finset.mem_filter.mp i.2).2.1
    exact (⟨i.1.1.1.2.1, by simpa [hg] using i.1.1.2.2⟩,
      sosStackCoverWallKind i.1.1.1.2.2)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hx := (Finset.mem_filter.mp x.2).2
    have hy := (Finset.mem_filter.mp y.2).2
    have hslot := congrArg (fun z : Slots × K => z.1.1) hxy
    have hkind := congrArg Prod.snd hxy
    have hdef : x.1.1.1.1 = y.1.1.1.1 := hx.1.trans hy.1.symm
    have hslot' : x.1.1.1.2.1 = y.1.1.1.2.1 := hslot
    have hkind' : x.1.1.1.2.2 = y.1.1.1.2.2 :=
      sosStackCoverWallKind_injective_nonzero hx.2 hy.2 hkind
    exact Prod.ext hdef (Prod.ext hslot' hkind')
  have hcard : Fintype.card ↥D ≤ Fintype.card (Slots × K) :=
    Fintype.card_le_of_injective f hf
  have hslot : Fintype.card Slots ≤ 25 * g.1.support.ncard := by
    rw [Fintype.card_coe]
    exact axisDefectStackCoverSlots_card_le g.1
  calc
    D.card = Fintype.card ↥D := (Fintype.card_coe D).symm
    _ ≤ Fintype.card (Slots × K) := hcard
    _ = Fintype.card Slots * 2 := by simp [K]
    _ ≤ (25 * g.1.support.ncard) * 2 := Nat.mul_le_mul_right 2 hslot
    _ = 50 * g.1.support.ncard := by omega

/-- The full source decomposition of a carried history component (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). Inner common faces stay on the final reference; every other inner carried face
is reassigned to its outer creator, which is in the same overlap component. The dot and wall
counts use actual nonempty singleton/stack occurrences from the finite quotient incidence. -/
theorem sosStackCover_footprintDecomposition {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C =
      (⋃ a : {a : Interface.HistoryOuterDefect h // Sum.inl a ∈ C.supp},
        Interface.historyOuterFootprint h a.1) ∪
      (⋃ g : {g : Interface.HistoryInnerDefect h // Sum.inr g ∈ C.supp},
        Interface.historyInnerFootprint h g.1 ∩ Interface.orientedReferenceFaces φ.1) ∧
    (∀ a : Interface.HistoryOuterDefect h, Sum.inl a ∈ C.supp →
      (sosStackCoverOuterDotOccurrences h C a).card ≤ 25 * a.1.support.ncard ∧
        (sosStackCoverOuterWallOccurrences h C a).card ≤ 50 * a.1.support.ncard) ∧
    (∀ g : Interface.HistoryInnerDefect h, Sum.inr g ∈ C.supp →
      (sosStackCoverInnerDotOccurrences h C g).card ≤ 25 * g.1.support.ncard ∧
        (sosStackCoverInnerWallOccurrences h C g).card ≤ 50 * g.1.support.ncard) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext q
    constructor
    · intro hq
      obtain ⟨d, hd, hq⟩ := Set.mem_iUnion₂.mp hq
      cases d with
      | inl a =>
          exact Or.inl (Set.mem_iUnion.mpr ⟨⟨a, hd⟩, hq⟩)
      | inr g =>
          obtain ⟨r, hrQ, hrCarrier⟩ := Set.mem_iUnion₂.mp hq
          rcases hrCarrier with ⟨rEq, hcommon⟩ | ⟨a, hrAdded, hrOuter⟩
          · subst r
            exact Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hd⟩, ⟨hrQ, hcommon.2⟩⟩)
          · have hAdj : (Interface.historyOverlapGraph h).Adj (Sum.inr g) (Sum.inl a) := by
              refine ⟨?_, q, ?_, hrOuter⟩
              · intro heq
                cases heq
              · change q ∈ Interface.historyCarriedFootprint h g
                exact Set.mem_iUnion₂.mpr ⟨r, hrQ,
                  by exact Or.inr ⟨a, hrAdded, hrOuter⟩⟩
            have haC := C.mem_supp_of_adj_mem_supp hd hAdj
            exact Or.inl (Set.mem_iUnion.mpr ⟨⟨a, haC⟩, hrOuter⟩)
    · intro hq
      rcases hq with houter | hinner
      · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp houter
        exact Set.mem_iUnion₂.mpr ⟨Sum.inl a.1, a.2,
          by simpa [Interface.historyAssignedFootprint] using ha⟩
      · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hinner
        obtain ⟨hq, hqφ⟩ := hg
        have hqInter : q ∈ Interface.orientedReferenceFaces h.intermediate ∩
            Interface.orientedReferenceFaces φ.1 := ⟨hq.1, hqφ⟩
        have hcarrier : q ∈ Interface.historyFaceCarrier h q := by
          rw [Interface.historyFaceCarrier_eq_singleton h q hqInter]
          simp
        exact Set.mem_iUnion₂.mpr ⟨Sum.inr g.1, g.2,
          Set.mem_iUnion₂.mpr ⟨q, hq, hcarrier⟩⟩
  · intro a ha
    exact ⟨sosStackCover_outerDotOccurrences_card_le h C a,
      sosStackCover_outerWallOccurrences_card_le h C a⟩
  · intro g hg
    exact ⟨sosStackCover_innerDotOccurrences_card_le h C g,
      sosStackCover_innerWallOccurrences_card_le h C g⟩

/-!
## `lem:sos-stack-cover#footprint-decomposition`

Lean statement, verbatim:

```lean
theorem sosStackCover_footprintDecomposition {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C =
      (⋃ a : {a : Interface.HistoryOuterDefect h // Sum.inl a ∈ C.supp},
        Interface.historyOuterFootprint h a.1) ∪
      (⋃ g : {g : Interface.HistoryInnerDefect h // Sum.inr g ∈ C.supp},
        Interface.historyInnerFootprint h g.1 ∩ Interface.orientedReferenceFaces φ.1) ∧
    (∀ a : Interface.HistoryOuterDefect h, Sum.inl a ∈ C.supp →
      (sosStackCoverOuterDotOccurrences h C a).card ≤ 25 * a.1.support.ncard ∧
        (sosStackCoverOuterWallOccurrences h C a).card ≤ 50 * a.1.support.ncard) ∧
    (∀ g : Interface.HistoryInnerDefect h, Sum.inr g ∈ C.supp →
      (sosStackCoverInnerDotOccurrences h C g).card ≤ 25 * g.1.support.ncard ∧
        (sosStackCoverInnerWallOccurrences h C g).card ≤ 50 * g.1.support.ncard)
```

* The carried history and its intermediate surface are `h` and `h.intermediate`.
* The quantified component is `C : (historyOverlapGraph h).ConnectedComponent`.
* The component footprint `P` is `Interface.historyFootprint h C`.
* The union over outer defects in `C` is the first indexed union of `historyOuterFootprint`.
* The common inner faces `Qγ ∩ φ` are the second indexed union.
* The outer 25-dot and 50-wall-stack bounds are the first universal component of the
  conclusion; `axisDefectStackCoverSlots_card_le` supplies the 25 slots per defect square.
* The analogous inner bounds on `H = h.intermediate` are the last universal component; the
  actual inner family uses the direction-1 sorting quotient.
* There are no added hypotheses or unquantified constants beyond the explicit 25 and 50.

```text
'TiltedIsing.Impl.Sos.sosStackCover_footprintDecomposition' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
-/

end TiltedIsing.Impl.Sos

end

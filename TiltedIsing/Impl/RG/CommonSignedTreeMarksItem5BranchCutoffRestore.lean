-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre

import Mathlib.Tactic.Abel

/-! # Restore a complete rooted branch at a moving first source anchor -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

/-- Restoring an absolute first-source anchor translates the same
complete placement, including all its allocated sources and centers. -/
theorem item5PinnedBranchEquiv_symm_translate {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) (u : Pt) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
    (∀ i, p.1 i = ((p₀.1 i).1, (p₀.1 i).2 + u)) ∧
      (∀ k, p.2.val k = item5TranslateSource u (p₀.2.val k)) := by
  intro p p₀
  have hbase (i : Fin r) :
      item5BranchAbsolutePivot u z x i = item5BranchAbsolutePivot 0 z x i + u := by
    unfold item5BranchAbsolutePivot
    abel
  constructor
  · intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := a.wordSlotsEquiv.surjective i
    change ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1 ((a.words j).get k) = _
    rw [item5PinnedBranchEquiv_symm_word]
    have h₀ := item5PinnedBranchEquiv_symm_word a pivot owner 0 z x j k
    change p₀.1 ((a.words j).get k) = _ at h₀
    change _ = ((p₀.1 ((a.words j).get k)).1, (p₀.1 ((a.words j).get k)).2 + u)
    rw [h₀, hbase, add_assoc]
  · intro k
    change ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).2.val k = _
    rw [item5PinnedBranchEquiv_symm_source]
    have h₀ := item5PinnedBranchEquiv_symm_source a pivot owner 0 z x k
    change p₀.2.val k = _ at h₀
    rw [h₀, hbase]
    unfold item5TranslateSource
    rw [item5SourceAt_anchor, add_assoc] <;> rfl

namespace Item5BranchPlacementLabel

variable {r m : ℕ}

private theorem probe_word_translate {m : ℕ} {u : Pt}
    (p : Item5PinnedSources m u) (q : Item5PinnedSources m 0)
    (h : ∀ k, p.val k = item5TranslateSource u (q.val k)) :
    List.ofFn p.val = (List.ofFn q.val).map (item5TranslateSource u) := by
  apply List.ext_get (by simp)
  intro i hi hj
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  exact h _

/-- Restoring the rooted Wick label commutes with translating the
original exterior probe. The output fields keep the same permutation. -/
theorem rooted_probeSlot_translate (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    a.probeSlot = a₀.probeSlot.translateSources u := by
  intro a a₀
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let p₀ := (item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2
  obtain ⟨hf, hs⟩ := item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u
  have he := probe_word_translate p.2 p₀.2 hs
  let f : Fin d.external → Fin (d.pairs + d.pairs + d.external) := Fin.natAdd (d.pairs + d.pairs)
  have hl : Prod.fst ∘ p.1 ∘ f = Prod.fst ∘ p₀.1 ∘ f := by
    funext i
    have h := congrArg (fun v : JetLeg × Pt => v.1) (hf (f i))
    exact h
  have hx : Prod.snd ∘ p.1 ∘ f = fun i => (p₀.1 (f i)).2 + u := by
    funext i
    have h := congrArg (fun v : JetLeg × Pt => v.2) (hf (f i))
    exact h
  let make (e : SourceWord) (p : (Fin d.external → JetLeg) × (Fin d.external → Pt)) :
      Item5RemainderSlot := ⟨e, d.external, p.1, p.2⟩
  exact congrArg₂ make he (congrArg₂ Prod.mk hl hx)

end Item5BranchPlacementLabel

open scoped ENNReal

/-- The complete branch columns in rooted coordinates. The pivot is fixed
for each original color, so the reindexing introduces no multiplicity. -/
abbrev Item5RootedCutoffColumn {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :=
  Σ r : ℕ, Σ d : JetKernelOneStepColorDatum (r + 2),
    Σ v : Item5BranchRootedLabel d.family m (pivot r d),
      (Item5BranchPlacementLabel.childFamily X Y j d
        ((Item5BranchPlacementLabel.rootedEquiv (u := 0) (pivot r d)).symm v)).Ix

namespace Item5RootedCutoffColumn

variable {D : KernelChart}

/-- Reindex placed cutoff columns at every arity by their rooted labels,
retaining the tuple of recursive occurrences. -/
noncomputable def placedEquiv (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :
    Item5RootedCutoffColumn X Y j m pivot ≃ Item5PlacedCutoffColumn X Y j m :=
  Equiv.sigmaCongrRight fun r => Equiv.sigmaCongrRight fun d =>
    Item5BranchPlacementLabel.cutoffOccurrenceEquiv (m := m) (u := 0) X Y j d (pivot r d)

/-- Bound the original occurrence by its fibre of complete rooted
columns at all arities, on the same original cutoff and weight. -/
theorem original_row_le_rooted_fibre (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j false
    let E := placedEquiv X Y j m pivot
    ∀ (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
          F w κ b s t u a ≤
        ∑' v : {v : Item5RootedCutoffColumn X Y j m pivot // (E v).original = a},
          Item5PlacedCutoffColumn.row F w κ b s t u (E v.val) := by
  intro A E u a
  let keep (v : Item5PlacedCutoffColumn X Y j m) := v.original = a
  let e := E.subtypeEquivOfSubtype (p := keep)
  let f (v : {v // keep v}) := Item5PlacedCutoffColumn.row F w κ b s t u v.val
  exact (Item5PlacedCutoffColumn.original_row_le_fibre X Y j m F w κ b s t u a).trans_eq
    (e.tsum_eq f).symm

end Item5RootedCutoffColumn

end TiltedIsing.Impl.RG.Packet3

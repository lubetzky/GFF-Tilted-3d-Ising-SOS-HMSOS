-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveGroupingNodeAssembly

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Actual inner support/state data, independent of the reference-typed proof fields. -/
def sosGrouping_innerStateData (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Set (Set (AxisSquareTorus n Θ₁ Θ₂ 1) × (Cube → Bool)) :=
  {p | ∃ g : HistoryInnerDefect h, (g.1.support, g.1.configuration) = p}

/-- Matching isolated component histories matches every original inner state after restoring
their common intermediate reference. -/
theorem sosGrouping_innerMatches_of_componentMatches
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ) (hH : h.intermediate = k.intermediate)
    (hm : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      ∃ D : (historyOverlapGraph k).ConnectedComponent,
        (sosGrouping_componentHistory h C).1 = (sosGrouping_componentHistory k D).1)
    (g : HistoryInnerDefect h) : ∃ e : HistoryInnerDefect k, HEq g.1 e.1 := by
  let C := (historyOverlapGraph h).connectedComponentMk (Sum.inr g)
  let gi : SosSelectedInnerIndex h (fun D => D = C) := ⟨g, rfl⟩
  let s := sosSelectedInnerRebaseIndex h (fun D => D = C) gi
  obtain ⟨D, hCD⟩ := hm C
  have hp : (s.support, s.configuration) ∈ sosGrouping_innerStateData
      (sosGrouping_componentHistory h C).1 := by
    exact ⟨⟨s, Finset.mem_image.mpr ⟨gi, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  rw [congrArg sosGrouping_innerStateData hCD] at hp
  obtain ⟨⟨d, hd⟩, hdata⟩ := hp
  obtain ⟨ei, -, hed⟩ := Finset.mem_image.mp hd
  subst d
  refine ⟨ei.1, ?_⟩
  have hs : g.1.support = ei.1.1.support := (congrArg Prod.fst hdata).symm
  have hcfg := congrArg Prod.snd hdata
  apply sosGrouping_innerDefect_heq_of_supported_values hH _ _ hs
  intro c hc
  have hec : axisPlanePoint 1 c ∈ axisSupportLift 1 ei.1.1.support := hs ▸ hc
  calc
    g.1.configuration c = s.configuration c :=
      (sosSelectedInnerRebaseIndex_eq_on_support h (fun E => E = C) gi c hc).symm
    _ = (sosSelectedInnerRebaseIndex k (fun E => E = D) ei).configuration c :=
      (congrFun hcfg c).symm
    _ = ei.1.1.configuration c :=
      sosSelectedInnerRebaseIndex_eq_on_support k (fun E => E = D) ei c hec

/-- The canonical isolated component histories determine the original history uniquely.
This is uniqueness of states as well as of footprint labels (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosGrouping_history_eq_of_componentMatches
    (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hm : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      ∃ D : (historyOverlapGraph k).ConnectedComponent,
        (sosGrouping_componentHistory h C).1 = (sosGrouping_componentHistory k D).1)
    (hn : ∀ D : (historyOverlapGraph k).ConnectedComponent,
      ∃ C : (historyOverlapGraph h).ConnectedComponent,
        (sosGrouping_componentHistory k D).1 = (sosGrouping_componentHistory h C).1) : h = k := by
  have hsub (h k : twoStepHistory n Θ₁ Θ₂ φ hφ)
      (hm : ∀ C : (historyOverlapGraph h).ConnectedComponent,
        ∃ D : (historyOverlapGraph k).ConnectedComponent,
          (sosGrouping_componentHistory h C).1 = (sosGrouping_componentHistory k D).1) :
      h.outerDefects ⊆ k.outerDefects := by
    intro d hd
    let C := (historyOverlapGraph h).connectedComponentMk (Sum.inl ⟨d, hd⟩)
    have hmem : d ∈ (sosGrouping_componentHistory h C).1.outerDefects :=
      Finset.mem_filter.mpr ⟨hd, hd, rfl⟩
    obtain ⟨D, he⟩ := hm C
    rw [congrArg twoStepHistory.outerDefects he] at hmem
    exact (Finset.mem_filter.mp hmem).1
  have ho := Finset.Subset.antisymm (hsub h k hm) (hsub k h hn)
  have hH : h.intermediate = k.intermediate := h.intermediateIsPatch.trans
    ((sosGrouping_axisPatch_congr _ _ _ _ ho).trans k.intermediateIsPatch.symm)
  apply sosGrouping_history_ext h k ho hH
  apply sosGrouping_innerFamily_heq_of_stateMatches hH
  · intro d hd
    obtain ⟨e, he⟩ := sosGrouping_innerMatches_of_componentMatches h k hH hm ⟨d, hd⟩
    exact ⟨e.1, e.2, he⟩
  · intro e he
    obtain ⟨d, hd⟩ := sosGrouping_innerMatches_of_componentMatches k h hH.symm hn ⟨e, he⟩
    exact ⟨d.1, d.2, hd.symm⟩

/-- Forget only the footprint labels of a decorated collection, retaining its actual states. -/
def sosGrouping_collectionHistorySet {W : Set (SosExpansionPlaquette φ hφ)}
    (p : SosGroupingDecoratedCollection W) : Set (twoStepHistory n Θ₁ Θ₂ φ hφ) :=
  Set.range (fun P : p.1.1 => (p.2 P).1)

theorem sosGrouping_decompose_historySet
    (W : Set (SosExpansionPlaquette φ hφ))
    (h : {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosRestrictedHistoryAllowed φ hφ W h}) :
    sosGrouping_collectionHistorySet (sosGrouping_decompose W h) =
      Set.range (fun C : (historyOverlapGraph h.1).ConnectedComponent =>
        (sosGrouping_componentHistory h.1 C).1) := by
  let e := sosGrouping_footprintIndexEquiv h.1 W h.2
  ext H
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨e.symm P, hP⟩
  · rintro ⟨C, hC⟩
    refine ⟨e C, ?_⟩
    change (sosGrouping_componentHistory h.1 (e.symm (e C))).1 = H
    rw [e.symm_apply_apply]
    exact hC

/-- Forward grouping is injective: no histories or internal decompositions are counted twice. -/
theorem sosGrouping_decompose_injective (W : Set (SosExpansionPlaquette φ hφ)) :
    Function.Injective (sosGrouping_decompose W) := by
  intro h k he
  have hs := congrArg sosGrouping_collectionHistorySet he
  rw [sosGrouping_decompose_historySet, sosGrouping_decompose_historySet] at hs
  apply Subtype.ext
  apply sosGrouping_history_eq_of_componentMatches h.1 k.1
  · intro C
    have hm : (sosGrouping_componentHistory h.1 C).1 ∈
        Set.range (fun D => (sosGrouping_componentHistory k.1 D).1) :=
      hs ▸ ⟨C, rfl⟩
    obtain ⟨D, hD⟩ := hm
    exact ⟨D, hD.symm⟩
  · intro D
    have hm : (sosGrouping_componentHistory k.1 D).1 ∈
        Set.range (fun C => (sosGrouping_componentHistory h.1 C).1) :=
      hs.symm ▸ ⟨D, rfl⟩
    obtain ⟨C, hC⟩ := hm
    exact ⟨C, hC.symm⟩

end TiltedIsing.Impl.Sos

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionSection
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
import TiltedIsing.Impl.RG.RenormalizedTreeFields
import Mathlib.Tactic

/-! # Saturation of the contracted slots in a quartic correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- At degree four, the compatible history of a tagged quartic and its
quadratic compensators uses each original internal slot exactly once.
At each child, its Wick degree plus the number of receiving slots is
its input degree. The distinction between original slots persists when
physical data coincide. -/
theorem physicalT3_taggedQuartic_degree_add_receiving
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (v : Fin (n+1)) :
    jetKernelOneStepWickDegree S v +
      Nat.card {i : Fin 4 // a.owner (Fin.natAdd (q+q) i) = v} = (a.words v).length := by
  have hq := (physicalT3_taggedQuartic_pairs_and_residual_of_childDegrees a tag hlen hS).1
  have hs : S.toList.length = q := by
    have hcard := wickSpanningTrees_card hS
    rw [Fintype.card_fin] at hcard
    simpa [Finset.length_toList, hq] using Nat.add_right_cancel hcard
  let p := jetKernelOneStepHistoryPairedAssignment S.toList a.blackVertex a.whiteVertex h
  let f := jetKernelOneStepPairedIncidence S.toList.get a.blackVertex a.whiteVertex p
  have hInj : Function.Injective f :=
    jetKernelOneStep_paired_incidence_injective S.toList.get a.blackVertex a.whiteVertex p
  have hSurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInj, by simp [hs, mul_two]⟩).2
  let E := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have howner (x : Fin S.toList.length × Bool) :
      Sum.elim a.blackVertex a.whiteVertex (E x) = jetKernelOneStepIncidenceVertex S.toList.get x :=
    jetKernelOneStep_paired_incidence_vertex S.toList.get a.blackVertex a.whiteVertex p x
  have hc : jetKernelOneStepWickDegree S v =
      Nat.card {i : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex i = v} := by
    rw [← jetKernelOneStep_wick_incidence_card]
    exact Nat.card_congr (Equiv.subtypeEquiv E (fun x => by rw [howner]))
  let split : (Fin q ⊕ Fin q) ⊕ Fin 4 ≃ Fin (q+q+4) :=
    (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv
  let owner := Sum.elim (Sum.elim a.blackVertex a.whiteVertex)
    (fun i : Fin 4 => a.owner (Fin.natAdd (q+q) i))
  have hsplit (i : (Fin q ⊕ Fin q) ⊕ Fin 4) : owner i = a.owner (split i) := by
    rcases i with (i | i) | i <;> rfl
  let whole : {i : (Fin q ⊕ Fin q) ⊕ Fin 4 // owner i = v} ≃
      {i : Fin (q+q+4) // a.owner i = v} :=
    Equiv.subtypeEquiv split (fun i => by rw [hsplit])
  let e : Fin (a.words v).length ≃ {i : Fin (q+q+4) // a.owner i = v} :=
    Equiv.ofBijective (fun j => ⟨(a.words v).get j, a.support v _ (List.get_mem _ j)⟩) (by
      constructor
      · intro j k hj
        exact (a.word_nodup v).injective_get (congrArg Subtype.val hj)
      · rintro ⟨i, hi⟩
        subst v
        exact ⟨a.wordSlot i, Subtype.ext (a.get_wordSlot i)⟩)
  rw [hc, ← Nat.card_sum]
  calc
    _ = Nat.card {i : (Fin q ⊕ Fin q) ⊕ Fin 4 // owner i = v} :=
      Nat.card_congr Equiv.subtypeSum.symm
    _ = Nat.card (Fin (a.words v).length) := Nat.card_congr (whole.trans e.symm)
    _ = (a.words v).length := Nat.card_fin _

/-- Every nonprimitive vertex of a tagged degree-four correction has
Wick degree at most two. The primitive has at most four incident edges. -/
theorem physicalT3_taggedQuartic_wickDegree_le
    {n q : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (v : Fin (n+1)) :
    jetKernelOneStepWickDegree S v ≤ if v = tag then 4 else 2 := by
  rw [← hlen v, ← physicalT3_taggedQuartic_degree_add_receiving a tag hlen hS h v]
  exact Nat.le_add_right _ _

/-- For a positive correction order, every quadratic child either
terminates a chain with one receiving slot, or continues a chain with
both slots contracted. -/
theorem physicalT3_taggedQuartic_quadratic_degree_cases
    {n q : ℕ} (hn : 0 < n) (a : GaussianOccurrenceFamily (Fin (n+1)) (q+q+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    {S : Finset (ForestPair (Fin (n+1)))} (hS : S ∈ wickSpanningTrees)
    (h : JetKernelOneStepCompatibleHistories S.toList a.blackVertex a.whiteVertex)
    (v : Fin (n+1)) (hv : v ≠ tag) :
    let recv := Nat.card {i : Fin 4 // a.owner (Fin.natAdd (q+q) i) = v}
    (jetKernelOneStepWickDegree S v = 1 ∧ recv = 1) ∨
      (jetKernelOneStepWickDegree S v = 2 ∧ recv = 0) := by
  intro recv
  have total := physicalT3_taggedQuartic_degree_add_receiving a tag hlen hS h v
  rw [hlen, ite_eq_right hv] at total
  have verticesNontrivial : Nontrivial (Fin (n+1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have pos : 0 < jetKernelOneStepWickDegree S v :=
    (wickSpanningTrees_isTree hS).preconnected.degree_pos_of_nontrivial v
  change jetKernelOneStepWickDegree S v + recv = 2 at total
  omega

end TiltedIsing.Impl.RG.Packet3

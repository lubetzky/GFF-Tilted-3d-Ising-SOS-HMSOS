-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairings
import Mathlib.Data.List.Perm.Basic

/-! # Fast slot incidence in the second-shell mixed-color cancellation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

/-- The signed Pfaffian expansion uses each occurrence of the supplied
fast word exactly once. The order of the pair ends is kept for the sign. -/
theorem pfaffianTerms_slots_perm {α : Type*} (fuel : ℕ) (l : List α)
    (t : ℂ × List (α × α)) (ht : t ∈ pfaffianTerms fuel l) :
    (t.2.flatMap fun e => [e.1, e.2]).Perm l := by
  induction fuel generalizing l t with
  | zero =>
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp ht
      exact List.Perm.nil
    | cons a rest => exact (List.not_mem_nil ht).elim
  | succ fuel ih =>
    cases l with
    | nil =>
      obtain rfl := List.mem_singleton.mp ht
      exact List.Perm.nil
    | cons a rest =>
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      have hp := ih (rest.eraseIdx i.val) u hu
      have hr : (rest.get i :: rest.eraseIdx i.val).Perm rest :=
        List.getElem_cons_eraseIdx_perm i.isLt
      exact (hp.cons (rest.get i)).trans hr |>.cons a

/-- Every line of a Pfaffian term has both of its slots in the original
fast complement. -/
theorem pfaffianTerms_pair_mem {α : Type*} {fuel : ℕ} {l : List α}
    {t : ℂ × List (α × α)} (ht : t ∈ pfaffianTerms fuel l)
    {e : α × α} (he : e ∈ t.2) : e.1 ∈ l ∧ e.2 ∈ l := by
  have hp := pfaffianTerms_slots_perm fuel l t ht
  exact ⟨hp.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
    hp.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩

private theorem uniquePair_of_nodup_ends {α : Type*} (pairs : List (α × α))
    (h : (pairs.flatMap fun e => [e.1, e.2]).Nodup) (b : α) :
    ∀ e ∈ pairs, ∀ f ∈ pairs, (b = e.1 ∨ b = e.2) → (b = f.1 ∨ b = f.2) → e = f := by
  induction pairs with
  | nil => simp
  | cons g pairs ih =>
    simp only [List.flatMap_cons] at h
    have hh := List.nodup_append'.mp h
    have hmem (e : α × α) (he : e ∈ pairs) (hb : b = e.1 ∨ b = e.2) :
        b ∈ pairs.flatMap (fun e => [e.1, e.2]) :=
      List.mem_flatMap.mpr ⟨e, he, by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hb⟩
    intro e he f hf hbe hbf
    rcases List.mem_cons.mp he with rfl | heTail
    · rcases List.mem_cons.mp hf with rfl | hfTail
      · rfl
      · exact (hh.2.2 (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hbe)
          (hmem f hfTail hbf)).elim
    · rcases List.mem_cons.mp hf with rfl | hfTail
      · exact (hh.2.2 (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hbf)
          (hmem e heTail hbe)).elim
      · exact ih hh.2.1 e heTail f hfTail hbe hbf

/-- A particular fast slot participates in exactly one pairing edge.
This lets a translated bilinear be tested with the line or wave
incident to each of its two slots kept explicit. -/
theorem pfaffianTerms_unique_pair {α : Type*} {fuel : ℕ} {l : List α}
    {t : ℂ × List (α × α)} (ht : t ∈ pfaffianTerms fuel l)
    (hl : l.Nodup) {b : α} (hb : b ∈ l) :
    ∃! e, e ∈ t.2 ∧ (b = e.1 ∨ b = e.2) := by
  have hp := pfaffianTerms_slots_perm fuel l t ht
  obtain ⟨e, he, hbe⟩ := List.mem_flatMap.mp (hp.mem_iff.mpr hb)
  have he' : b = e.1 ∨ b = e.2 := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hbe
  refine ⟨e, ⟨he, he'⟩, fun f hf => ?_⟩
  exact uniquePair_of_nodup_ends _ (hp.nodup_iff.mpr hl) b f hf.1 e he hf.2 he'

/-- A nontrivial connected pairing cannot leave a child entirely slow.
This rules out the zero-fast case of an inherited mixed-color bilinear. -/
theorem pfaffianTerms_exists_fast_of_connected {α : Type*} {s : ℕ}
    (hs : 0 < s) (vertex : α → Fin (s + 1)) {fuel : ℕ} {l : List α}
    {t : ℂ × List (α × α)} (ht : t ∈ pfaffianTerms fuel l)
    (hc : (pairingGraph vertex t.2).reachableSetoid = ⊤) (i : Fin (s + 1)) :
    ∃ a ∈ l, vertex a = i := by
  let G := pairingGraph vertex t.2
  have hcard : 1 < Fintype.card (Fin (s + 1)) := by simpa using hs
  let finiteVertices : Nontrivial (Fin (s + 1)) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨j, hij⟩ := exists_ne i
  have hreach : G.Reachable i j := by
    change G.reachableSetoid i j
    rw [hc]
    trivial
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact (hij rfl).elim
  | cons h _ =>
    obtain ⟨e, he, hends | hends⟩ := pairingGraph_adj_mem vertex t.2 h
    · exact ⟨e.1, (pfaffianTerms_pair_mem ht he).1, hends.1.symm⟩
    · exact ⟨e.2, (pfaffianTerms_pair_mem ht he).2, hends.1.symm⟩

/-- In a branching fast parent a child with both occurrences slow
has zero connected contribution before summing its translation. -/
theorem planeGroupedConnectedPfaffian_eq_zero_of_no_fast_child
    {α : Type*} {s : ℕ} (hs : 0 < s) (C : GMT17Native.Leg → GMT17Native.Leg → ℂ)
    (vertex : α → Fin (s + 1)) (fast : List α) (F : α → GMT17Native.PlaneField)
    (i : Fin (s + 1)) (hi : ∀ a ∈ fast, vertex a ≠ i) :
    GMT17Native.planeGroupedConnectedPfaffian C vertex fast F = 0 := by
  rw [planeGroupedConnectedPfaffian_eq_connected_terms]
  apply List.sum_eq_zero
  intro term h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  have hn : (pairingGraph vertex t.2).reachableSetoid ≠ ⊤ := by
    intro hc
    obtain ⟨a, ha, he⟩ := pfaffianTerms_exists_fast_of_connected hs vertex ht hc i
    exact hi a ha he
  exact ite_eq_right hn

end TiltedIsing.Impl.Reference.GMT17Printed

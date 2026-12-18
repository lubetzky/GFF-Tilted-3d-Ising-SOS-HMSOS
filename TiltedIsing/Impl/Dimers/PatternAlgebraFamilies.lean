-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraBerezin
import Mathlib.Tactic

/-!
# Pattern families and surviving insertions

The regrouping by perfect matching in the proof of Lemma 4.2 [`lem:pattern-algebra`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann

/-- The fixed ordered list of patterns selected by a finite family. -/
noncomputable def bipartiteFamilyList {n : ℕ} {G : FiniteBipartiteGraph n}
    (C : Finset (BipartitePattern G)) : List (BipartitePattern G) :=
  (Finset.univ : Finset (BipartitePattern G)).toList.filter fun P => P ∈ C

/-- Membership of the ordered family is membership of its indexing finite set. -/
@[simp] theorem mem_bipartiteFamilyList {n : ℕ} {G : FiniteBipartiteGraph n}
    (C : Finset (BipartitePattern G)) (P : BipartitePattern G) :
    P ∈ bipartiteFamilyList C ↔ P ∈ C := by
  classical
  simp [bipartiteFamilyList]

/-- A family lists each selected pattern exactly once. -/
theorem bipartiteFamilyList_nodup {n : ℕ} {G : FiniteBipartiteGraph n}
    (C : Finset (BipartitePattern G)) : (bipartiteFamilyList C).Nodup := by
  classical
  exact List.Nodup.filter _ (Finset.nodup_toList _)

/-- The edge list of a family retains multiplicities between different patterns. -/
noncomputable def bipartiteFamilyEdges {n : ℕ} {G : FiniteBipartiteGraph n}
    (C : Finset (BipartitePattern G)) : List (Fin n × Fin n) :=
  (bipartiteFamilyList C).flatMap fun P => P.1.toList

/-- Individual partial matchings have no repeated black indices. -/
theorem bipartitePattern_black_nodup {n : ℕ} {G : FiniteBipartiteGraph n}
    (P : BipartitePattern G) : (P.1.toList.map Prod.fst).Nodup := by
  apply (List.nodup_map_iff_inj_on (Finset.nodup_toList P.1)).mpr
  intro e he f hf h
  exact P.2.2.2.1 e (Finset.mem_toList.mp he) f (Finset.mem_toList.mp hf) h

/-- Within one permutation matching, disjoint black endpoints are equivalent to disjoint
vertex support, since white endpoints are determined injectively by the black endpoints. -/
theorem bipartitePatterns_disjoint_iff_black {n : ℕ} {G : FiniteBipartiteGraph n}
    (P Q : BipartitePattern G) (σ : Equiv.Perm (Fin n))
    (hP : ∀ e ∈ P.1, σ e.1 = e.2) (hQ : ∀ e ∈ Q.1, σ e.1 = e.2) :
    BipartitePatternsVertexDisjoint P Q ↔
      List.Disjoint (P.1.toList.map Prod.fst) (Q.1.toList.map Prod.fst) := by
  classical
  constructor
  · intro hd b hb hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    obtain ⟨f, hf, hfb⟩ := List.mem_map.mp hc
    apply Finset.disjoint_left.mp hd
      (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e, Finset.mem_toList.mp he, rfl⟩))
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨f, Finset.mem_toList.mp hf, congrArg Sum.inl hfb⟩)
  · intro hd
    apply Finset.disjoint_left.mpr
    intro v hv hw
    rcases Finset.mem_union.mp hv with hv | hv <;>
      rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp hw
      exact hd (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
        (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, Sum.inl.inj hfe⟩)
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, _, hfe⟩ := Finset.mem_image.mp hw
      cases hfe
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, _, hfe⟩ := Finset.mem_image.mp hw
      cases hfe
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp hw
      have hblack : f.1 = e.1 := σ.injective <| by
        rw [hP e he, hQ f hf, Sum.inr.inj hfe]
      exact hd (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩)
        (List.mem_map.mpr ⟨f, Finset.mem_toList.mpr hf, hblack⟩)

/-- The insertion survival test is exactly the disjoint-family condition of `F(M)`. -/
theorem bipartiteFamilyEdges_survival_iff {n : ℕ} {G : FiniteBipartiteGraph n}
    (C : Finset (BipartitePattern G)) (M : BipartitePerfectMatching G) :
    ((bipartiteFamilyEdges C).map Prod.fst).Nodup ∧
        (∀ e ∈ bipartiteFamilyEdges C, M.1 e.1 = e.2) ↔
      IsAllowedBipartitePatternFamily M C := by
  classical
  have hcontain : (∀ e ∈ bipartiteFamilyEdges C, M.1 e.1 = e.2) ↔
      ∀ P ∈ C, PatternContainedInMatching P M := by
    constructor
    · intro h P hP e he
      exact h e (List.mem_flatMap.mpr
        ⟨P, (mem_bipartiteFamilyList C P).mpr hP, Finset.mem_toList.mpr he⟩)
    · intro h e he
      obtain ⟨P, hP, heP⟩ := List.mem_flatMap.mp he
      exact h P ((mem_bipartiteFamilyList C P).mp hP) e (Finset.mem_toList.mp heP)
  rw [hcontain]
  constructor
  · rintro ⟨hnd, hc⟩ P hPC
    refine ⟨hc P hPC, ?_⟩
    have hpw := (List.nodup_flatMap.mp (show
      ((bipartiteFamilyList C).flatMap fun P => P.1.toList.map Prod.fst).Nodup by
        simpa [bipartiteFamilyEdges, List.map_flatMap] using hnd)).2
    intro Q hQC hPQ
    apply (bipartitePatterns_disjoint_iff_black P Q M.1 (hc P hPC) (hc Q hQC)).mpr
    exact hpw.forall (by simpa using hPC) (by simpa using hQC) hPQ
  · intro hc
    refine ⟨?_, fun P hP => (hc P hP).1⟩
    simp only [bipartiteFamilyEdges, List.map_flatMap]
    apply List.nodup_flatMap.mpr
    refine ⟨fun P _ => bipartitePattern_black_nodup P, ?_⟩
    apply (bipartiteFamilyList_nodup C).imp_of_mem
    intro P Q hP hQ hne
    have hPC : P ∈ C := by simpa using hP
    have hQC : Q ∈ C := by simpa using hQ
    exact (bipartitePatterns_disjoint_iff_black P Q M.1
      (hc P hPC).1 (hc Q hQC).1).mp ((hc P hPC).2 Q hQC hne)

end TiltedIsing.Impl.Dimers

end

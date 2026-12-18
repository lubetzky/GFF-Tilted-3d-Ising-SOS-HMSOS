-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicSixMatchings
public import TiltedIsing.Impl.Lozenge.TorusPatternCount

/-!
# Actual patterns in periodic matching fibers

The pattern-to-matching map required in the proof of Lemma 3.9 [`lem:periodic-unions`], on the existing
unordered quotient-lozenge carrier. The inverse recovers every lozenge.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph

variable {L : AddSubgroup HexCoord}

noncomputable local instance : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Perfect matchings of the actual quotient support. -/
abbrev PeriodicSupportMatching (V : Finset (QuotientHexVertex L)) :=
  {M : ((quotientHoneycomb L).induce (V : Set _)).Subgraph // M.IsPerfectMatching}

/-- A lozenge pattern on an exactly prescribed elementary-triangle support,
§3.1.2 [`sec:fattening`]. Connectivity of each separate class is not required. -/
abbrev PeriodicPatternOnSupport (V : Finset (QuotientHexVertex L)) :=
  {P : Finset (Sym2 (QuotientHexVertex L)) // TorusPatterns.IsLozengeMatching P ∧ TorusPatterns.lozengePatternSupport P = V}

/-- A finite lozenge pattern as a spanning subgraph of its triangle support,
§3.1.2 [`sec:fattening`]. -/
def periodicPatternGraph {V : Finset (QuotientHexVertex L)} (P : PeriodicPatternOnSupport V) :
    ((quotientHoneycomb L).induce (V : Set _)).Subgraph where
  verts := Set.univ
  Adj v w := s(v.val, w.val) ∈ P.val
  adj_sub := fun h => P.property.1.1 _ h
  symm := ⟨by intro v w h; simpa only [Sym2.eq_swap] using h⟩
  edge_vert := fun _ => Set.mem_univ _

/-- Every supported triangle has precisely its original lozenge mate. -/
theorem periodicPatternGraph_perfect {V : Finset (QuotientHexVertex L)}
    (P : PeriodicPatternOnSupport V) : (periodicPatternGraph P).IsPerfectMatching := by
  classical
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro v
  have hv : v.val ∈ TorusPatterns.lozengePatternSupport P.val := by rw [P.property.2]; exact v.property
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve)
  have he' : s(v.val, w) ∈ P.val := by simpa [heq] using he
  have hw : w ∈ V := by
    rw [← P.property.2]
    exact Finset.mem_biUnion.mpr ⟨s(v.val, w), he', by simp⟩
  refine ⟨⟨w, hw⟩, he', ?_⟩
  intro u hu
  apply Subtype.ext
  have hs : s(v.val, u.val) = s(v.val, w) := by
    by_contra hn
    have hd := P.property.1.2 _ hu _ he' hn
    have h₁ : v.val ∈ s(v.val, u.val).toFinset := by simp
    have h₂ : v.val ∈ s(v.val, w).toFinset := by simp
    exact Finset.disjoint_left.mp hd h₁ h₂
  rcases Sym2.eq_iff.mp hs with h | h
  · exact h.2
  · exact h.2.trans h.1

/-- The concrete pattern-to-matching map used in §3.1.2 [`sec:fattening`]. -/
def periodicPatternMatching {V : Finset (QuotientHexVertex L)} (P : PeriodicPatternOnSupport V) :
    PeriodicSupportMatching V :=
  ⟨periodicPatternGraph P, periodicPatternGraph_perfect P⟩

/-- Recovering the actual honeycomb lozenges from a supported matching,
§3.1.2 [`sec:fattening`]. The finite pair enumeration only implements the existing edge carrier. -/
noncomputable def periodicMatchingPattern {V : Finset (QuotientHexVertex L)}
    (M : PeriodicSupportMatching V) : Finset (Sym2 (QuotientHexVertex L)) := by
  classical
  exact ((Finset.univ : Finset ({v // v ∈ V} × {v // v ∈ V})).filter
    (fun e => M.val.Adj e.1 e.2)).image (fun e => s(e.1.val, e.2.val))

/-- The matching fiber retains the whole lozenge pattern, not just its support. -/
@[simp] theorem periodicMatchingPattern_patternMatching {V : Finset (QuotientHexVertex L)}
    (P : PeriodicPatternOnSupport V) :
    periodicMatchingPattern (periodicPatternMatching P) = P.val := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨⟨v, w⟩, h, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp h).2
  · intro he
    induction e using Sym2.ind with
    | _ v w =>
      have hv : v ∈ V := by
        rw [← P.property.2]
        exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
      have hw : w ∈ V := by
        rw [← P.property.2]
        exact Finset.mem_biUnion.mpr ⟨s(v, w), he, by simp⟩
      exact Finset.mem_image.mpr ⟨(⟨v, hv⟩, ⟨w, hw⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩

/-- Fixed-support patterns inject into the previously counted matching carrier. -/
theorem periodicPatternMatching_injective (V : Finset (QuotientHexVertex L)) :
    Function.Injective (periodicPatternMatching (V := V)) := by
  intro P Q h
  apply Subtype.ext
  simpa using congrArg periodicMatchingPattern h

/-- The unique matched neighbour of a supported quotient triangle. -/
noncomputable def periodicMatchingMate {V : Finset (QuotientHexVertex L)}
    (M : PeriodicSupportMatching V) (v : V) : V :=
  ((Subgraph.isPerfectMatching_iff.mp M.property) v).choose

/-- The chosen neighbour belongs to the actual matching. -/
theorem periodicMatchingMate_adj {V : Finset (QuotientHexVertex L)}
    (M : PeriodicSupportMatching V) (v : V) :
    M.val.Adj v (periodicMatchingMate M v) :=
  ((Subgraph.isPerfectMatching_iff.mp M.property) v).choose_spec.1

/-- One of the three existing quotient-neighbour indices at each triangle
records the remainder matching (the proof of Lemma 3.9 [`lem:periodic-unions`]). This deliberately redundant
code costs only an absolute factor in the entropy exponent. -/
noncomputable def periodicRemainderMatchingCode {V : Finset (QuotientHexVertex L)}
    (M : PeriodicSupportMatching V) : V → Fin 3 :=
  fun v => TorusPatterns.quotientEdgeChoice v.val (periodicMatchingMate M v).val

/-- The remainder code recovers every matching edge. -/
theorem periodicRemainderMatchingCode_injective (V : Finset (QuotientHexVertex L)) :
    Function.Injective (periodicRemainderMatchingCode (V := V)) := by
  intro M N h
  have hmate (v : V) : periodicMatchingMate M v = periodicMatchingMate N v := by
    apply Subtype.ext
    have hM := TorusPatterns.quotientNeighbor_eq_of_adj v.val
      (periodicMatchingMate M v).val (M.val.adj_sub (periodicMatchingMate_adj M v))
    have hN := TorusPatterns.quotientNeighbor_eq_of_adj v.val
      (periodicMatchingMate N v).val (N.val.adj_sub (periodicMatchingMate_adj N v))
    have hc := congrFun h v
    change TorusPatterns.quotientEdgeChoice v.val (periodicMatchingMate M v).val =
      TorusPatterns.quotientEdgeChoice v.val (periodicMatchingMate N v).val at hc
    rw [hc] at hM
    exact hM.symm.trans hN
  apply Subtype.ext
  apply Subgraph.ext
  · rw [M.property.2.verts_eq_univ, N.property.2.verts_eq_univ]
  · funext v w
    apply propext
    constructor
    · intro hw
      have he := M.property.1.eq_of_adj_left hw (periodicMatchingMate_adj M v)
      rw [he, hmate]
      exact periodicMatchingMate_adj N v
    · intro hw
      have he := N.property.1.eq_of_adj_left hw (periodicMatchingMate_adj N v)
      rw [he, ← hmate]
      exact periodicMatchingMate_adj M v

/-- The arbitrary remainder costs at most three choices per triangle,
independently of torus topology (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem periodicRemainderMatching_count (V : Finset (QuotientHexVertex L)) :
    Nat.card (PeriodicSupportMatching V) ≤ 3 ^ V.card := by
  classical
  have hi := Nat.card_le_card_of_injective _ (periodicRemainderMatchingCode_injective V)
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_coe] using hi

end TiltedIsing.Impl.Lozenge

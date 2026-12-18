-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.LozengeNeighbor

public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Lozenge.Honeycomb

import Mathlib.Tactic

/-!
# Counting rooted planar lozenge patterns

The source defines a pattern as a finite connected patch of a lozenge tiling at
§1 [`sec:intro`]; the reference-footprint construction of tiling patterns is at
Definition 3.1 [`def:footprint`], and the rooted count is at §3.2.3 [`sec:sos-positive-expansion`]. A finite pattern is represented by its actual
finset of honeycomb edges (lozenges); its triangle support is the union of the endpoints of those
edges. This module treats the planar honeycomb only.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Combinatorics
open SimpleGraph

/-- Each triangle has at most three honeycomb neighbors. -/
private theorem ncard_range_le_three {α : Type} (f : Fin 3 → α) :
    (Set.range f).ncard ≤ 3 := by
  calc
    (Set.range f).ncard = (f '' (Set.univ : Set (Fin 3))).ncard := by
      congr 1
      ext x
      simp
    _ ≤ (Set.univ : Set (Fin 3)).ncard := Set.ncard_image_le
    _ = 3 := by simp

private theorem honeycomb_degree_le_three (v : HexVertex) : honeycomb.degree v ≤ 3 := by
  rcases v with ⟨p, color⟩
  cases color
  · change honeycomb.degree (whiteVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet, honeycomb_neighborSet_white]
    exact ncard_range_le_three _
  · change honeycomb.degree (blackVertex p) ≤ 3
    rw [← SimpleGraph.ncard_neighborSet, honeycomb_neighborSet_black]
    exact ncard_range_le_three _

/-- The elementary triangles covered by the lozenges in a finite edge pattern. -/
def lozengePatternSupport (P : Finset (Sym2 HexVertex)) : Finset HexVertex :=
  P.biUnion Sym2.toFinset

/-- A finite edge set is a partial lozenge matching when its edges lie in the honeycomb and no
two distinct lozenges share a triangle. -/
def IsLozengeMatching (P : Finset (Sym2 HexVertex)) : Prop :=
  (∀ e ∈ P, e ∈ honeycomb.edgeSet) ∧
    ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e.toFinset f.toFinset

/-- Connected patterns of `s` lozenges whose triangle support contains `root`. Connectivity is
connectivity of the induced honeycomb graph on the endpoint support
(§1 [`sec:intro`]; Definition 3.1 [`def:footprint`]; §3.2.3 [`sec:sos-positive-expansion`]). -/
def rootedLozengePatterns (root : HexVertex) (s : ℕ) : Set (Finset (Sym2 HexVertex)) :=
  {P | P.card = s ∧ IsLozengeMatching P ∧
    (honeycomb.induce (lozengePatternSupport P : Set HexVertex)).Connected ∧
    root ∈ lozengePatternSupport P}

/-- A partial matching covers exactly two new triangles per lozenge. -/
theorem lozengePatternSupport_card (P : Finset (Sym2 HexVertex)) (hP : IsLozengeMatching P) :
    (lozengePatternSupport P).card = 2 * P.card := by
  classical
  have hdisj : (P : Set (Sym2 HexVertex)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hef
    exact hP.2 e he f hf hef
  rw [lozengePatternSupport, Finset.card_biUnion hdisj]
  have hcard : ∀ e ∈ P, e.toFinset.card = 2 := by
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag e
      (honeycomb.not_isDiag_of_mem_edgeSet (hP.1 e he))
  calc
    (∑ e ∈ P, e.toFinset.card) = ∑ e ∈ P, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact hcard e he
    _ = 2 * P.card := by simp [mul_comm]

/-- A triangle in the support of a matching has its unique matched neighbor in that pattern. -/
private theorem patternMate_exists (P : Finset (Sym2 HexVertex)) (hP : IsLozengeMatching P)
    (v : HexVertex) (hv : v ∈ lozengePatternSupport P) :
    ∃ w, honeycomb.Adj v w ∧ s(v, w) ∈ P := by
  classical
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  rcases Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp hve) with ⟨w, heq⟩
  refine ⟨w, ?_, ?_⟩
  · have hedge : s(v, w) ∈ honeycomb.edgeSet := by simpa [heq] using hP.1 e he
    change honeycomb.Adj v w at hedge
    exact hedge
  · simpa [heq] using he

/-- A triangle cannot have two different matched neighbors in a partial lozenge matching. -/
private theorem patternMate_unique (P : Finset (Sym2 HexVertex)) (hP : IsLozengeMatching P)
    {v w w' : HexVertex} (hw : honeycomb.Adj v w) (hw' : honeycomb.Adj v w')
    (he : s(v, w) ∈ P) (he' : s(v, w') ∈ P) : w = w' := by
  classical
  have hEq : s(v, w) = s(v, w') := by
    by_contra hne
    have hdisj := hP.2 (s(v, w)) he (s(v, w')) he' hne
    have hvw : v ∈ (s(v, w)).toFinset := by simp [Sym2.mem_toFinset, Sym2.mem_iff]
    have hvw' : v ∈ (s(v, w')).toFinset := by simp [Sym2.mem_toFinset, Sym2.mem_iff]
    exact ((Finset.disjoint_left.mp hdisj) hvw) hvw'
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨_, hww⟩ | ⟨_, hwv⟩
  · exact hww
  · have hne : w ≠ v := by
      intro h
      subst w
      exact honeycomb.loopless.1 v hw
    exact (hne hwv).elim

/-- The unique neighbor matched to `v` by `P`. -/
private noncomputable def lozengePatternMate (P : Finset (Sym2 HexVertex))
    (hP : IsLozengeMatching P) (v : HexVertex) (hv : v ∈ lozengePatternSupport P) : HexVertex :=
  Classical.choose (patternMate_exists P hP v hv)

private theorem lozengePatternMate_spec (P : Finset (Sym2 HexVertex))
    (hP : IsLozengeMatching P) (v : HexVertex) (hv : v ∈ lozengePatternSupport P) :
    honeycomb.Adj v (lozengePatternMate P hP v hv) ∧
      s(v, lozengePatternMate P hP v hv) ∈ P :=
  Classical.choose_spec (patternMate_exists P hP v hv)

/-- Recover the opposite endpoint of an edge from its orientation at the triangle. -/
theorem lozengeNeighbor_eq_of_adj (v w : HexVertex) (hvw : honeycomb.Adj v w) :
    lozengeNeighbor v (edgeOrientation v w) = w := by
  rcases v with ⟨p, b⟩
  cases b
  · rcases (honeycomb_adj_white_iff p w).mp hvw with ⟨i, hi⟩
    subst w
    change blackVertex (honeycombWhiteNeighborCoord p
      (edgeOrientation (whiteVertex p) (blackVertex (honeycombWhiteNeighborCoord p i)))) = _
    rw [edgeOrientation_whiteNeighbor p i]
  · rcases (honeycomb_adj_black_iff p w).mp hvw with ⟨i, hi⟩
    subst w
    change whiteVertex (honeycombNeighborCoord p
      (edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i)))) = _
    rw [edgeOrientation_blackNeighbor p i]

/-- The orientation choice at every triangle records its matched lozenge. -/
private noncomputable def lozengePatternChoice (P : Finset (Sym2 HexVertex))
    (hP : IsLozengeMatching P) : {v : HexVertex // v ∈ lozengePatternSupport P} → Fin 3 :=
  fun v => edgeOrientation v.1 (lozengePatternMate P hP v.1 v.2)

/-- The finite graph of the triangle-to-orientation choice function. -/
private noncomputable def lozengePatternChoiceGraph (P : Finset (Sym2 HexVertex))
    (hP : IsLozengeMatching P) : Finset (HexVertex × Fin 3) :=
  Finset.univ.image fun v : {v : HexVertex // v ∈ lozengePatternSupport P} =>
    (v.1, lozengePatternChoice P hP v)

/-- All connected honeycomb triangle sets of size `n` containing the prescribed root. -/
private noncomputable def rootedTriangleAnimals (root : HexVertex) (n : ℕ) :
    Finset (Finset HexVertex) := by
  classical
  exact (connectedVertexSetsMeetingRoots_finite honeycomb {root} n).toFinset

private theorem rootedTriangleAnimals_card_le (root : HexVertex) (n : ℕ) :
    (rootedTriangleAnimals root n).card ≤ 3 ^ (2 * (n - 1)) := by
  classical
  have hfinite := connectedVertexSetsMeetingRoots_finite honeycomb {root} n
  have hcount := connectedSetCountOnRoots honeycomb 3 honeycomb_degree_le_three {root} n
  have hcard : (rootedTriangleAnimals root n).card =
      (connectedVertexSetsMeetingRoots honeycomb {root} n).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinite]
    simp [rootedTriangleAnimals]
  calc
    (rootedTriangleAnimals root n).card =
        (connectedVertexSetsMeetingRoots honeycomb {root} n).ncard := hcard
    _ ≤ ({root} : Finset HexVertex).card * 3 ^ (2 * (n - 1)) := hcount
    _ = 3 ^ (2 * (n - 1)) := by simp

private theorem rootedPatternSupport_mem (root : HexVertex) (s : ℕ)
    (P : Finset (Sym2 HexVertex)) (hP : P ∈ rootedLozengePatterns root s) :
    lozengePatternSupport P ∈ rootedTriangleAnimals root (2 * s) := by
  classical
  rcases hP with ⟨hsize, hmatch, hconn, hroot⟩
  have hcard : (lozengePatternSupport P).card = 2 * s := by
    rw [lozengePatternSupport_card P hmatch, hsize]
  have hfinite := connectedVertexSetsMeetingRoots_finite honeycomb {root} (2 * s)
  change lozengePatternSupport P ∈ hfinite.toFinset
  exact hfinite.mem_toFinset.mpr
    ⟨hcard, hconn, root, by simp, hroot⟩

/-- Every animal has at most three orientation choices at each of its triangles. -/
private noncomputable def rootedPatternOptions (root : HexVertex) (s : ℕ) :
    Finset (Σ A : Finset HexVertex, Finset (HexVertex × Fin 3)) := by
  classical
  exact Finset.sigma (rootedTriangleAnimals root (2 * s)) fun A =>
    (Finset.univ : Finset ({v : HexVertex // v ∈ A} → Fin 3)).image
      (fun f => Finset.univ.image fun v : {v : HexVertex // v ∈ A} => (v.1, f v))

private theorem rootedPatternOptions_card_le (root : HexVertex) (s : ℕ) :
    (rootedPatternOptions root s).card ≤
      (rootedTriangleAnimals root (2 * s)).card * 3 ^ (2 * s) := by
  classical
  rw [rootedPatternOptions, Finset.card_sigma]
  calc
    (∑ A ∈ rootedTriangleAnimals root (2 * s),
        ((Finset.univ : Finset ({v : HexVertex // v ∈ A} → Fin 3)).image
          (fun f => Finset.univ.image fun v : {v : HexVertex // v ∈ A} => (v.1, f v))).card) ≤
      ∑ A ∈ rootedTriangleAnimals root (2 * s), 3 ^ (2 * s) := by
        apply Finset.sum_le_sum
        intro A hA
        have hfinite := connectedVertexSetsMeetingRoots_finite honeycomb {root} (2 * s)
        have hA' : A ∈ connectedVertexSetsMeetingRoots honeycomb {root} (2 * s) :=
          hfinite.mem_toFinset.mp (by simpa [rootedTriangleAnimals] using hA)
        calc
          _ ≤ (Finset.univ : Finset ({v : HexVertex // v ∈ A} → Fin 3)).card :=
            Finset.card_image_le
          _ = 3 ^ (2 * s) := by simp [Fintype.card_fun, hA'.1]
    _ = (rootedTriangleAnimals root (2 * s)).card * 3 ^ (2 * s) := by simp

private noncomputable def rootedPatternEncodingOf (root : HexVertex) (s : ℕ)
    (P : Finset (Sym2 HexVertex)) (hP : P ∈ rootedLozengePatterns root s) :
    Σ A : Finset HexVertex, Finset (HexVertex × Fin 3) := by
  rcases hP with ⟨hsize, hmatch, hconn, hroot⟩
  exact ⟨lozengePatternSupport P, lozengePatternChoiceGraph P hmatch⟩

private noncomputable def rootedPatternEncoding (root : HexVertex) (s : ℕ)
    (P : Finset (Sym2 HexVertex)) :
    Σ A : Finset HexVertex, Finset (HexVertex × Fin 3) := by
  classical
  by_cases hP : P ∈ rootedLozengePatterns root s
  · exact rootedPatternEncodingOf root s P hP
  · exact ⟨∅, ∅⟩

private theorem rootedPatternEncoding_mem (root : HexVertex) (s : ℕ)
    (P : Finset (Sym2 HexVertex)) (hP : P ∈ rootedLozengePatterns root s) :
    rootedPatternEncoding root s P ∈ rootedPatternOptions root s := by
  classical
  have hcode : rootedPatternEncoding root s P = rootedPatternEncodingOf root s P hP := by
    simp [rootedPatternEncoding, hP]
  rw [hcode]
  apply Finset.mem_sigma.mpr
  refine ⟨rootedPatternSupport_mem root s P hP, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨lozengePatternChoice P hP.2.1, Finset.mem_univ _, rfl⟩

private theorem rootedPatternEncoding_injective (root : HexVertex) (s : ℕ) :
    Set.InjOn (rootedPatternEncoding root s)
      (rootedLozengePatterns root s) := by
  classical
  intro P hP Q hQ hcode
  have hcode' : rootedPatternEncodingOf root s P hP =
      rootedPatternEncodingOf root s Q hQ := by
    simpa [rootedPatternEncoding, hP, hQ] using hcode
  have hsupport : lozengePatternSupport P = lozengePatternSupport Q :=
    congrArg Sigma.fst hcode'
  have hchoiceGraph : lozengePatternChoiceGraph P hP.2.1 =
      lozengePatternChoiceGraph Q hQ.2.1 := congrArg Sigma.snd hcode'
  have hPmatch := hP.2.1
  have hQmatch := hQ.2.1
  have hchoiceAt {v : HexVertex} (hvP : v ∈ lozengePatternSupport P)
      (hvQ : v ∈ lozengePatternSupport Q) :
      edgeOrientation v (lozengePatternMate P hPmatch v hvP) =
        edgeOrientation v (lozengePatternMate Q hQmatch v hvQ) := by
    have hmemP : (v, edgeOrientation v (lozengePatternMate P hPmatch v hvP)) ∈
        lozengePatternChoiceGraph P hPmatch := by
      apply Finset.mem_image.mpr
      exact ⟨⟨v, hvP⟩, Finset.mem_univ _, rfl⟩
    have hmemQ : (v, edgeOrientation v (lozengePatternMate P hPmatch v hvP)) ∈
        lozengePatternChoiceGraph Q hQmatch := by rw [← hchoiceGraph]; exact hmemP
    rcases Finset.mem_image.mp hmemQ with ⟨u, hu, huEq⟩
    have huv : u.1 = v := congrArg Prod.fst huEq
    have huval : u = ⟨v, hvQ⟩ := Subtype.ext huv
    have horient := congrArg Prod.snd huEq
    rw [huval] at horient
    simpa [lozengePatternChoice] using horient.symm
  apply Finset.ext
  intro e
  constructor
  · intro he
    have heq : e = s(e.out.1, e.out.2) := e.out_eq.symm
    have hadj : honeycomb.Adj e.out.1 e.out.2 := by
      have hedge : s(e.out.1, e.out.2) ∈ honeycomb.edgeSet := by
        exact heq ▸ hPmatch.1 e he
      change honeycomb.Adj e.out.1 e.out.2 at hedge
      exact hedge
    have hvP : e.out.1 ∈ lozengePatternSupport P := by
      apply Finset.mem_biUnion.mpr
      exact ⟨e, he, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩
    have hvQ : e.out.1 ∈ lozengePatternSupport Q := by simpa [hsupport] using hvP
    have hmateP : lozengePatternMate P hPmatch e.out.1 hvP = e.out.2 :=
      (patternMate_unique (P := P) hPmatch (v := e.out.1) (w := e.out.2)
        (w' := lozengePatternMate P hPmatch e.out.1 hvP) hadj
        (lozengePatternMate_spec P hPmatch e.out.1 hvP).1
        (heq ▸ he)
        (lozengePatternMate_spec P hPmatch e.out.1 hvP).2).symm
    have horient := hchoiceAt hvP hvQ
    have hmateQ : lozengePatternMate Q hQmatch e.out.1 hvQ = e.out.2 := by
      have hQadj := (lozengePatternMate_spec Q hQmatch e.out.1 hvQ).1
      have hQneighbor := lozengeNeighbor_eq_of_adj e.out.1
        (lozengePatternMate Q hQmatch e.out.1 hvQ) hQadj
      have hPneighbor := lozengeNeighbor_eq_of_adj e.out.1 e.out.2 hadj
      calc
        lozengePatternMate Q hQmatch e.out.1 hvQ =
            lozengeNeighbor e.out.1 (edgeOrientation e.out.1
              (lozengePatternMate Q hQmatch e.out.1 hvQ)) := hQneighbor.symm
        _ = lozengeNeighbor e.out.1 (edgeOrientation e.out.1
              (lozengePatternMate P hPmatch e.out.1 hvP)) :=
          congrArg (lozengeNeighbor e.out.1) horient.symm
        _ = e.out.2 := by rw [hmateP]; exact hPneighbor
    have hQcontains := (lozengePatternMate_spec Q hQmatch e.out.1 hvQ).2
    exact heq.symm ▸ (hmateQ ▸ hQcontains)
  · intro he
    have heq : e = s(e.out.1, e.out.2) := e.out_eq.symm
    have hadj : honeycomb.Adj e.out.1 e.out.2 := by
      have hedge : s(e.out.1, e.out.2) ∈ honeycomb.edgeSet := by
        exact heq ▸ hQmatch.1 e he
      change honeycomb.Adj e.out.1 e.out.2 at hedge
      exact hedge
    have hvQ : e.out.1 ∈ lozengePatternSupport Q := by
      apply Finset.mem_biUnion.mpr
      exact ⟨e, he, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩
    have hvP : e.out.1 ∈ lozengePatternSupport P := by simpa [hsupport] using hvQ
    have horient := hchoiceAt hvP hvQ
    have hQneighbor := lozengeNeighbor_eq_of_adj e.out.1 e.out.2 hadj
    have hPadj := (lozengePatternMate_spec P hPmatch e.out.1 hvP).1
    have hQmate : lozengePatternMate Q hQmatch e.out.1 hvQ = e.out.2 :=
      (patternMate_unique (P := Q) hQmatch (v := e.out.1) (w := e.out.2)
        (w' := lozengePatternMate Q hQmatch e.out.1 hvQ) hadj
        (lozengePatternMate_spec Q hQmatch e.out.1 hvQ).1
        (heq ▸ he)
        (lozengePatternMate_spec Q hQmatch e.out.1 hvQ).2).symm
    have hPmate : lozengePatternMate P hPmatch e.out.1 hvP = e.out.2 := by
      have hPneighbor := lozengeNeighbor_eq_of_adj e.out.1
        (lozengePatternMate P hPmatch e.out.1 hvP) hPadj
      calc
        lozengePatternMate P hPmatch e.out.1 hvP =
            lozengeNeighbor e.out.1 (edgeOrientation e.out.1
              (lozengePatternMate P hPmatch e.out.1 hvP)) := hPneighbor.symm
        _ = lozengeNeighbor e.out.1 (edgeOrientation e.out.1
              (lozengePatternMate Q hQmatch e.out.1 hvQ)) :=
          congrArg (lozengeNeighbor e.out.1) horient
        _ = e.out.2 := by rw [hQmate]; exact hQneighbor
    have hPcontains := (lozengePatternMate_spec P hPmatch e.out.1 hvP).2
    exact heq.symm ▸ (hPmate ▸ hPcontains)

/-- Absolute planar rooted-pattern count. The declaration counts the edge-set patterns themselves;
the proof injects them into connected triangle animals with one of three orientation choices at
each triangle (§3.2.3 [`sec:sos-positive-expansion`]). -/
theorem rootedPatternCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (s : ℕ) (root : HexVertex),
      (rootedLozengePatterns root s).ncard ≤ C₀ ^ s := by
  refine ⟨729, by norm_num, ?_⟩
  intro s root
  let options := rootedPatternOptions root s
  have hmem : ∀ P ∈ rootedLozengePatterns root s,
      rootedPatternEncoding root s P ∈ options := by
    intro P hP
    exact rootedPatternEncoding_mem root s P hP
  have hinj : Set.InjOn (rootedPatternEncoding root s)
      (rootedLozengePatterns root s) := rootedPatternEncoding_injective root s
  have hcount := Set.ncard_le_ncard_of_injOn
    (rootedPatternEncoding root s) hmem hinj (Finset.finite_toSet options)
  have hcount' : (rootedLozengePatterns root s).ncard ≤
      (options : Set (Σ A : Finset HexVertex, Finset (HexVertex × Fin 3))).ncard := hcount
  have hanimal := rootedTriangleAnimals_card_le root (2 * s)
  have hexponent : 2 * (2 * s - 1) ≤ 4 * s := by omega
  have hpow : 3 ^ (2 * (2 * s - 1)) ≤ 3 ^ (4 * s) :=
    Nat.pow_le_pow_right (by norm_num) hexponent
  have hbound : options.card ≤ 3 ^ (4 * s) * 3 ^ (2 * s) := by
    calc
      options.card = (rootedPatternOptions root s).card := by simp [options]
      _ ≤ (rootedTriangleAnimals root (2 * s)).card * 3 ^ (2 * s) :=
        rootedPatternOptions_card_le root s
      _ ≤ 3 ^ (4 * s) * 3 ^ (2 * s) :=
        Nat.mul_le_mul_right _ (hanimal.trans hpow)
  calc
    (rootedLozengePatterns root s).ncard ≤
        (options : Set (Σ A : Finset HexVertex, Finset (HexVertex × Fin 3))).ncard := hcount'
    _ = options.card := by simp [options]
    _ ≤ 3 ^ (4 * s) * 3 ^ (2 * s) := hbound
    _ = 729 ^ s := by
      calc
        3 ^ (4 * s) * 3 ^ (2 * s) = 3 ^ (4 * s + 2 * s) := by rw [← pow_add]
        _ = 3 ^ (6 * s) := by congr 1 <;> omega
        _ = (3 ^ 6) ^ s := by rw [← pow_mul]
        _ = 729 ^ s := by norm_num

end TiltedIsing.Impl.Lozenge

end

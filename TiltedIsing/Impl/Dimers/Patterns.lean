-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TiltedIsing.Impl.Grassmann.Wick
public import TiltedIsing.Impl.Lozenge.SparseEntropy

import Mathlib.Tactic

/-!
# Finite honeycomb patterns and their polynomial

This file formalizes the finite-window version of the pattern definitions in
§4 [`sec:model-grassmann`]. A finite vertex set is the ambient window; every finite
pattern in the honeycomb graph is represented in any window containing its support.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open Filter

/-- The finite set of honeycomb triangles in a window. -/
abbrev RegionVertex (V : Finset HexVertex) := SupportVertex V

noncomputable instance regionVertexFintype (V : Finset HexVertex) : Fintype (RegionVertex V) :=
  Fintype.ofFinset V (by intro v; rfl)

/-- A black-to-white honeycomb edge whose two triangles lie in the finite window. -/
def IsDimerEdge {V : Finset HexVertex} (e : RegionVertex V × RegionVertex V) : Prop :=
  honeycomb.Adj e.1.1 e.2.1 ∧ e.1.1.2 = true ∧ e.2.1.2 = false

/-- Finite-window honeycomb edges, oriented from black to white. -/
abbrev DimerEdge (V : Finset HexVertex) :=
  {e : RegionVertex V × RegionVertex V // IsDimerEdge e}

noncomputable instance dimerEdgeFintype (V : Finset HexVertex) : Fintype (DimerEdge V) :=
  Fintype.ofFinite _

/-- The black triangle endpoint of an oriented dimer edge. -/
@[expose] def dimerEdgeBlack {V : Finset HexVertex} (e : DimerEdge V) : RegionVertex V := e.1.1

/-- The white triangle endpoint of an oriented dimer edge. -/
@[expose] def dimerEdgeWhite {V : Finset HexVertex} (e : DimerEdge V) : RegionVertex V := e.1.2

/-- Whether a dimer edge touches a given triangle. -/
@[expose] def dimerEdgeIncident {V : Finset HexVertex} (e : DimerEdge V) (v : RegionVertex V) : Prop :=
  dimerEdgeBlack e = v ∨ dimerEdgeWhite e = v

/-- The triangles covered by a finite edge set. -/
@[expose] def dimerEdgeSetSupport {V : Finset HexVertex} (E : Finset (DimerEdge V)) :
    Finset (RegionVertex V) :=
  E.image dimerEdgeBlack ∪ E.image dimerEdgeWhite

/-- Edge sets with no repeated black or white endpoints. -/
def IsPartialDimerMatching {V : Finset HexVertex} (E : Finset (DimerEdge V)) : Prop :=
  (∀ e ∈ E, ∀ f ∈ E, dimerEdgeBlack e = dimerEdgeBlack f → e = f) ∧
  (∀ e ∈ E, ∀ f ∈ E, dimerEdgeWhite e = dimerEdgeWhite f → e = f)

/-- A nonempty partial dimer matching whose triangle support is connected in the induced
honeycomb graph. This is the pattern carrier of §4 [`sec:model-grassmann`]. -/
def IsHoneycombPattern {V : Finset HexVertex} (E : Finset (DimerEdge V)) : Prop :=
  E.Nonempty ∧ IsPartialDimerMatching E ∧
    ((inducedHoneycomb V).induce (dimerEdgeSetSupport E : Set (RegionVertex V))).Connected

/-- A pattern in a finite honeycomb window. Its edges are its lozenges. -/
abbrev Pattern (V : Finset HexVertex) :=
  {E : Finset (DimerEdge V) // IsHoneycombPattern E}

noncomputable instance patternFintype (V : Finset HexVertex) : Fintype (Pattern V) :=
  Fintype.ofFinite _

/-- The number `|P|` of lozenges in a pattern. -/
@[expose] def patternSize {V : Finset HexVertex} (P : Pattern V) : ℕ := P.1.card

/-- The triangle support `S(P)`, namely the vertices covered by the pattern. -/
@[expose] def patternSupport {V : Finset HexVertex} (P : Pattern V) : Finset (RegionVertex V) :=
  dimerEdgeSetSupport P.1

/-- No triangle is covered by two different edges of a partial matching. -/
private theorem dimerEdgeBlack_injOn {V : Finset HexVertex} (P : Pattern V) :
    Set.InjOn dimerEdgeBlack (P.1 : Set (DimerEdge V)) := by
  intro e he f hf h
  exact P.2.2.1.1 e he f hf h

/-- No white triangle is covered by two different edges of a partial matching. -/
private theorem dimerEdgeWhite_injOn {V : Finset HexVertex} (P : Pattern V) :
    Set.InjOn dimerEdgeWhite (P.1 : Set (DimerEdge V)) := by
  intro e he f hf h
  exact P.2.2.1.2 e he f hf h

/-- A pattern has two distinct covered triangles for every lozenge, and different lozenges
cover disjoint triangles. Thus `|S(P)| = 2|P|` as in §4 [`sec:model-grassmann`]. -/
theorem patternSupport_card {V : Finset HexVertex} (P : Pattern V) :
    (patternSupport P).card = 2 * patternSize P := by
  classical
  have hdisj : Disjoint (P.1.image dimerEdgeBlack) (P.1.image dimerEdgeWhite) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨f, hf, h⟩
    have hblack : (dimerEdgeBlack e).1.2 = true := e.2.2.1
    have hwhite : (dimerEdgeWhite f).1.2 = false := f.2.2.2
    have hc : (dimerEdgeBlack e).1.2 = (dimerEdgeWhite f).1.2 :=
      congrArg (fun x : RegionVertex V => x.1.2) h.symm
    rw [hblack, hwhite] at hc
    cases hc
  rw [patternSupport, dimerEdgeSetSupport, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_iff.mpr (dimerEdgeBlack_injOn P),
    Finset.card_image_iff.mpr (dimerEdgeWhite_injOn P), patternSize]
  omega

/-- Two patterns have disjoint vertex supports. -/
def PatternVertexDisjoint {V : Finset HexVertex} (P Q : Pattern V) : Prop :=
  ∀ e ∈ P.1, ∀ f ∈ Q.1,
    dimerEdgeBlack e ≠ dimerEdgeBlack f ∧
    dimerEdgeBlack e ≠ dimerEdgeWhite f ∧
    dimerEdgeWhite e ≠ dimerEdgeBlack f ∧
    dimerEdgeWhite e ≠ dimerEdgeWhite f

/-- Vertex-disjointness here means that no covered triangle is shared; this is exactly
support-disjointness in §4 [`sec:model-grassmann`]. -/
theorem pattern_support_disjoint_iff_vertex_disjoint {V : Finset HexVertex}
    (P Q : Pattern V) :
    Disjoint (patternSupport P) (patternSupport Q) ↔ PatternVertexDisjoint P Q := by
  constructor
  · intro hdisj e he f hf
    have hdisj' := Finset.disjoint_left.mp hdisj
    have memBlackP : dimerEdgeBlack e ∈ patternSupport P := by
      exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_image.mpr ⟨e, he, rfl⟩
    have memWhiteP : dimerEdgeWhite e ∈ patternSupport P := by
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨e, he, rfl⟩
    have memBlackQ : dimerEdgeBlack f ∈ patternSupport Q := by
      exact Finset.mem_union.mpr <| Or.inl <| Finset.mem_image.mpr ⟨f, hf, rfl⟩
    have memWhiteQ : dimerEdgeWhite f ∈ patternSupport Q := by
      exact Finset.mem_union.mpr <| Or.inr <| Finset.mem_image.mpr ⟨f, hf, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      exact hdisj' (memBlackP) (heq ▸ memBlackQ)
    · intro heq
      exact hdisj' (memBlackP) (heq ▸ memWhiteQ)
    · intro heq
      exact hdisj' (memWhiteP) (heq ▸ memBlackQ)
    · intro heq
      exact hdisj' (memWhiteP) (heq ▸ memWhiteQ)
  · intro hvertex
    rw [Finset.disjoint_left]
    intro v hvP hvQ
    rcases Finset.mem_union.mp hvP with hvP | hvP
    · rcases Finset.mem_image.mp hvP with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp hvQ with hvQ | hvQ
      · rcases Finset.mem_image.mp hvQ with ⟨f, hf, hEq⟩
        exact (hvertex e he f hf).1 hEq.symm
      · rcases Finset.mem_image.mp hvQ with ⟨f, hf, hEq⟩
        exact (hvertex e he f hf).2.1 hEq.symm
    · rcases Finset.mem_image.mp hvP with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp hvQ with hvQ | hvQ
      · rcases Finset.mem_image.mp hvQ with ⟨f, hf, hEq⟩
        exact (hvertex e he f hf).2.2.1 hEq.symm
      · rcases Finset.mem_image.mp hvQ with ⟨f, hf, hEq⟩
        exact (hvertex e he f hf).2.2.2 hEq.symm

/-- A perfect matching of the induced honeycomb graph, represented by its oriented edges. -/
def IsPerfectDimerMatching {V : Finset HexVertex} (E : Finset (DimerEdge V)) : Prop :=
  IsPartialDimerMatching E ∧
    ∀ v : RegionVertex V, ∃! e : DimerEdge V, e ∈ E ∧ dimerEdgeIncident e v

/-- The perfect matchings on the induced honeycomb graph of a finite vertex set. -/
abbrev DimerMatching (V : Finset HexVertex) :=
  {E : Finset (DimerEdge V) // IsPerfectDimerMatching E}

noncomputable instance dimerMatchingFintype (V : Finset HexVertex) : Fintype (DimerMatching V) :=
  Fintype.ofFinite _

/-- A pattern is contained in a matching when all its edges belong to that matching. -/
def PatternContainedIn {V : Finset HexVertex} (P : Pattern V) (M : DimerMatching V) : Prop :=
  P.1 ⊆ M.1

/-- A family of patterns is allowed in `M` when all its patterns lie in `M` and their supports
are pairwise disjoint. -/
def IsAllowedPatternFamily {V : Finset HexVertex} (M : DimerMatching V)
    (C : Finset (Pattern V)) : Prop :=
  ∀ P ∈ C, PatternContainedIn P M ∧
    ∀ Q ∈ C, P ≠ Q → PatternVertexDisjoint P Q

/-- The finite hard-core pattern polynomial `F(M)`. The empty family is included and contributes
one, as specified at §4 [`sec:model-grassmann`]. -/
@[expose] noncomputable def patternPolynomial {V : Finset HexVertex} (c : Pattern V → ℂ)
    (M : DimerMatching V) : ℂ := by
  classical
  exact ∑ C ∈ (Finset.univ : Finset (Finset (Pattern V))).filter (IsAllowedPatternFamily M),
    ∏ P ∈ C, c P

/-- The finite data used to form the Grassmann potential `V_A` in a window. The two index maps
label the black and white triangle variables; `weight` is `K_y` and `source` is `A` in §4 [`sec:model-grassmann`]. -/
structure PatternGrassmannInput (V : Finset HexVertex) (n : ℕ) where
  blackIndex : RegionVertex V → Fin n
  whiteIndex : RegionVertex V → Fin n
  blackIndex_injective : ∀ ⦃v w⦄, v.1.2 = true → w.1.2 = true → blackIndex v = blackIndex w → v = w
  whiteIndex_injective : ∀ ⦃v w⦄, v.1.2 = false → w.1.2 = false → whiteIndex v = whiteIndex w → v = w
  weight : DimerEdge V → ℂ
  source : DimerEdge V → ℂ

/-- The paired edge monomial for a pattern. `Finset.toList` supplies a fixed finite order; every
factor is in the black-white pair order. -/
@[expose] noncomputable def patternGrassmannMonomial {V : Finset HexVertex} {n : ℕ}
    (D : PatternGrassmannInput V n) (P : Pattern V) :
    TiltedIsing.Impl.Grassmann.Algebra n :=
  (P.1.toList.map fun e =>
    (D.weight e * Complex.exp (D.source e)) •
      TiltedIsing.Impl.Grassmann.pair (D.blackIndex (dimerEdgeBlack e))
        (D.whiteIndex (dimerEdgeWhite e))).prod

/-- The Grassmann potential `V_A`, summed over the finite family of nonempty patterns in the
window, as in §4 [`sec:model-grassmann`]. -/
@[expose] noncomputable def patternGrassmannPotential {V : Finset HexVertex} {n : ℕ}
    (c : Pattern V → ℂ) (D : PatternGrassmannInput V n) :
    TiltedIsing.Impl.Grassmann.Algebra n :=
  ∑ P : Pattern V, (c P) • patternGrassmannMonomial D P

/-- The data defined by the common-pattern-polynomial node: the hard-core polynomial `F(M)` and
the Grassmann potential `V_A`, together with the two basic support facts at §4 [`sec:model-grassmann`]. -/
structure CommonPatternAlgebra (V : Finset HexVertex) (n : ℕ) where
  F : (Pattern V → ℂ) → DimerMatching V → ℂ
  V_A : (Pattern V → ℂ) → PatternGrassmannInput V n → TiltedIsing.Impl.Grassmann.Algebra n
  support_card : ∀ P : Pattern V, (patternSupport P).card = 2 * patternSize P
  support_disjoint_iff : ∀ (M : DimerMatching V) (P Q : Pattern V),
    PatternContainedIn P M → PatternContainedIn Q M →
      (Disjoint (patternSupport P) (patternSupport Q) ↔ PatternVertexDisjoint P Q)

/-- Common pattern polynomial and potential for a finite honeycomb window. This is the single
source-node declaration for §4 [`sec:model-grassmann`]. -/
@[expose] noncomputable def commonPatternPolynomial {V : Finset HexVertex} {n : ℕ} :
    CommonPatternAlgebra V n where
  F := fun Pcoeff M => patternPolynomial Pcoeff M
  V_A := patternGrassmannPotential
  support_card := patternSupport_card
  support_disjoint_iff := fun _ P Q _ _ => pattern_support_disjoint_iff_vertex_disjoint P Q

/-- Passing from truncated label sums to total coefficients preserves every polynomial identity
on a finite family of patterns. Coordinatewise convergence is all that is used; the theorem
requires neither positivity nor absolute convergence. This is the label-truncation step in the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
theorem labelTruncation {ι : Type*} [Fintype ι]
    (P Q : MvPolynomial ι ℂ) (coeff : ι → ℂ) (truncated : ℕ → ι → ℂ)
    (hcoeff : ∀ i, Tendsto (fun n => truncated n i) atTop (nhds (coeff i)))
    (hidentity : ∀ n, MvPolynomial.eval (truncated n) P = MvPolynomial.eval (truncated n) Q) :
    MvPolynomial.eval coeff P = MvPolynomial.eval coeff Q := by
  classical
  have hvector : Tendsto truncated atTop (nhds coeff) := tendsto_pi_nhds.mpr hcoeff
  have hP : Tendsto (fun n => MvPolynomial.eval (truncated n) P) atTop
      (nhds (MvPolynomial.eval coeff P)) :=
    (P.continuous_eval.tendsto coeff).comp hvector
  have hQ : Tendsto (fun n => MvPolynomial.eval (truncated n) Q) atTop
      (nhds (MvPolynomial.eval coeff Q)) :=
    (Q.continuous_eval.tendsto coeff).comp hvector
  have heq : (fun n => MvPolynomial.eval (truncated n) P) =
      fun n => MvPolynomial.eval (truncated n) Q := funext hidentity
  rw [heq] at hP
  exact tendsto_nhds_unique hP hQ

end TiltedIsing.Impl.Dimers

end

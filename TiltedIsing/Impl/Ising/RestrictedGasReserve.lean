-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasFiniteHeightImage
public import TiltedIsing.Impl.Ising.FillingGeometry
public import TiltedIsing.External.Defs.UrsellCoefficient
import Mathlib.Tactic

/-!
# Geometric reserve and period shifts for contour clusters

These are the concrete geometric inputs used by the restricted-gas limit
(§6.6.1 [`sec:ising-bubbles`]). A cluster whose plaquette support is connected
has quotient diameter controlled by its total contour mass. Period shifts by the matching
period lattice are the identity on the quotient plaquette carrier.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open Filter
open scoped Filter
open scoped symmDiff

private theorem reserveFiniteGraphAdjacent_symm {k : ℕ} (E : FiniteGraph k)
    {i j : Fin (k + 1)} (h : graphAdjacent E i j) : graphAdjacent E j i := by
  rcases lt_trichotomy i j with hij | heq | hji
  · simpa [graphAdjacent, hij, not_lt_of_ge hij.le] using h
  · subst j
    simp [graphAdjacent] at h
  · simpa [graphAdjacent, hji, not_lt_of_ge hji.le] using h

private theorem reserveFiniteGraphAdjacent_irrefl {k : ℕ} (E : FiniteGraph k)
    (i : Fin (k + 1)) : ¬ graphAdjacent E i i := by
  simp [graphAdjacent]

private def reserveFiniteGraphToSimpleGraph {k : ℕ} (E : FiniteGraph k) :
    SimpleGraph (Fin (k + 1)) := SimpleGraph.fromRel (graphAdjacent E)

private theorem reserveFiniteGraphToSimpleGraph_adj {k : ℕ} (E : FiniteGraph k)
    (i j : Fin (k + 1)) :
    (reserveFiniteGraphToSimpleGraph E).Adj i j ↔ graphAdjacent E i j := by
  simp only [reserveFiniteGraphToSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact reserveFiniteGraphAdjacent_symm E h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hEq
    subst j
    exact reserveFiniteGraphAdjacent_irrefl E i h

private theorem reserveGraphConnected_iff {k : ℕ} (E : FiniteGraph k) :
    graphConnected E ↔ (reserveFiniteGraphToSimpleGraph E).Connected := by
  let G := reserveFiniteGraphToSimpleGraph E
  constructor
  · intro h
    rw [SimpleGraph.connected_iff]
    constructor
    · intro i j
      rw [G.reachable_iff_reflTransGen]
      induction h i j with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b hprev hstep ih =>
        exact Relation.ReflTransGen.tail ih ((reserveFiniteGraphToSimpleGraph_adj E a b).mpr hstep)
    · exact ⟨0⟩
  · intro h i j
    have hreach : G.Reachable i j := h.preconnected i j
    rw [G.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hprev hstep ih =>
      exact Relation.ReflTransGen.tail ih ((reserveFiniteGraphToSimpleGraph_adj E a b).mp hstep)

private theorem matchingSectorContours_countable
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Countable (MatchingSectorContour n Θ₁ Θ₂ M) := by
  classical
  let L := contourSectorLattice n Θ₁ Θ₂ M
  letI : Countable (CubeClass L) := Quotient.mk_surjective.countable
  letI : Countable (Plaquette L) := inferInstance
  letI : Countable (Finset (Plaquette L)) := Finset.countable
  let support : MatchingSectorContour n Θ₁ Θ₂ M → Finset (Plaquette L) := fun γ => γ.val
  have hinj : Function.Injective support := by
    intro γ δ h
    exact Subtype.ext h
  exact hinj.countable

noncomputable instance instCountableMatchingSectorUrsellTuple
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Countable (MatchingSectorUrsellTuple n Θ₁ Θ₂ M) := by
  letI : Countable (MatchingSectorContour n Θ₁ Θ₂ M) :=
    matchingSectorContours_countable M
  exact inferInstance

/-- Total plaquette mass of an ordered contour tuple (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def matchingSectorUrsellTupleMass {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℕ :=
  ∑ i : Fin (K.1 + 1), mass (K.2 i)

/-- The incompatibility graph on the contour indices of an ordered tuple. -/
@[expose] def matchingSectorUrsellTupleIncompatibilityGraph
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : SimpleGraph (Fin (K.1 + 1)) :=
  SimpleGraph.fromRel fun i j => Incompatible (K.2 i) (K.2 j)

/-- The hard-core Ursell coefficient on the ordered contour tuple: the connected-graph sum of
products of `-1` over incompatible edges (§6.6.1 [`sec:ising-bubbles`]). -/
noncomputable def matchingSectorUrsellCoefficient
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℂ :=
  ursellCoefficient Incompatible K.2

private theorem graphWeight_zero_of_badEdge {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (xs : Fin (k + 1) → P)
    (E : FiniteGraph k) {i j : Fin (k + 1)} (hij : i < j)
    (hE : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E)
    (hbad : ¬ incompatible (xs i) (xs j)) :
    graphWeight incompatible xs E = 0 := by
  classical
  unfold graphWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hij, hE, hbad]

private theorem matchingSectorUrsellCoefficient_zero_of_disconnected
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hnot : ¬ (matchingSectorUrsellTupleIncompatibilityGraph K).Connected) :
    matchingSectorUrsellCoefficient K = 0 := by
  classical
  unfold matchingSectorUrsellCoefficient ursellCoefficient
  apply Finset.sum_eq_zero
  intro E hE
  by_cases hconn : graphConnected E
  · let G := reserveFiniteGraphToSimpleGraph E
    let H := matchingSectorUrsellTupleIncompatibilityGraph K
    have hGconn : G.Connected :=
      (reserveGraphConnected_iff E).mp hconn
    have hnotSub : ¬ G ≤ H := by
      intro hsub
      exact hnot (SimpleGraph.Connected.mono hsub hGconn)
    have hbad : ∃ i j, G.Adj i j ∧ ¬ H.Adj i j := by
      by_contra h
      apply hnotSub
      intro i j hij
      by_contra hn
      exact h ⟨i, j, hij, hn⟩
    rcases hbad with ⟨i, j, hadj, hnotAdj⟩
    have hne : i ≠ j := hadj.ne
    have hnotForward : ¬ Incompatible (K.2 i) (K.2 j) := by
      intro hrel
      apply hnotAdj
      change i ≠ j ∧
        (Incompatible (K.2 i) (K.2 j) ∨ Incompatible (K.2 j) (K.2 i))
      exact ⟨hne, Or.inl hrel⟩
    have hnotReverse : ¬ Incompatible (K.2 j) (K.2 i) := by
      intro hrel
      apply hnotAdj
      change i ≠ j ∧
        (Incompatible (K.2 i) (K.2 j) ∨ Incompatible (K.2 j) (K.2 i))
      exact ⟨hne, Or.inr hrel⟩
    have hEadj : graphAdjacent E i j :=
      (reserveFiniteGraphToSimpleGraph_adj E i j).mp hadj
    rcases lt_trichotomy i j with hij | heq | hji
    · have hmem : (⟨(i, j), hij⟩ : FiniteGraphEdge K.1) ∈ E := by
        simpa [graphAdjacent, hij] using hEadj
      have hweight := graphWeight_zero_of_badEdge Incompatible K.2 E hij hmem hnotForward
      simp [hconn, hweight]
    · subst j
      exact (hadj.1 rfl).elim
    · have hmem : (⟨(j, i), hji⟩ : FiniteGraphEdge K.1) ∈ E := by
        have hsymm : graphAdjacent E j i := by
          simpa [graphAdjacent, hji, not_lt_of_ge hji.le] using hEadj
        simpa [graphAdjacent, hji] using hsymm
      have hweight := graphWeight_zero_of_badEdge Incompatible K.2 E hji hmem hnotReverse
      simp [hconn, hweight]
  · simp [hconn]

/-- A nonzero Ursell coefficient forces the incompatibility graph to be connected.
If it were disconnected, no connected graph in the Ursell sum could be a subgraph of it. -/
theorem matchingSectorUrsellCoefficient_ne_zero_implies_connected
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hcoeff : matchingSectorUrsellCoefficient K ≠ 0) :
    (matchingSectorUrsellTupleIncompatibilityGraph K).Connected := by
  classical
  by_contra hnot
  have hzero := matchingSectorUrsellCoefficient_zero_of_disconnected K hnot
  exact hcoeff hzero

/-- The logarithmic hard-core-gas term on an ordered contour tuple: its Ursell coefficient,
Boltzmann activities, and the source factor `1/k!` (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def matchingSectorUrsellTupleTerm
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (β : ℝ) (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℝ :=
    (matchingSectorUrsellCoefficient K).re *
    (∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (K.2 i)) /
      (Nat.factorial (K.1 + 1) : ℝ)

/-- The reserved quarter-mass exponent in `eq:ising-anchored-clusters`. -/
@[expose] def matchingSectorUrsellTupleReserveExponent
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (β : ℝ) (hβ : 0 ≤ β) (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : NNReal :=
  ⟨β / 4 * (matchingSectorUrsellTupleMass K : ℝ), by positivity⟩

/-- A nonzero ordered-tuple term has nonzero Ursell coefficient. -/
theorem matchingSectorUrsellTupleTerm_ne_zero_implies_coefficient
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (β : ℝ) (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hterm : matchingSectorUrsellTupleTerm β K ≠ 0) :
    matchingSectorUrsellCoefficient K ≠ 0 := by
  by_contra hcoeff
  apply hterm
  simp [matchingSectorUrsellTupleTerm, hcoeff]

/-- Quotient-coordinate distance on the sector's plaquette cylinder. -/
@[expose] def matchingSectorDistanceWithin {L : AddSubgroup Cube}
    (x y : CubeClass L) (r : ℕ) : Prop :=
  ∃ d : Cube, QuotientAddGroup.mk d = x - y ∧
    |d.1| ≤ r ∧ |d.2.1| ≤ r ∧ |d.2.2| ≤ r

private theorem matchingSectorDistanceWithin_triangle {L : AddSubgroup Cube}
    {x y z : CubeClass L} {r s : ℕ}
    (hxy : matchingSectorDistanceWithin x y r)
    (hyz : matchingSectorDistanceWithin y z s) :
    matchingSectorDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hdx, hdy, hdz⟩
  rcases hyz with ⟨e, he, hex, hey, hez⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := congrArg₂ (fun a b => a + b) hd he
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdx hex
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdy hey
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdz hez
      _ = ((r + s : ℕ) : ℤ) := by simp

private theorem matchingSectorDistanceWithin_mono {L : AddSubgroup Cube}
    {x y : CubeClass L} {r s : ℕ}
    (h : matchingSectorDistanceWithin x y r) (hrs : r ≤ s) :
    matchingSectorDistanceWithin x y s := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  exact ⟨d, hd, h₁.trans (by exact_mod_cast hrs),
    h₂.trans (by exact_mod_cast hrs), h₃.trans (by exact_mod_cast hrs)⟩

/-- Quotient ℓ∞ distance from a finite interface support to an exterior set. The infimum is
over pairs of plaquettes, using the lifted-cube quotient metric
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def matchingSectorInterfaceBoundaryDistance {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) : ℕ :=
  sInf {r : ℕ | ∃ p ∈ S, ∃ q ∈ B,
    matchingSectorDistanceWithin p.1 q.1 r}

private theorem matchingSectorAdjacent_distanceWithin_two
    {L : AddSubgroup Cube} {p q : Plaquette L}
    (h : Adjacent L p q) : matchingSectorDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hbase : cubeL1Distance b.1 b'.1 ≤ 2 := plaquetteAdj_base_l1_le_two hadj
  have hcoord :
      |b.1.1 - b'.1.1| + |b.1.2.1 - b'.1.2.1| +
        |b.1.2.2 - b'.1.2.2| ≤ 2 := by
    simpa [cubeL1Distance] using hbase
  have hx : |b.1.1 - b'.1.1| ≤ 2 := by
    have hnonneg₁ : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    have hnonneg₂ : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    linarith
  have hy : |b.1.2.1 - b'.1.2.1| ≤ 2 := by
    have hnonneg₁ : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hnonneg₂ : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    linarith
  have hz : |b.1.2.2 - b'.1.2.2| ≤ 2 := by
    have hnonneg₁ : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hnonneg₂ : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    linarith
  refine ⟨b.1 - b'.1, ?_, ?_, ?_, ?_⟩
  · change QuotientAddGroup.mk (b.1 - b'.1) = p.1 - q.1
    calc
      QuotientAddGroup.mk (b.1 - b'.1) =
          QuotientAddGroup.mk b.1 - QuotientAddGroup.mk b'.1 := by
        rw [QuotientAddGroup.mk_sub]
      _ = p.1 - q.1 := by
        have hb0 : QuotientAddGroup.mk b.1 = p.1 := congrArg Prod.fst hb
        have hb1 : QuotientAddGroup.mk b'.1 = q.1 := congrArg Prod.fst hb'
        rw [hb0, hb1]
  · simpa using hx
  · simpa using hy
  · simpa using hz

private theorem matchingSectorPlaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem matchingSectorAdjacent_symm
    {L : AddSubgroup Cube} {p q : Plaquette L}
    (h : Adjacent L p q) : Adjacent L q p := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  exact ⟨b', b, hb', hb, matchingSectorPlaquetteAdj_symm hadj⟩

private theorem matchingSectorIncompatible_symm
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {γ δ : Contour L height}
    (h : Incompatible γ δ) : Incompatible δ γ := by
  rcases h with ⟨p, hp, q, hq, hcontact⟩
  refine ⟨q, hq, p, hp, ?_⟩
  rcases hcontact with heq | hadj
  · exact Or.inl heq.symm
  · exact Or.inr hadj.symm

/-- Plaquettes carried by the contour indices visited by a walk in the tuple incompatibility
graph. -/
private noncomputable def matchingSectorUrsellTupleWalkSupport
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (i : Fin (K.1 + 1)) {j : Fin (K.1 + 1)}
    (w : (matchingSectorUrsellTupleIncompatibilityGraph K).Walk i j) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  exact w.support.toFinset.biUnion fun k => (K.2 k).val

/-- The union of contour supports along an incompatibility-graph walk is connected. Each
contour support is connected; consecutive contours overlap or have adjacent plaquettes. -/
private theorem matchingSectorUrsellTupleWalkSupport_connected
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (i : Fin (K.1 + 1)) {j : Fin (K.1 + 1)}
    (w : (matchingSectorUrsellTupleIncompatibilityGraph K).Walk i j) :
    ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
      (matchingSectorUrsellTupleWalkSupport K i w : Set _)).Connected := by
  classical
  let G := graph (contourSectorLattice n Θ₁ Θ₂ M)
  induction w with
  | @nil u =>
      have hset : matchingSectorUrsellTupleWalkSupport K u
          (SimpleGraph.Walk.nil :
            (matchingSectorUrsellTupleIncompatibilityGraph K).Walk u u) = (K.2 u).val := by
        ext p
        simp [matchingSectorUrsellTupleWalkSupport]
      rw [hset]
      exact (K.2 u).property.2.1
  | @cons u v z hadj w ih =>
      let A := (K.2 u).val
      let B := matchingSectorUrsellTupleWalkSupport K v w
      have hA : (G.induce (A : Set _)).Connected := by
        simpa [A, G] using (K.2 u).property.2.1
      have hB : (G.induce (B : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))).Connected := by
        simpa [B, G] using ih
      have hIncomp : Incompatible (K.2 u) (K.2 v) := by
        rcases hadj with ⟨_, hrel⟩
        rcases hrel with hUV | hVU
        · exact hUV
        · exact matchingSectorIncompatible_symm hVU
      rcases hIncomp with ⟨p, hpA, q, hqV, hcontact⟩
      have hvWalk : v ∈ w.support := by simp
      have hqB : q ∈ B := by
        exact Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvWalk, hqV⟩
      have hUnion : (G.induce ((A ∪ B : Finset
          (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) : Set _)).Connected := by
        rcases hcontact with hpq | hpq
        · have hmeet : ((↑A : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) ∩
            (↑B : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))).Nonempty := by
            refine ⟨p, ?_⟩
            constructor
            · exact Finset.mem_coe.mpr hpA
            · exact Finset.mem_coe.mpr (by rw [hpq]; exact hqB)
          have hconn : (G.induce ((A : Set _) ∪ (B : Set _))).Connected :=
            G.induce_union_connected hA.preconnected hB.preconnected hmeet
          have hset : (↑(A ∪ B) : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) =
              ((A : Set _) ∪ (B : Set _)) := by
            ext x
            simp
          rw [hset]
          exact hconn
        · have hconn : (G.induce ((A : Set _) ∪ (B : Set _))).Connected :=
            G.connected_induce_union hA.preconnected hB.preconnected
              (Finset.mem_coe.mpr hpA) (Finset.mem_coe.mpr hqB) hpq
          have hset : (↑(A ∪ B) : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) =
              ((A : Set _) ∪ (B : Set _)) := by
            ext x
            simp
          rw [hset]
          exact hconn
      have hsupport : matchingSectorUrsellTupleWalkSupport K u (w.cons hadj) = A ∪ B := by
        simp [matchingSectorUrsellTupleWalkSupport, A, B, G]
      rw [hsupport]
      exact hUnion

/-- Connectedness of the incompatibility graph forces connectedness of the union support. The
walk unions rooted at one nonempty contour are connected and overlap at that root, so their
union covers every tuple contour. -/
theorem matchingSectorUrsellTupleSupport_connected_of_incompatibilityGraph
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hConnected : (matchingSectorUrsellTupleIncompatibilityGraph K).Connected) :
    ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
      (matchingSectorUrsellTupleSupport K : Set _)).Connected := by
  classical
  let G := graph (contourSectorLattice n Θ₁ Θ₂ M)
  let root : Fin (K.1 + 1) := ⟨0, Nat.zero_lt_succ K.1⟩
  let path : ∀ j : Fin (K.1 + 1),
      (matchingSectorUrsellTupleIncompatibilityGraph K).Walk root j :=
    fun j => Classical.choice (hConnected root j)
  let patch : Fin (K.1 + 1) → Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
    fun j => matchingSectorUrsellTupleWalkSupport K root (path j)
  let patches : Set (Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) := Set.range patch
  obtain ⟨p₀, hp₀⟩ := (K.2 root).property.1
  have hPatches : patches.Nonempty := ⟨patch root, ⟨root, rfl⟩⟩
  have hPairwise : ∀ {s t}, s ∈ patches → t ∈ patches → (s ∩ t).Nonempty := by
    intro s t hs ht
    rcases hs with ⟨i, rfl⟩
    rcases ht with ⟨j, rfl⟩
    have hrooti : root ∈ (path i).support := SimpleGraph.Walk.start_mem_support _
    have hrootj : root ∈ (path j).support := SimpleGraph.Walk.start_mem_support _
    have hpi : p₀ ∈ patch i := by
      change p₀ ∈ matchingSectorUrsellTupleWalkSupport K root (path i)
      apply Finset.mem_biUnion.mpr
      exact ⟨root, List.mem_toFinset.mpr hrooti, hp₀⟩
    have hpj : p₀ ∈ patch j := by
      change p₀ ∈ matchingSectorUrsellTupleWalkSupport K root (path j)
      apply Finset.mem_biUnion.mpr
      exact ⟨root, List.mem_toFinset.mpr hrootj, hp₀⟩
    exact ⟨p₀, hpi, hpj⟩
  have hPatchConnected : ∀ {s}, s ∈ patches → (G.induce s).Connected := by
    rintro s ⟨j, rfl⟩
    exact matchingSectorUrsellTupleWalkSupport_connected M K root (path j)
  have hunion : (G.induce (⋃₀ patches)).Connected :=
    G.induce_sUnion_connected_of_pairwise_not_disjoint hPatches hPairwise hPatchConnected
  have hsUnion : (⋃₀ patches : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) =
      (matchingSectorUrsellTupleSupport K : Set _) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_sUnion.mp hp with ⟨s, hs, hps⟩
      rcases hs with ⟨j, rfl⟩
      change p ∈ matchingSectorUrsellTupleWalkSupport K root (path j) at hps
      rcases Finset.mem_biUnion.mp hps with ⟨i, hi, hpi⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩)
    · intro hp
      change p ∈ matchingSectorUrsellTupleSupport K at hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
      have hiPath : i ∈ (path i).support := SimpleGraph.Walk.end_mem_support _
      apply Set.mem_sUnion.mpr
      refine ⟨patch i, ⟨i, rfl⟩, ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, List.mem_toFinset.mpr hiPath, hpi⟩)
  rw [← hsUnion]
  exact hunion

/-- The union support of a tuple with nonzero Ursell coefficient is connected. This packages
the connected-incompatibility-graph fact used in the distance reserve argument. -/
theorem matchingSectorUrsellTupleSupport_connected_of_nonzeroCoefficient
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hcoeff : matchingSectorUrsellCoefficient K ≠ 0) :
    ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
      (matchingSectorUrsellTupleSupport K : Set _)).Connected := by
  exact matchingSectorUrsellTupleSupport_connected_of_incompatibilityGraph M K
    (matchingSectorUrsellCoefficient_ne_zero_implies_connected K hcoeff)

private theorem matchingSectorDistanceWithin_symm
    {L : AddSubgroup Cube} {p q : CubeClass L} {r : ℕ}
    (h : matchingSectorDistanceWithin p q r) :
    matchingSectorDistanceWithin q p r := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  refine ⟨-d, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_neg, hd]
    simp
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

private theorem matchingSectorTouchNeighbor_distanceWithin_two
    {L : AddSubgroup Cube} {p q : Plaquette L}
    (h : q = p ∨ (graph L).Adj q p) :
    matchingSectorDistanceWithin p.1 q.1 2 := by
  rcases h with heq | hadj
  · subst q
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [matchingSectorDistanceWithin]
  · change q ≠ p ∧ (Adjacent L q p ∨ Adjacent L p q) at hadj
    rcases hadj with ⟨_, hrel⟩
    rcases hrel with hqp | hpq
    · exact matchingSectorDistanceWithin_symm
        (matchingSectorAdjacent_distanceWithin_two hqp)
    · exact matchingSectorAdjacent_distanceWithin_two hpq

private theorem matchingSectorDistanceWithin_walk_bound
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {V : Type*} {G : SimpleGraph V}
    (f : V → CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    ∀ {u v : V} (w : G.Walk u v),
      (∀ {x y : V}, G.Adj x y →
        matchingSectorDistanceWithin (f x) (f y) 2) →
      matchingSectorDistanceWithin (f u) (f v) (2 * w.length) := by
  intro u v w
  induction w with
  | nil =>
      intro _
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · simp [matchingSectorDistanceWithin]
      · simp [matchingSectorDistanceWithin]
      · simp [matchingSectorDistanceWithin]
      · simp [matchingSectorDistanceWithin]
  | @cons u v z hadj w ih =>
      intro hstep
      have hfirst := hstep hadj
      have htail := ih hstep
      have hsum := matchingSectorDistanceWithin_triangle hfirst htail
      have hrad : 2 + 2 * w.length = 2 * (w.length + 1) := by omega
      rw [hrad] at hsum
      simpa [SimpleGraph.Walk.length_cons, Nat.add_comm] using hsum

/-- A connected tuple support has quotient diameter at most twice its total plaquette mass.
The path is taken in the induced plaquette graph, so its length is less than the size of the
union support, which is at most the sum of the contour masses (§6.6.1 [`sec:ising-bubbles`]).

Statement
* Ordered contour tuple and its union support: `K` and `matchingSectorUrsellTupleSupport K`.
* Connected incompatibility geometry: `hConnected`, the connected induced graph on the union.
* Endpoint plaquettes: `p`, `q` and their membership hypotheses.
* Diameter estimate: `matchingSectorDistanceWithin ... (2 * matchingSectorUrsellTupleMass K)`.
-/
theorem matchingSectorUrsellTuple_distanceWithin_of_connectedSupport
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hConnected :
      ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
        (matchingSectorUrsellTupleSupport K : Set _)).Connected)
    {p q : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)}
    (hp : p ∈ matchingSectorUrsellTupleSupport K)
    (hq : q ∈ matchingSectorUrsellTupleSupport K) :
    matchingSectorDistanceWithin p.1 q.1
      (2 * matchingSectorUrsellTupleMass K) := by
  classical
  let S := matchingSectorUrsellTupleSupport K
  let G := graph (contourSectorLattice n Θ₁ Θ₂ M)
  let H := G.induce (S : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
  letI : Finite {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) // x ∈ (S : Set _)} :=
    Set.finite_coe_iff.mpr (by simpa [S] using S.finite_toSet)
  letI : Fintype {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) // x ∈ (S : Set _)} :=
    Fintype.ofFinite _
  have hcard : Fintype.card {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) //
      x ∈ (S : Set _)} = S.card := by simp [S]
  obtain ⟨w, hw⟩ := hConnected.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hstep : ∀ {x y : {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) //
      x ∈ (S : Set _)}}, H.Adj x y →
      matchingSectorDistanceWithin x.1.1 y.1.1 2 := by
    intro x y hadj
    rcases hadj with ⟨hne, hrel⟩
    rcases hrel with hxy | hyx
    · exact matchingSectorAdjacent_distanceWithin_two hxy
    · exact matchingSectorAdjacent_distanceWithin_two (matchingSectorAdjacent_symm hyx)
  let f : {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) // x ∈ (S : Set _)} →
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := fun x => x.1.1
  have hwalk := matchingSectorDistanceWithin_walk_bound M f w hstep
  have hlen : w.length < Fintype.card
      {x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M) // x ∈ (S : Set _)} := hw.length_lt
  have hsupportMass : S.card ≤ matchingSectorUrsellTupleMass K := by
    have hcardUnion : ∀ t : Finset (Fin (K.1 + 1)),
        (t.biUnion fun i => (K.2 i).val).card ≤
          ∑ i ∈ t, (K.2 i).val.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert i t hi ih =>
          rw [Finset.biUnion_insert]
          calc
            ((K.2 i).val ∪ t.biUnion fun j => (K.2 j).val).card ≤
                (K.2 i).val.card + (t.biUnion fun j => (K.2 j).val).card :=
              Finset.card_union_le _ _
            _ ≤ (K.2 i).val.card + ∑ j ∈ t, (K.2 j).val.card :=
              add_le_add_right ih _
            _ = ∑ j ∈ insert i t, (K.2 j).val.card := by simp [hi]
    simpa [S, matchingSectorUrsellTupleSupport, matchingSectorUrsellTupleMass, mass] using
      hcardUnion (Finset.univ : Finset (Fin (K.1 + 1)))
  have hlen' : w.length ≤ matchingSectorUrsellTupleMass K := by
    exact (Nat.le_of_lt (by simpa [hcard] using hlen)).trans hsupportMass
  have hbound' : matchingSectorDistanceWithin p.1 q.1 (2 * w.length) := by
    simpa [f] using hwalk
  exact matchingSectorDistanceWithin_mono hbound'
    (Nat.mul_le_mul_left 2 hlen')

/-- The tuple cluster's distance reserve at the cutoff boundary. Its exponent is the
`β/4` plaquette-mass reserve in `eq:ising-anchored-clusters`; the geometric diameter bound
implies that a cluster touching both the interface and exterior has enough reserved mass
(§6.6.1 [`sec:ising-bubbles`]).

Statement
* Inverse-temperature factor: `β`, with `hβ`.
* Interface and cutoff exterior: `S` and `B`.
* Connected tuple support: `hConnected`.
* Cluster touches both sets: `hA` and `hB`.
* Quotient distance from interface to exterior: `matchingSectorInterfaceBoundaryDistance S B`.
* Reserved exponent: `β / 4` times total tuple mass.
* Conclusion: rate `β / 24` times the distance is at most the reserve exponent; two one-step
 contact neighborhoods are absorbed using the positive cluster mass.
-/
theorem matchingSectorUrsellTuple_reserve_of_connectedSupport
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (hβ : 0 ≤ β)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hConnected :
      ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
        (matchingSectorUrsellTupleSupport K : Set _)).Connected)
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (hA : ClusterMeetsSupport matchingSectorUrsellTupleTouches K S)
    (hB : ClusterMeetsSet matchingSectorUrsellTupleTouches K B) :
    (β / 24 * matchingSectorInterfaceBoundaryDistance S B : ℝ) ≤
      β / 4 * matchingSectorUrsellTupleMass K := by
  classical
  rcases hA with ⟨p, hpS, hpTouch⟩
  rcases hB with ⟨q, hqB, hqTouch⟩
  rcases (matchingSectorUrsellTupleTouches_iff K p).mp hpTouch with
    ⟨p', hpSupport, hpRel⟩
  rcases (matchingSectorUrsellTupleTouches_iff K q).mp hqTouch with
    ⟨q', hqSupport, hqRel⟩
  have hnear₁ : matchingSectorDistanceWithin p.1 p'.1 2 :=
    matchingSectorTouchNeighbor_distanceWithin_two hpRel
  have hnear₂ : matchingSectorDistanceWithin q'.1 q.1 2 := by
    exact matchingSectorDistanceWithin_symm
      (matchingSectorTouchNeighbor_distanceWithin_two hqRel)
  have hdist := matchingSectorUrsellTuple_distanceWithin_of_connectedSupport
    M K hConnected hpSupport hqSupport
  have hthrough := matchingSectorDistanceWithin_triangle hnear₁ hdist
  have htotal := matchingSectorDistanceWithin_triangle hthrough hnear₂
  have htotal' : 2 + 2 * matchingSectorUrsellTupleMass K + 2 =
      4 + 2 * matchingSectorUrsellTupleMass K := by omega
  rw [htotal'] at htotal
  have hmass : 1 ≤ matchingSectorUrsellTupleMass K := by
    have h0 : 1 ≤ mass (K.2 (0 : Fin (K.1 + 1))) := mass_pos _
    have hsum : mass (K.2 (0 : Fin (K.1 + 1))) ≤
        matchingSectorUrsellTupleMass K := by
      have hsum' : mass (K.2 (0 : Fin (K.1 + 1))) ≤
          ∑ i : Fin (K.1 + 1), mass (K.2 i) :=
        Finset.single_le_sum (f := fun i : Fin (K.1 + 1) => mass (K.2 i))
          (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
      simpa [matchingSectorUrsellTupleMass] using hsum'
    exact h0.trans hsum
  have hmem : 4 + 2 * matchingSectorUrsellTupleMass K ∈
      {r : ℕ | ∃ x ∈ S, ∃ y ∈ B, matchingSectorDistanceWithin x.1 y.1 r} :=
    ⟨p, hpS, q, hqB, htotal⟩
  have hmin := Nat.sInf_le hmem
  have hminR : (matchingSectorInterfaceBoundaryDistance S B : ℝ) ≤
      (4 + 2 * matchingSectorUrsellTupleMass K : ℝ) := by
    exact_mod_cast hmin
  have hmul := mul_le_mul_of_nonneg_left hminR (by positivity : 0 ≤ β / 24)
  have hmassR : (1 : ℝ) ≤ matchingSectorUrsellTupleMass K := by exact_mod_cast hmass
  have hscale : (β / 24) * (4 + 2 * (matchingSectorUrsellTupleMass K : ℝ)) ≤
      (β / 4) * matchingSectorUrsellTupleMass K := by
    have hnum : (4 : ℝ) + 2 * (matchingSectorUrsellTupleMass K : ℝ) ≤
        6 * matchingSectorUrsellTupleMass K := by nlinarith [hmassR]
    have hmul' := mul_le_mul_of_nonneg_left hnum (by positivity : 0 ≤ β / 24)
    nlinarith [hmul']
  calc
    (β / 24 * matchingSectorInterfaceBoundaryDistance S B : ℝ) ≤
        (β / 24) * (4 + 2 * (matchingSectorUrsellTupleMass K : ℝ)) := hmul
    _ ≤ (β / 4) * matchingSectorUrsellTupleMass K := hscale

/-- The source distance reserve for any tuple with nonzero hard-core Ursell coefficient
(§6.6.1 [`sec:ising-bubbles`]).

Statement
* Sector and inverse temperature: `n Θ₁ Θ₂ M`, `β`, and `hβ`.
* Ordered contour tuple and its nonzero Ursell coefficient: `K` and `hcoeff`.
* Interface and cutoff exterior: `S` and `B`.
* Contact with both sets: `hA` and `hB`.
* Reserved exponent and distance conclusion: the final inequality.
-/
theorem matchingSectorUrsellTuple_reserve_of_nonzeroCoefficient
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (hβ : 0 ≤ β)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hcoeff : matchingSectorUrsellCoefficient K ≠ 0)
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (B : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (hA : ClusterMeetsSupport matchingSectorUrsellTupleTouches K S)
    (hB : ClusterMeetsSet matchingSectorUrsellTupleTouches K B) :
    (β / 24 * matchingSectorInterfaceBoundaryDistance S B : ℝ) ≤
      β / 4 * matchingSectorUrsellTupleMass K := by
  exact matchingSectorUrsellTuple_reserve_of_connectedSupport M β hβ K
    (matchingSectorUrsellTupleSupport_connected_of_nonzeroCoefficient M K hcoeff)
    S B hA hB

/-- A cluster crossing reserve estimate needs geometry only when its term is nonzero. Zero
Ursell tuples contribute nothing; this form matches the source's statement that only clusters
with nonzero Ursell function have connected incompatibility graph. -/
theorem clusterPotential_boundaryTail_of_nonzeroTermReserve
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (ε rate : ℝ) (A : Finset X) (B : Set X) (r : ℕ)
    (hClusterAbs : ∀ S : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c S then |term c| else 0))
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hRate : 0 ≤ rate)
    (hReserve : ∀ c, term c ≠ 0 → ClusterMeetsSupport touches c A →
      ClusterMeetsSet touches c B → (rate * r : ℝ) ≤ (reserveExponent c : ℝ)) :
    (∑' c, if ClusterMeetsBothSupports touches c A B then |term c| else 0) ≤
      ε * Real.exp (-rate * r) * A.card := by
  classical
  have hqr : 0 ≤ rate * (r : ℝ) := mul_nonneg hRate (Nat.cast_nonneg r)
  let reserve' : C → NNReal := fun c =>
    if term c = 0 then max (reserveExponent c) ⟨rate * r, hqr⟩ else reserveExponent c
  have hReserve' : ∀ c, ClusterMeetsSupport touches c A →
      ClusterMeetsSet touches c B → (rate * r : ℝ) ≤ (reserve' c : ℝ) := by
    intro c hA hB
    by_cases hz : term c = 0
    · have hm : (⟨rate * r, hqr⟩ : NNReal) ≤
          max (reserveExponent c) ⟨rate * r, hqr⟩ := le_max_right _ _
      have hm' : (rate * r : ℝ) ≤
          (max (reserveExponent c) ⟨rate * r, hqr⟩ : NNReal) := by
        exact_mod_cast hm
      simpa [reserve', hz] using hm'
    · simpa [reserve', hz] using hReserve c hz hA hB
  have hAnchored' : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserve' c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserve' c : ℝ) else 0) ≤ ε := by
    intro x
    have hEq : (fun c => if touches c x = true then
        |term c| * Real.exp (reserve' c : ℝ) else 0) =
        (fun c => if touches c x = true then
          |term c| * Real.exp (reserveExponent c : ℝ) else 0) := by
      funext c
      by_cases hz : term c = 0 <;> simp [reserve', hz]
    rw [hEq]
    exact hAnchored x
  exact clusterPotential_boundaryTail_of_reservedAnchor term touches reserve'
    ε rate A B r hClusterAbs hAnchored' hReserve'

/-- Cutoff error bound when the distance reserve is known only for nonzero cluster terms. -/
theorem clusterPotential_cutoff_error_le_boundaryTail_of_nonzeroTermReserve
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (admitted : ℕ → C → Bool) (S : Finset X)
    (boundary : ℕ → Set X) (distance : ℕ → ℕ)
    (ε rate : ℝ)
    (hClusterAbs : ∀ A : Finset X,
      Summable (fun c => if ClusterMeetsSupport touches c A then |term c| else 0))
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (hRate : 0 ≤ rate)
    (hReserve : ∀ N c, term c ≠ 0 → ClusterMeetsSupport touches c S →
      ClusterMeetsSet touches c (boundary N) →
        (rate * distance N : ℝ) ≤ (reserveExponent c : ℝ))
    (hMissing : ∀ N c, ClusterMeetsSupport touches c S → admitted N c = false →
      ClusterMeetsSet touches c (boundary N)) :
    ∀ N, |clusterPotentialAtCutoff term touches admitted S N -
      clusterPotential term touches S| ≤
        ε * Real.exp (-rate * distance N) * S.card := by
  classical
  intro N
  let f : C → ℝ := fun c =>
    if admitted N c = true ∧ ClusterMeetsSupport touches c S then term c else 0
  let g : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then term c else 0
  let bound : C → ℝ := fun c =>
    if ClusterMeetsSupport touches c S then |term c| else 0
  have hfb : ∀ c, ‖f c‖ ≤ bound c := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S <;>
      by_cases hadmit : admitted N c = true <;>
      simp [f, bound, hmeet, hadmit]
  have hgb : ∀ c, ‖g c‖ ≤ bound c := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S <;> simp [g, bound, hmeet]
  have hf : Summable f := (hClusterAbs S).of_norm_bounded hfb
  have hg : Summable g := (hClusterAbs S).of_norm_bounded hgb
  have hsub : Summable (fun c => f c - g c) := hf.sub hg
  have htsub : (∑' c, f c) - ∑' c, g c = ∑' c, (f c - g c) :=
    (hf.tsum_sub hg).symm
  have hTargetSummable : Summable (fun c =>
      if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0) := by
    apply Summable.of_nonneg_of_le (fun c => by split_ifs <;> positivity)
      (fun c => ?_) (hClusterAbs S)
    by_cases hboth : ClusterMeetsBothSupports touches c S (boundary N)
    · rcases hboth with ⟨hA, hB⟩
      simp [ClusterMeetsBothSupports, hA, hB]
    · by_cases hmeet : ClusterMeetsSupport touches c S <;> simp [hboth, hmeet]
  have hpoint : ∀ c, |f c - g c| ≤
      if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 := by
    intro c
    by_cases hmeet : ClusterMeetsSupport touches c S
    · by_cases hadmit : admitted N c = true
      · simp [f, g, hmeet, hadmit] <;> positivity
      · have hnot : admitted N c = false := by
          cases hval : admitted N c <;> simp_all
        have hboundary := hMissing N c hmeet hnot
        simp [f, g, hmeet, hadmit, ClusterMeetsBothSupports, hboundary]
    · simp [f, g, hmeet, ClusterMeetsBothSupports]
  have hboundDiff : |∑' c, (f c - g c)| ≤
      ∑' c, if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 := by
    calc
      |∑' c, (f c - g c)| ≤ ∑' c, |f c - g c| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub.norm
      _ ≤ ∑' c,
          if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 :=
        hsub.norm.tsum_le_tsum hpoint hTargetSummable
  have hUdiff :
      clusterPotentialAtCutoff term touches admitted S N - clusterPotential term touches S =
        -∑' c, (f c - g c) := by
    simp only [clusterPotentialAtCutoff, clusterPotential]
    change (-∑' c, f c) - (-∑' c, g c) = _
    rw [← htsub]
    ring
  calc
    |clusterPotentialAtCutoff term touches admitted S N - clusterPotential term touches S| =
        |∑' c, (f c - g c)| := by rw [hUdiff, abs_neg]
    _ ≤ ∑' c, if ClusterMeetsBothSupports touches c S (boundary N) then |term c| else 0 :=
      hboundDiff
    _ ≤ ε * Real.exp (-rate * distance N) * S.card :=
      clusterPotential_boundaryTail_of_nonzeroTermReserve term touches reserveExponent ε rate S
        (boundary N) (distance N) hClusterAbs hAnchored hRate (hReserve N)

/-- Translation of a quotient plaquette by a period-lattice vector fixes that plaquette
(§6.6.1 [`sec:ising-bubbles`]). This is the concrete base for the `shiftSite`,
`hTerm`, and `hTouches` inputs in the infinite-height assembly.

Statement
* Matching sector: `n Θ₁ Θ₂ M` and its period lattice `contourSectorLattice`.
* Lattice shift: `v ∈ contourSectorLattice n Θ₁ Θ₂ M`.
* Quotient plaquette: `p`.
* Conclusion: simultaneous quotient-coordinate translation fixes `p`.
-/
theorem matchingSectorPeriodTranslation_fixesPlaquette
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (hv : v ∈ contourSectorLattice n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    (p.1 + QuotientAddGroup.mk v, p.2) = p :=
  matchingSectorPeriodTranslation_plaquette_eq_self M v hv p

/-- The quotient plaquette translation by `v`, as an equivalence. -/
@[expose] def matchingSectorPlaquetteTranslation
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube) :
    Plaquette (contourSectorLattice n Θ₁ Θ₂ M) ≃
      Plaquette (contourSectorLattice n Θ₁ Θ₂ M) where
  toFun p := (p.1 + QuotientAddGroup.mk v, p.2)
  invFun p := (p.1 - QuotientAddGroup.mk v, p.2)
  left_inv p := by
    rcases p with ⟨q, i⟩
    simp [sub_eq_add_neg, add_assoc]
  right_inv p := by
    rcases p with ⟨q, i⟩
    simp [sub_eq_add_neg, add_assoc]

/-- A period-lattice translation is the identity equivalence on quotient plaquettes. -/
theorem matchingSectorPlaquetteTranslation_apply_of_period
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (hv : v ∈ contourSectorLattice n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    matchingSectorPlaquetteTranslation M v p = p := by
  exact matchingSectorPeriodTranslation_fixesPlaquette M v hv p

/-- Period shifts give the exact `hTerm` and `hTouches` reindexing data needed by the
infinite-height cluster-potential covariance. The contour reindexing is identity on this
quotient carrier, so every cluster weight and its plaquette incidence are preserved.

Statement
* Cluster carrier and term: `C` and `term`.
* Plaquette incidence: `touches`.
* Period shift: `v ∈ contourSectorLattice n Θ₁ Θ₂ M`.
* Cluster shift equivalence: `Equiv.refl C`.
* Site shift equivalence: `matchingSectorPlaquetteTranslation M v`.
* `hTerm`: the first conclusion.
* `hTouches`: the second conclusion.
-/
theorem matchingSectorPeriodShift_reindexingData
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (hv : v ∈ contourSectorLattice n Θ₁ Θ₂ M)
    {C : Type*} (term : C → ℝ)
    (touches : C → Plaquette (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    (∀ c, term ((Equiv.refl C) c) = term c) ∧
    (∀ c p, touches ((Equiv.refl C) c)
      ((matchingSectorPlaquetteTranslation M v) p) = touches c p) := by
  constructor
  · intro c
    rfl
  · intro c p
    rw [matchingSectorPlaquetteTranslation_apply_of_period M v hv p]
    simp

/-- The period reindexing identities specialized to the source's ordered-tuple Ursell term and
its plaquette support incidence (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorPeriodShift_ursellReindexingData
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (hv : v ∈ contourSectorLattice n Θ₁ Θ₂ M)
    (β : ℝ) :
    (∀ K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M,
      matchingSectorUrsellTupleTerm β ((Equiv.refl _) K) =
        matchingSectorUrsellTupleTerm β K) ∧
    (∀ K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M,
      ∀ p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
        matchingSectorUrsellTupleTouches ((Equiv.refl _) K)
          ((matchingSectorPlaquetteTranslation M v) p) =
            matchingSectorUrsellTupleTouches K p) := by
  exact matchingSectorPeriodShift_reindexingData M v hv
    (fun K => matchingSectorUrsellTupleTerm β K) matchingSectorUrsellTupleTouches

/-- Conditional assembly of the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] on the common matching-cylinder carrier.
The only cluster-expansion hypotheses are the three inputs the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`],
`eq:ising-anchored-clusters`, and `eq:ising-U-clusters`; the cutoff geometry and period shift
are discharged here (§6.6.1 [`sec:ising-bubbles`]).

Statement
Verbatim statement:

```lean
theorem matchingSectorRestrictedGas_assembled_of_clusterInputs
 {n Θ₁ Θ₂ : ℕ+}
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂)
 [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))]
 (β C₀ c: ℝ) (hβ : 0 ≤ β)
 (A: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
 (U: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) → ℝ)
 (hClusterConvergence: ∀ S: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 Summable (fun K => if ClusterMeetsSupport matchingSectorUrsellTupleTouches K S
 then matchingSectorUrsellTupleTerm β K else 0) ∧
 Summable (fun K => if ClusterMeetsSupport matchingSectorUrsellTupleTouches K S
 then |matchingSectorUrsellTupleTerm β K| else 0))
 (hAnchoredClusters: ∀ x: Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
 Summable (fun K => if matchingSectorUrsellTupleTouches K x = true then
 |matchingSectorUrsellTupleTerm β K| * Real.exp
 (matchingSectorUrsellTupleReserveExponent β hβ K: ℝ) else 0) ∧
 (∑' K, if matchingSectorUrsellTupleTouches K x = true then
 |matchingSectorUrsellTupleTerm β K| * Real.exp
 (matchingSectorUrsellTupleReserveExponent β hβ K: ℝ) else 0) ≤
 C₀ * Real.exp (-c * β))
 (hUClusters: ∀ S: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 U S = clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches S):
 (∀ S, |U S| ≤ C₀ * Real.exp (-c * β) * S.card) ∧
 (∀ S T, |U S - U T| ≤ C₀ * Real.exp (-c * β) * (S ∆ T).card) ∧
 (∀ N: ℕ,
 |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N -
 clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A| ≤
 C₀ * Real.exp (-c * β) * Real.exp
 (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
 (matchingSectorUrsellTupleBoundary M N)) * A.card) ∧
 Tendsto (fun N => clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N)
 atTop (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A)) ∧
 (∀ v: Cube, v ∈ contourSectorLattice n Θ₁ Θ₂ M →
 clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
 (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
 clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches A)
```

* Sector, inverse temperature, and nonnegative temperature proof: `M`, `β`, and `hβ`.
* Physical-sector membership: `hM`, the source restriction `M ∈ M_Γ`.
* Fixed interface support and source correction: `A` and `U`.
* input the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]: `hClusterConvergence`.
* input `eq:ising-anchored-clusters`, including the quarter-mass reserve:
 `hAnchoredClusters`.
* input `eq:ising-U-clusters`: `hUClusters`.
* Area and symmetric-difference bounds: the first two conclusion conjuncts.
* Finite-cutoff boundary tail and infinite-height limit: the third and fourth conjuncts.
* Period covariance for every quotient period vector: the final conjunct.
-/
theorem matchingSectorRestrictedGas_assembled_of_clusterInputs
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))]
    (β C₀ c : ℝ) (hβ : 0 ≤ β)
    (A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (U : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) → ℝ)
    (hClusterConvergence : ∀ S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
      Summable (fun K => if ClusterMeetsSupport matchingSectorUrsellTupleTouches K S
        then matchingSectorUrsellTupleTerm β K else 0) ∧
      Summable (fun K => if ClusterMeetsSupport matchingSectorUrsellTupleTouches K S
        then |matchingSectorUrsellTupleTerm β K| else 0))
    (hAnchoredClusters : ∀ x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
      Summable (fun K => if matchingSectorUrsellTupleTouches K x = true then
        |matchingSectorUrsellTupleTerm β K| * Real.exp
          (matchingSectorUrsellTupleReserveExponent β hβ K : ℝ) else 0) ∧
      (∑' K, if matchingSectorUrsellTupleTouches K x = true then
        |matchingSectorUrsellTupleTerm β K| * Real.exp
          (matchingSectorUrsellTupleReserveExponent β hβ K : ℝ) else 0) ≤
            C₀ * Real.exp (-c * β))
    (hUClusters : ∀ S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
      U S = clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches S) :
    (∀ S, |U S| ≤ C₀ * Real.exp (-c * β) * S.card) ∧
    (∀ S T, |U S - U T| ≤ C₀ * Real.exp (-c * β) * (S ∆ T).card) ∧
    (∀ N : ℕ,
      |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N -
        clusterPotential (matchingSectorUrsellTupleTerm β)
          matchingSectorUrsellTupleTouches A| ≤
        C₀ * Real.exp (-c * β) * Real.exp
          (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
            (matchingSectorUrsellTupleBoundary M N)) * A.card) ∧
    Tendsto (fun N => clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
      matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N)
      atTop (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches A)) ∧
    (∀ v : Cube, v ∈ contourSectorLattice n Θ₁ Θ₂ M →
      clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
        (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
      clusterPotential (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches A) := by
  classical
  let term : MatchingSectorUrsellTuple n Θ₁ Θ₂ M → ℝ :=
    matchingSectorUrsellTupleTerm β
  let touches : MatchingSectorUrsellTuple n Θ₁ Θ₂ M →
      Plaquette (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
    matchingSectorUrsellTupleTouches
  let reserveExponent : MatchingSectorUrsellTuple n Θ₁ Θ₂ M → NNReal :=
    matchingSectorUrsellTupleReserveExponent β hβ
  let admitted : ℕ → MatchingSectorUrsellTuple n Θ₁ Θ₂ M → Bool :=
    matchingSectorUrsellTupleAdmitted M
  let boundary : ℕ → Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
    matchingSectorUrsellTupleBoundary M
  let distance : ℕ → ℕ := fun N => matchingSectorInterfaceBoundaryDistance A (boundary N)
  let ε : ℝ := C₀ * Real.exp (-c * β)
  have hCluster : ∀ S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
      Summable (fun K => if ClusterMeetsSupport touches K S then term K else 0) ∧
      Summable (fun K => if ClusterMeetsSupport touches K S then |term K| else 0) := by
    simpa [term, touches] using hClusterConvergence
  have hAnchored : ∀ x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
      Summable (fun K => if touches K x = true then
        |term K| * Real.exp (reserveExponent K : ℝ) else 0) ∧
      (∑' K, if touches K x = true then
        |term K| * Real.exp (reserveExponent K : ℝ) else 0) ≤ ε := by
    simpa [term, touches, reserveExponent, ε] using hAnchoredClusters
  have hReserve : ∀ N K, term K ≠ 0 →
      ClusterMeetsSupport touches K A → ClusterMeetsSet touches K (boundary N) →
        (β / 24 * distance N : ℝ) ≤ (reserveExponent K : ℝ) := by
    intro N K hterm hA hB
    have hcoeff := matchingSectorUrsellTupleTerm_ne_zero_implies_coefficient β K hterm
    have hgeom := matchingSectorUrsellTuple_reserve_of_nonzeroCoefficient M β hβ K
      hcoeff A (boundary N) hA hB
    change (β / 24 * matchingSectorInterfaceBoundaryDistance A (boundary N) : ℝ) ≤
      β / 4 * (matchingSectorUrsellTupleMass K : ℝ)
    exact hgeom
  have hMissing : ∀ N K, ClusterMeetsSupport touches K A → admitted N K = false →
      ClusterMeetsSet touches K (boundary N) := by
    intro N K hA hmiss
    exact matchingSectorUrsellTuple_missing_touchesBoundary M hM N K (by
      simpa [admitted] using hmiss)
  have hExhausts : ∀ K, ∀ᶠ N : ℕ in atTop, admitted N K = true := by
    intro K
    simpa [admitted] using matchingSectorUrsellTuple_eventually_admitted M hM K
  have hCutoff := clusterPotential_cutoff_error_le_boundaryTail_of_nonzeroTermReserve
    term touches reserveExponent admitted A boundary distance ε (β / 24)
    (fun S => (hCluster S).2) hAnchored (by positivity) hReserve hMissing
  have hLimit := clusterPotential_cutoff_tendsto term touches admitted A
    (hCluster A).2 hExhausts
  have hFinite := isingRestrictedGas_finiteBounds_of_clusterConvergence
    term touches reserveExponent U ε hCluster hAnchored hUClusters
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [term, touches, ε] using hFinite.1
  · simpa [term, touches, ε] using hFinite.2
  · intro N
    simpa [term, touches, admitted, boundary, distance, ε] using hCutoff N
  · simpa [term, touches, admitted] using hLimit
  · intro v hv
    have hShift := matchingSectorPeriodShift_ursellReindexingData M v hv β
    exact clusterPotential_translationCovariant term touches A
      (Equiv.refl _) (matchingSectorPlaquetteTranslation M v) hShift.1 hShift.2

/-! **Statement — actual period reindexing data.**

* Matching sector and period shift: `M`, `v`, and `hv`.
* Inverse temperature and ordered cluster carrier: `β` and `MatchingSectorUrsellTuple`.
* `hTerm`: equality for the source ordered-tuple Ursell term in the first conjunct.
* `hTouches`: equality for quotient plaquette support incidence in the second conjunct.
-/

end TiltedIsing.Impl.Ising

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PlanarContourPathBudget
public import TiltedIsing.Impl.Interface.Perturbation
public import TiltedIsing.External.Defs.UrsellCoefficient

import Mathlib.Tactic

/-!
# Full-lattice ordered-cluster contact labels

The planar labels are ordered clusters of zero-end `PlanarContour`s. Their finite carrier is the
union of the closed plaquette neighborhoods of the contour boundaries, and their coefficient
includes the ordered-cluster factorial (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RGExternalDraft
open TiltedIsing.Impl.Tetris

noncomputable section

/-- Ordered planar contour tuples in the Ursell expansion. -/
abbrev PlanarIsingContourCluster := Σ k : ℕ, Fin (k + 1) → PlanarContour

/-- A finite planar contour is countable because its finite filling support determines its
zero-end filling. -/
noncomputable instance instCountablePlanarContour : Countable PlanarContour := by
  classical
  let support : PlanarContour → Finset Cube := fun γ => γ.filling_finite.toFinset
  have hinj : Function.Injective support := by
    intro γ δ h
    have hfilling : γ.filling = δ.filling := by
      funext x
      have hmem : x ∈ support γ ↔ x ∈ support δ := by rw [h]
      have htrue : γ.filling x = true ↔ δ.filling x = true := by
        simpa [support] using hmem
      cases hγ : γ.filling x <;> cases hδ : δ.filling x <;> simp_all
    cases γ with
    | mk f hf hb hbf hc =>
      cases δ with
      | mk f' hf' hb' hbf' hc' =>
        cases hfilling
        rfl
  exact hinj.countable

/-- The full-lattice ordered cluster label carrier is countable. -/
noncomputable instance instCountablePlanarIsingContourCluster :
    Countable PlanarIsingContourCluster := by
  dsimp [PlanarIsingContourCluster]
  infer_instance

/-- The incompatibility graph coefficient of an ordered planar contour cluster. -/
def planarIsingClusterUrsellCoefficient (X : PlanarIsingContourCluster) : ℂ :=
  ursellCoefficient planarContourIncompatible X.2

/-- The finite incompatibility graph on the contour indices of an ordered planar cluster. -/
def planarIsingClusterIncompatibilityGraph (X : PlanarIsingContourCluster) :
    SimpleGraph (Fin (X.1 + 1)) :=
  SimpleGraph.fromRel fun i j => planarContourIncompatible (X.2 i) (X.2 j)

private def planarFiniteGraphToSimpleGraph {k : ℕ} (E : FiniteGraph k) :
    SimpleGraph (Fin (k + 1)) := SimpleGraph.fromRel (graphAdjacent E)

private theorem planarFiniteGraphToSimpleGraph_adj {k : ℕ} (E : FiniteGraph k)
    (i j : Fin (k + 1)) :
    (planarFiniteGraphToSimpleGraph E).Adj i j ↔ graphAdjacent E i j := by
  simp only [planarFiniteGraphToSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases lt_trichotomy i j with hij | heq | hji
      · simpa [graphAdjacent, hij, not_lt_of_ge hij.le] using h
      · subst j
        simp [graphAdjacent] at h
      · simpa [graphAdjacent, hji, not_lt_of_ge hji.le] using h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hEq
    subst j
    simp [graphAdjacent] at h

private theorem planarFiniteGraph_connected_iff {k : ℕ} (E : FiniteGraph k) :
    graphConnected E ↔ (planarFiniteGraphToSimpleGraph E).Connected := by
  let G := planarFiniteGraphToSimpleGraph E
  constructor
  · intro h
    rw [SimpleGraph.connected_iff]
    constructor
    · intro i j
      rw [G.reachable_iff_reflTransGen]
      induction h i j with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b hprev hstep ih =>
          exact Relation.ReflTransGen.tail ih ((planarFiniteGraphToSimpleGraph_adj E a b).mpr hstep)
    · exact ⟨0⟩
  · intro h i j
    have hreach : G.Reachable i j := h.preconnected i j
    rw [G.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hprev hstep ih =>
        exact Relation.ReflTransGen.tail ih ((planarFiniteGraphToSimpleGraph_adj E a b).mp hstep)

private theorem planarGraphWeight_zero_of_badEdge
    (X : PlanarIsingContourCluster) (E : FiniteGraph X.1)
    {i j : Fin (X.1 + 1)} (hij : i < j)
    (hE : (⟨(i, j), hij⟩ : FiniteGraphEdge X.1) ∈ E)
    (hbad : ¬ planarContourIncompatible (X.2 i) (X.2 j)) :
    graphWeight planarContourIncompatible X.2 E = 0 := by
  classical
  unfold graphWeight
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hij, hE, hbad]

private theorem planarIsingClusterUrsellCoefficient_zero_of_disconnected
    (X : PlanarIsingContourCluster)
    (hnot : ¬ (planarIsingClusterIncompatibilityGraph X).Connected) :
    planarIsingClusterUrsellCoefficient X = 0 := by
  classical
  unfold planarIsingClusterUrsellCoefficient ursellCoefficient
  apply Finset.sum_eq_zero
  intro E hE
  by_cases hconn : graphConnected E
  · let G := planarFiniteGraphToSimpleGraph E
    let H := planarIsingClusterIncompatibilityGraph X
    have hGconn : G.Connected := (planarFiniteGraph_connected_iff E).mp hconn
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
    have hnotForward : ¬ planarContourIncompatible (X.2 i) (X.2 j) := by
      intro hrel
      apply hnotAdj
      change i ≠ j ∧
        (planarContourIncompatible (X.2 i) (X.2 j) ∨
          planarContourIncompatible (X.2 j) (X.2 i))
      exact ⟨hne, Or.inl hrel⟩
    have hEadj : graphAdjacent E i j :=
      (planarFiniteGraphToSimpleGraph_adj E i j).mp hadj
    rcases lt_trichotomy i j with hij | heq | hji
    · have hmem : (⟨(i, j), hij⟩ : FiniteGraphEdge X.1) ∈ E := by
        simpa [graphAdjacent, hij] using hEadj
      have hweight := planarGraphWeight_zero_of_badEdge X E hij hmem hnotForward
      simp [hconn, hweight]
    · subst j
      exact (hadj.1 rfl).elim
    · have hmem : (⟨(j, i), hji⟩ : FiniteGraphEdge X.1) ∈ E := by
        have hsymm : graphAdjacent E j i := by
          simpa [graphAdjacent, hji, not_lt_of_ge hji.le] using hEadj
        simpa [graphAdjacent, hji] using hsymm
      have hnotReverse : ¬ planarContourIncompatible (X.2 j) (X.2 i) := by
        intro hrel
        apply hnotAdj
        change i ≠ j ∧
          (planarContourIncompatible (X.2 i) (X.2 j) ∨
            planarContourIncompatible (X.2 j) (X.2 i))
        exact ⟨hne, Or.inr hrel⟩
      have hweight := planarGraphWeight_zero_of_badEdge X E hji hmem hnotReverse
      simp [hconn, hweight]
  · simp [hconn]

/-- A nonzero planar Ursell coefficient forces the contour incompatibility graph to be
connected (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
theorem planarIsingClusterUrsellCoefficient_ne_zero_implies_connected
    (X : PlanarIsingContourCluster)
    (hcoeff : planarIsingClusterUrsellCoefficient X ≠ 0) :
    (planarIsingClusterIncompatibilityGraph X).Connected := by
  classical
  by_contra hnot
  exact hcoeff (planarIsingClusterUrsellCoefficient_zero_of_disconnected X hnot)

/-- The contact labels retain precisely the ordered clusters with nonzero Ursell coefficient. -/
abbrev PlanarIsingContactLabel :=
  {X : PlanarIsingContourCluster // planarIsingClusterUrsellCoefficient X ≠ 0}

/-- The closed neighborhood of a planar plaquette, including the plaquette itself. -/
def planarClosedPlaquetteNeighbors (p : Bond) : Finset Bond :=
  insert p (planarPlaquetteNeighbor_card_le p).1.toFinset

theorem planarClosedPlaquetteNeighbors_card_le (p : Bond) :
    (planarClosedPlaquetteNeighbors p).card ≤ 19 := by
  unfold planarClosedPlaquetteNeighbors
  calc
    _ ≤ ((planarPlaquetteNeighbor_card_le p).1.toFinset).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ 18 + 1 := by
      gcongr
      rw [← Set.ncard_eq_toFinset_card _ (planarPlaquetteNeighbor_card_le p).1]
      exact (planarPlaquetteNeighbor_card_le p).2

@[simp] theorem mem_planarClosedPlaquetteNeighbors (p q : Bond) :
    q ∈ planarClosedPlaquetteNeighbors p ↔ p = q ∨ planarPlaquetteGraph.Adj p q := by
  simp [planarClosedPlaquetteNeighbors, eq_comm, SimpleGraph.mem_neighborSet]

private def planarUnitCubeA (i : Fin 3) : Bond := ((0 : Cube), i)

private def planarUnitCubeB (i : Fin 3) : Bond := (-TiltedIsing.unitVec i, i)

@[expose] def planarUnitCubeFilling : Cube → Bool := fun x => decide (x = 0)

private theorem planarUnitCubeBoundary_at (x : Cube) (i : Fin 3) :
    (decide (x = 0) ≠ decide (x + TiltedIsing.unitVec i = 0)) ↔
      x = 0 ∨ x = -TiltedIsing.unitVec i := by
  have hsum : x + TiltedIsing.unitVec i = 0 ↔ x = -TiltedIsing.unitVec i := by
    constructor
    · intro h
      have h' := congrArg (fun y : Cube => y + -TiltedIsing.unitVec i) h
      simpa [add_assoc] using h'
    · intro h
      rw [h]
      simp
  by_cases hx : x = 0
  · subst x
    fin_cases i <;> simp [TiltedIsing.unitVec]
  · simp [hx, hsum]

private theorem planarUnitCubeFilling_boundary :
    planarFillingBoundary planarUnitCubeFilling =
      ({planarUnitCubeA 0, planarUnitCubeA 1, planarUnitCubeA 2,
        planarUnitCubeB 0, planarUnitCubeB 1, planarUnitCubeB 2} : Set Bond) := by
  ext ⟨x, i⟩
  change (decide (x = 0) ≠ decide (x + TiltedIsing.unitVec i = 0)) ↔
    (x, i) ∈ ({planarUnitCubeA 0, planarUnitCubeA 1, planarUnitCubeA 2,
      planarUnitCubeB 0, planarUnitCubeB 1, planarUnitCubeB 2} : Set Bond)
  rw [planarUnitCubeBoundary_at]
  fin_cases i <;>
    simp [planarFillingBoundary, planarUnitCubeFilling, planarUnitCubeA,
      planarUnitCubeB, TiltedIsing.unitVec]

private theorem planarUnitCubeAdj_AA {i j : Fin 3} (hij : i ≠ j) :
    planarPlaquetteGraph.Adj (planarUnitCubeA i) (planarUnitCubeA j) := by
  have hne : planarUnitCubeA i ≠ planarUnitCubeA j := by
    intro h
    exact hij (congrArg Prod.snd h)
  change _ ∧ (_ ∨ _)
  exact ⟨hne, Or.inl ⟨hne, 0, i, j, hij, Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩

private theorem planarUnitCubeAdj_AB {i j : Fin 3} (hij : i ≠ j) :
    planarPlaquetteGraph.Adj (planarUnitCubeA i) (planarUnitCubeB j) := by
  have hne : planarUnitCubeA i ≠ planarUnitCubeB j := by
    intro h
    exact hij (congrArg Prod.snd h)
  change _ ∧ (_ ∨ _)
  refine ⟨hne, Or.inl ⟨hne, -TiltedIsing.unitVec j, i, j, hij,
    Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inl rfl)⟩⟩
  simp [planarUnitCubeA, TiltedIsing.unitVec]

private theorem planarUnitCubeBoundary_connected :
    (planarPlaquetteGraph.induce
      (planarFillingBoundary planarUnitCubeFilling)).Connected := by
  rw [planarUnitCubeFilling_boundary]
  let S : Set Bond := {planarUnitCubeA 0, planarUnitCubeA 1, planarUnitCubeA 2,
    planarUnitCubeB 0, planarUnitCubeB 1, planarUnitCubeB 2}
  let G := planarPlaquetteGraph
  change (G.induce S).Connected
  have hA : ∀ i, planarUnitCubeA i ∈ S := by
    intro i
    fin_cases i <;> simp [S, planarUnitCubeA]
  let root : {p : Bond // p ∈ S} := ⟨planarUnitCubeA 0, hA 0⟩
  letI : Nonempty {p : Bond // p ∈ S} := ⟨root⟩
  have hApath : ∀ i : Fin 3,
      (G.induce S).Reachable root ⟨planarUnitCubeA i, hA i⟩ := by
    intro i
    by_cases hi : (0 : Fin 3) = i
    · subst i
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (planarUnitCubeAdj_AA hi)
  have hall : ∀ x : {p : Bond // p ∈ S}, (G.induce S).Reachable root x := by
    intro x
    rcases x with ⟨p, hp⟩
    simp [S] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    · subst p
      exact hApath 0
    · subst p
      exact hApath 1
    · subst p
      exact hApath 2
    · subst p
      have hpath := hApath 1
      have hadj : (G.induce S).Adj ⟨planarUnitCubeA 1, hA 1⟩
          ⟨planarUnitCubeB 0, by simp [S]⟩ := planarUnitCubeAdj_AB (by decide)
      exact hpath.trans hadj.reachable
    · subst p
      have hpath := hApath 0
      have hadj : (G.induce S).Adj ⟨planarUnitCubeA 0, hA 0⟩
          ⟨planarUnitCubeB 1, by simp [S]⟩ := planarUnitCubeAdj_AB (by decide)
      exact hpath.trans hadj.reachable
    · subst p
      have hpath := hApath 0
      have hadj : (G.induce S).Adj ⟨planarUnitCubeA 0, hA 0⟩
          ⟨planarUnitCubeB 2, by simp [S]⟩ := planarUnitCubeAdj_AB (by decide)
      exact hpath.trans hadj.reachable
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

/-- A concrete nonempty finite zero-end contour on the full lattice. -/
noncomputable def planarUnitCubeContour : PlanarContour where
  filling := planarUnitCubeFilling
  filling_finite := by
    have hfill : {x | planarUnitCubeFilling x = true} = {0} := by
      ext x
      simp [planarUnitCubeFilling]
    rw [hfill]
    exact Set.finite_singleton 0
  boundary_nonempty := by
    rw [planarUnitCubeFilling_boundary]
    exact ⟨planarUnitCubeA 0, by simp⟩
  boundary_finite := by
    rw [planarUnitCubeFilling_boundary]
    simp
  boundary_connected := by
    simpa [planarUnitCubeFilling] using planarUnitCubeBoundary_connected

/-- The single-contour planar Ursell label has coefficient one. -/
def planarUnitCubeCluster : PlanarIsingContourCluster :=
  ⟨0, fun _ => planarUnitCubeContour⟩

theorem planarUnitCubeCluster_coefficient :
    planarIsingClusterUrsellCoefficient planarUnitCubeCluster = 1 := by
  classical
  have hEdgeEmpty : IsEmpty (FiniteGraphEdge 0) := by
    refine ⟨fun e => ?_⟩
    have heq : e.val.1 = e.val.2 := Fin.ext (by omega)
    exact (not_lt_of_ge heq.ge) e.property
  letI : Subsingleton (FiniteGraph 0) := ⟨fun E F => by
    apply Finset.ext
    intro e
    exact isEmptyElim e⟩
  change ursellCoefficient planarContourIncompatible (fun _ : Fin 1 => planarUnitCubeContour) = 1
  unfold ursellCoefficient
  rw [Fintype.sum_eq_single (∅ : FiniteGraph 0)]
  · have hconn : graphConnected (∅ : FiniteGraph 0) := by
      intro i j
      have hij : i = j := Fin.ext (by omega)
      subst j
      exact Relation.ReflTransGen.refl
    rw [if_pos hconn]
    simp [graphWeight]
  · intro E hE
    exact (hE (Subsingleton.elim E ∅)).elim

/-- The planar contact-label family is nonempty, with a retained one-contour cluster. -/
theorem planarIsingContactLabels_nonempty : Nonempty PlanarIsingContactLabel := by
  refine ⟨⟨planarUnitCubeCluster, ?_⟩⟩
  rw [planarUnitCubeCluster_coefficient]
  norm_num

/-- The full-lattice contact carrier of a planar ordered contour cluster. -/
def planarIsingClusterContactCarrier (X : PlanarIsingContourCluster) : Finset Bond := by
  classical
  exact Finset.univ.biUnion fun i : Fin (X.1 + 1) =>
    (planarContourBoundarySupport (X.2 i)).biUnion planarClosedPlaquetteNeighbors

/-- The union of the constituent contour boundaries of an ordered planar cluster. -/
def planarIsingClusterBoundarySupport (X : PlanarIsingContourCluster) : Finset Bond := by
  classical
  exact Finset.univ.biUnion fun i : Fin (X.1 + 1) =>
    planarContourBoundarySupport (X.2 i)

private theorem planarContourIncompatible_symm {γ δ : PlanarContour}
    (h : planarContourIncompatible γ δ) : planarContourIncompatible δ γ := by
  rcases h with ⟨p, hp, q, hq, hrel⟩
  refine ⟨q, hq, p, hp, ?_⟩
  rcases hrel with heq | hadj
  · exact Or.inl heq.symm
  · exact Or.inr hadj.symm

/-- Plaquettes carried by the contour indices visited by an incompatibility walk. -/
private noncomputable def planarIsingClusterWalkSupport
    (X : PlanarIsingContourCluster) (i : Fin (X.1 + 1)) {j : Fin (X.1 + 1)}
    (w : (planarIsingClusterIncompatibilityGraph X).Walk i j) : Finset Bond := by
  classical
  exact w.support.toFinset.biUnion fun k => planarContourBoundarySupport (X.2 k)

/-- The union of boundaries visited by an incompatibility walk is connected. -/
private theorem planarIsingClusterWalkSupport_connected
    (X : PlanarIsingContourCluster) (i : Fin (X.1 + 1)) {j : Fin (X.1 + 1)}
    (w : (planarIsingClusterIncompatibilityGraph X).Walk i j) :
    (planarPlaquetteGraph.induce
      (planarIsingClusterWalkSupport X i w : Set Bond)).Connected := by
  classical
  let G := planarPlaquetteGraph
  induction w with
  | @nil u =>
      have hset : planarIsingClusterWalkSupport X u
          (SimpleGraph.Walk.nil :
            (planarIsingClusterIncompatibilityGraph X).Walk u u) =
          planarContourBoundarySupport (X.2 u) := by
        ext p
        simp [planarIsingClusterWalkSupport]
      rw [hset]
      have hcoe : (planarContourBoundarySupport (X.2 u) : Set Bond) =
          planarFillingBoundary (X.2 u).filling := by
        ext p
        exact mem_planarContourBoundarySupport (X.2 u) p
      rw [hcoe]
      exact (X.2 u).boundary_connected
  | @cons u v z hadj w ih =>
      let A := planarContourBoundarySupport (X.2 u)
      let B := planarIsingClusterWalkSupport X v w
      have hA : (G.induce (A : Set Bond)).Connected := by
        change (G.induce (planarContourBoundarySupport (X.2 u) : Set Bond)).Connected
        have hcoe : (planarContourBoundarySupport (X.2 u) : Set Bond) =
            planarFillingBoundary (X.2 u).filling := by
          ext p
          exact mem_planarContourBoundarySupport (X.2 u) p
        rw [hcoe]
        exact (X.2 u).boundary_connected
      have hB : (G.induce (B : Set Bond)).Connected := by
        simpa [B, G] using ih
      have hIncomp : planarContourIncompatible (X.2 u) (X.2 v) := by
        rcases hadj with ⟨_, hrel⟩
        rcases hrel with hUV | hVU
        · exact hUV
        · exact planarContourIncompatible_symm hVU
      rcases hIncomp with ⟨p, hpA, q, hqV, hcontact⟩
      have hvWalk : v ∈ w.support := by simp
      have hqB : q ∈ B := by
        exact Finset.mem_biUnion.mpr
          ⟨v, List.mem_toFinset.mpr hvWalk,
            (mem_planarContourBoundarySupport (X.2 v) q).mpr hqV⟩
      have hpA' : p ∈ A := (mem_planarContourBoundarySupport (X.2 u) p).mpr hpA
      have hUnion : (G.induce ((A ∪ B : Finset Bond) : Set Bond)).Connected := by
        rcases hcontact with hpq | hpq
        · have hmeet : ((↑A : Set Bond) ∩ (↑B : Set Bond)).Nonempty := by
            refine ⟨p, ?_⟩
            constructor
            · exact Finset.mem_coe.mpr hpA'
            · exact Finset.mem_coe.mpr (by rw [hpq]; exact hqB)
          have hconn : (G.induce ((A : Set Bond) ∪ (B : Set Bond))).Connected :=
            G.induce_union_connected hA.preconnected hB.preconnected hmeet
          have hset : (↑(A ∪ B) : Set Bond) = (A : Set Bond) ∪ (B : Set Bond) := by
            ext x
            simp
          rw [hset]
          exact hconn
        · have hconn : (G.induce ((A : Set Bond) ∪ (B : Set Bond))).Connected :=
            G.connected_induce_union hA.preconnected hB.preconnected
              (Finset.mem_coe.mpr hpA') (Finset.mem_coe.mpr hqB) hpq
          have hset : (↑(A ∪ B) : Set Bond) = (A : Set Bond) ∪ (B : Set Bond) := by
            ext x
            simp
          rw [hset]
          exact hconn
      have hsupport : planarIsingClusterWalkSupport X u (w.cons hadj) = A ∪ B := by
        simp [planarIsingClusterWalkSupport, A, B, G]
      rw [hsupport]
      exact hUnion

/-- Nonzero Ursell coefficient gives a connected union of contour boundaries. -/
theorem planarIsingClusterBoundarySupport_connected_of_nonzeroCoefficient
    (X : PlanarIsingContourCluster)
    (hcoeff : planarIsingClusterUrsellCoefficient X ≠ 0) :
    (planarPlaquetteGraph.induce
      (planarIsingClusterBoundarySupport X : Set Bond)).Connected := by
  classical
  let G := planarPlaquetteGraph
  let root : Fin (X.1 + 1) := ⟨0, Nat.zero_lt_succ X.1⟩
  let path : ∀ j : Fin (X.1 + 1),
      (planarIsingClusterIncompatibilityGraph X).Walk root j := fun j =>
    Classical.choice (planarIsingClusterUrsellCoefficient_ne_zero_implies_connected X hcoeff root j)
  let patch : Fin (X.1 + 1) → Set Bond :=
    fun j => planarIsingClusterWalkSupport X root (path j)
  let patches : Set (Set Bond) := Set.range patch
  obtain ⟨p₀, hp₀⟩ := (X.2 root).boundary_nonempty
  have hPatches : patches.Nonempty := ⟨patch root, ⟨root, rfl⟩⟩
  have hPairwise : ∀ {s t}, s ∈ patches → t ∈ patches → (s ∩ t).Nonempty := by
    intro s t hs ht
    rcases hs with ⟨i, rfl⟩
    rcases ht with ⟨j, rfl⟩
    have hrooti : root ∈ (path i).support := SimpleGraph.Walk.start_mem_support _
    have hrootj : root ∈ (path j).support := SimpleGraph.Walk.start_mem_support _
    have hpi : p₀ ∈ patch i := by
      change p₀ ∈ planarIsingClusterWalkSupport X root (path i)
      apply Finset.mem_biUnion.mpr
      refine ⟨root, List.mem_toFinset.mpr hrooti, ?_⟩
      exact (X.2 root).boundary_finite.mem_toFinset.mpr hp₀
    have hpj : p₀ ∈ patch j := by
      change p₀ ∈ planarIsingClusterWalkSupport X root (path j)
      apply Finset.mem_biUnion.mpr
      refine ⟨root, List.mem_toFinset.mpr hrootj, ?_⟩
      exact (X.2 root).boundary_finite.mem_toFinset.mpr hp₀
    exact ⟨p₀, hpi, hpj⟩
  have hPatchConnected : ∀ {s}, s ∈ patches → (G.induce s).Connected := by
    rintro s ⟨j, rfl⟩
    exact planarIsingClusterWalkSupport_connected X root (path j)
  have hunion : (G.induce (⋃₀ patches)).Connected :=
    G.induce_sUnion_connected_of_pairwise_not_disjoint hPatches hPairwise hPatchConnected
  have hsUnion : (⋃₀ patches : Set Bond) =
      (planarIsingClusterBoundarySupport X : Set Bond) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_sUnion.mp hp with ⟨s, hs, hps⟩
      rcases hs with ⟨j, rfl⟩
      change p ∈ planarIsingClusterWalkSupport X root (path j) at hps
      rcases Finset.mem_biUnion.mp hps with ⟨i, hi, hpi⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpi⟩)
    · intro hp
      change p ∈ planarIsingClusterBoundarySupport X at hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
      have hiPath : i ∈ (path i).support := SimpleGraph.Walk.end_mem_support _
      apply Set.mem_sUnion.mpr
      refine ⟨patch i, ⟨i, rfl⟩, ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨i, List.mem_toFinset.mpr hiPath, hpi⟩)
  rw [← hsUnion]
  exact hunion

/-- Total contour mass of a planar ordered cluster. -/
def planarIsingClusterMass (X : PlanarIsingContourCluster) : ℕ :=
  ∑ i : Fin (X.1 + 1), planarContourSize (X.2 i)

/-- The source coefficient `b_X=-φᵀ(X)/k!` for the ordered planar cluster. -/
def planarIsingClusterCoefficient (X : PlanarIsingContourCluster) : ℝ :=
  -((planarIsingClusterUrsellCoefficient X).re / (Nat.factorial (X.1 + 1) : ℝ))

/-- The full-lattice cluster activity at the interface parameter `t`. -/
def planarIsingClusterActivity (t : ℝ) (X : PlanarIsingContourCluster) : ℝ :=
  planarIsingClusterCoefficient X * Real.exp (-t * (planarIsingClusterMass X : ℝ))

theorem planarIsingClusterMass_pos (X : PlanarIsingContourCluster) :
    1 ≤ planarIsingClusterMass X := by
  unfold planarIsingClusterMass
  have hpos (i : Fin (X.1 + 1)) : 1 ≤ planarContourSize (X.2 i) := by
    apply Nat.succ_le_iff.mpr
    dsimp [planarContourSize]
    rw [Set.ncard_eq_toFinset_card _ (X.2 i).boundary_finite]
    exact Finset.card_pos.mpr ⟨(X.2 i).boundary_nonempty.choose,
      (X.2 i).boundary_finite.mem_toFinset.mpr
        (X.2 i).boundary_nonempty.choose_spec⟩
  have hfirst := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : Fin (X.1 + 1) => planarContourSize (X.2 i))
    (fun i hi => Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.zero_lt_succ X.1⟩)
  have hone : 1 ≤ planarContourSize (X.2 ⟨0, Nat.zero_lt_succ X.1⟩) := hpos _
  exact hone.trans hfirst

theorem planarIsingClusterContactCarrier_card_le (X : PlanarIsingContourCluster) :
    (planarIsingClusterContactCarrier X).card ≤ 19 * planarIsingClusterMass X := by
  classical
  calc
    (planarIsingClusterContactCarrier X).card ≤
        ∑ i : Fin (X.1 + 1),
          ((planarContourBoundarySupport (X.2 i)).biUnion
            planarClosedPlaquetteNeighbors).card := by
      unfold planarIsingClusterContactCarrier
      exact Finset.card_biUnion_le
    _ ≤ ∑ i : Fin (X.1 + 1),
        ∑ p ∈ planarContourBoundarySupport (X.2 i),
          (planarClosedPlaquetteNeighbors p).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.card_biUnion_le
    _ ≤ ∑ i : Fin (X.1 + 1),
        ∑ _p ∈ planarContourBoundarySupport (X.2 i), 19 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro p hp
      exact planarClosedPlaquetteNeighbors_card_le p
    _ = 19 * planarIsingClusterMass X := by
      simp [planarIsingClusterMass, planarContourBoundarySupport_card,
        Finset.sum_const, nsmul_eq_mul, Nat.mul_comm]
      rw [Finset.mul_sum]

/-- The contact carrier of a retained planar cluster is connected: incompatibility connects the
constituent boundaries, and taking closed edge-neighborhoods preserves connectedness. -/
theorem planarIsingClusterContactCarrier_connected_of_nonzeroCoefficient
    (X : PlanarIsingContourCluster)
    (hcoeff : planarIsingClusterUrsellCoefficient X ≠ 0) :
    (planarPlaquetteGraph.induce
      (planarIsingClusterContactCarrier X : Set Bond)).Connected := by
  classical
  let G := planarPlaquetteGraph
  let S := planarIsingClusterBoundarySupport X
  let N := planarIsingClusterContactCarrier X
  have hS : (G.induce (S : Set Bond)).Connected := by
    simpa [G, S] using
      planarIsingClusterBoundarySupport_connected_of_nonzeroCoefficient X hcoeff
  have hSN : (S : Set Bond) ⊆ (N : Set Bond) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hpi, ?_⟩
    exact (mem_planarClosedPlaquetteNeighbors p p).2 (Or.inl rfl)
  let inclusion : G.induce (S : Set Bond) →g G.induce (N : Set Bond) := {
    toFun := fun p => ⟨p.1, hSN p.2⟩
    map_rel' := by
      intro p q hpq
      exact hpq }
  have hN_nonempty : Nonempty {p : Bond // p ∈ (N : Set Bond)} := by
    let i : Fin (X.1 + 1) := ⟨0, Nat.zero_lt_succ X.1⟩
    obtain ⟨p, hp⟩ := (X.2 i).boundary_nonempty
    have hp' : p ∈ planarContourBoundarySupport (X.2 i) :=
      (X.2 i).boundary_finite.mem_toFinset.mpr hp
    have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp'⟩
    exact ⟨⟨p, hSN hpS⟩⟩
  letI : Nonempty {p : Bond // p ∈ (N : Set Bond)} := hN_nonempty
  refine ⟨?_⟩
  intro x y
  rcases Finset.mem_biUnion.mp x.2 with ⟨i, hi, hxi⟩
  rcases Finset.mem_biUnion.mp hxi with ⟨p, hp, hpx⟩
  have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
  have hpx' := (mem_planarClosedPlaquetteNeighbors p x.1).mp hpx
  rcases Finset.mem_biUnion.mp y.2 with ⟨j, hj, hyj⟩
  rcases Finset.mem_biUnion.mp hyj with ⟨q, hq, hqy⟩
  have hqS : q ∈ S := Finset.mem_biUnion.mpr ⟨j, hj, hq⟩
  have hqy' := (mem_planarClosedPlaquetteNeighbors q y.1).mp hqy
  let pS : {z : Bond // z ∈ (S : Set Bond)} := ⟨p, hpS⟩
  let qS : {z : Bond // z ∈ (S : Set Bond)} := ⟨q, hqS⟩
  let pN : {z : Bond // z ∈ (N : Set Bond)} := ⟨p, hSN hpS⟩
  let qN : {z : Bond // z ∈ (N : Set Bond)} := ⟨q, hSN hqS⟩
  have hx_to_p : (G.induce (N : Set Bond)).Reachable x pN := by
    rcases hpx' with heq | hadj
    · have heq' : x = pN := Subtype.ext heq.symm
      rw [heq']
    · have hadj' : (G.induce (N : Set Bond)).Adj x pN := by
        change G.Adj x.1 p
        exact SimpleGraph.Adj.symm hadj
      exact hadj'.reachable
  have hp_to_hq : (G.induce (N : Set Bond)).Reachable pN qN :=
    SimpleGraph.Reachable.map inclusion (hS.preconnected pS qS)
  have hq_to_y : (G.induce (N : Set Bond)).Reachable qN y := by
    rcases hqy' with heq | hadj
    · have heq' : qN = y := Subtype.ext heq
      rw [heq']
    · have hadj' : (G.induce (N : Set Bond)).Adj qN y := by
        change G.Adj q y.1
        exact hadj
      exact hadj'.reachable
  exact hx_to_p.trans (hp_to_hq.trans hq_to_y)

/-- Every ordered planar cluster has a nonempty contact carrier. -/
theorem planarIsingClusterContactCarrier_nonempty (X : PlanarIsingContourCluster) :
    (planarIsingClusterContactCarrier X).Nonempty := by
  classical
  let i : Fin (X.1 + 1) := ⟨0, Nat.zero_lt_succ X.1⟩
  obtain ⟨p, hp⟩ := (X.2 i).boundary_nonempty
  refine ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨p, (X.2 i).boundary_finite.mem_toFinset.mpr hp, ?_⟩
  exact (mem_planarClosedPlaquetteNeighbors p p).2 (Or.inl rfl)

end
end TiltedIsing.Impl.Ising

end

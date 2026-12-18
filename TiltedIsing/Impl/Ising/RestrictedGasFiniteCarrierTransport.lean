-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasCarrierTransport
public import TiltedIsing.Impl.Ising.RestrictedGasReserve
import Mathlib.Tactic

/-!
# Exact identification of the finite-height carriers

The finite-height image carrier is identified with the contour carrier at the same vertical
cutoff. The identification uses the physical top and bottom slabs and preserves the lifted
filling (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

private theorem finiteGraphAdjacent_symm {k : ℕ} (E : FiniteGraph k)
    {i j : Fin (k + 1)} (h : graphAdjacent E i j) : graphAdjacent E j i := by
  rcases lt_trichotomy i j with hij | heq | hji
  · simpa [graphAdjacent, hij, not_lt_of_ge hij.le] using h
  · subst j
    simp [graphAdjacent] at h
  · simpa [graphAdjacent, hji, not_lt_of_ge hji.le] using h

private theorem finiteGraphAdjacent_irrefl {k : ℕ} (E : FiniteGraph k)
    (i : Fin (k + 1)) : ¬ graphAdjacent E i i := by
  simp [graphAdjacent]

def finiteGraphToSimpleGraph {k : ℕ} (E : FiniteGraph k) :
    SimpleGraph (Fin (k + 1)) := SimpleGraph.fromRel (graphAdjacent E)

theorem finiteGraphToSimpleGraph_adj {k : ℕ} (E : FiniteGraph k)
    (i j : Fin (k + 1)) :
    (finiteGraphToSimpleGraph E).Adj i j ↔ graphAdjacent E i j := by
  simp only [finiteGraphToSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact finiteGraphAdjacent_symm E h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro hEq
    subst j
    exact finiteGraphAdjacent_irrefl E i h

def simpleGraphToFiniteGraph {k : ℕ} (G : SimpleGraph (Fin (k + 1))) :
    FiniteGraph k := by
  classical
  exact Finset.univ.filter fun e : FiniteGraphEdge k => G.Adj e.1.1 e.1.2

theorem simpleGraphToFiniteGraph_adj {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) (i j : Fin (k + 1)) :
    graphAdjacent (simpleGraphToFiniteGraph G) i j ↔ G.Adj i j := by
  classical
  by_cases hij : i < j
  · simp [graphAdjacent, simpleGraphToFiniteGraph, hij]
  · by_cases hji : j < i
    · have hne : j ≠ i := ne_of_lt hji
      rw [show graphAdjacent (simpleGraphToFiniteGraph G) i j =
          (G.Adj j i) by simp [graphAdjacent, simpleGraphToFiniteGraph, hij, hji, hne]]
      letI : Std.Symm G.Adj := G.symm
      constructor
      · intro h
        exact (Std.Symm.iff i j).mpr h
      · intro h
        exact (Std.Symm.iff i j).mp h
    · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp [graphAdjacent]

noncomputable def finiteGraphSimpleGraphEquiv (k : ℕ) :
    FiniteGraph k ≃ SimpleGraph (Fin (k + 1)) where
  toFun := finiteGraphToSimpleGraph
  invFun := simpleGraphToFiniteGraph
  left_inv E := by
    classical
    apply Finset.ext
    intro e
    change e ∈ Finset.univ.filter
        (fun e : FiniteGraphEdge k => (finiteGraphToSimpleGraph E).Adj e.1.1 e.1.2) ↔
      e ∈ E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      finiteGraphToSimpleGraph_adj, graphAdjacent]
    simp [e.2]
  right_inv G := by
    ext i j
    rw [finiteGraphToSimpleGraph_adj]
    exact simpleGraphToFiniteGraph_adj G i j

theorem graphConnected_iff_finiteGraphToSimpleGraphConnected {k : ℕ}
    (E : FiniteGraph k) :
    graphConnected E ↔ (finiteGraphToSimpleGraph E).Connected := by
  let G := finiteGraphToSimpleGraph E
  constructor
  · intro h
    rw [SimpleGraph.connected_iff]
    constructor
    · intro i j
      rw [G.reachable_iff_reflTransGen]
      induction h i j with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b hprev hstep ih =>
        exact Relation.ReflTransGen.tail ih
          ((finiteGraphToSimpleGraph_adj E a b).mpr hstep)
    · exact ⟨0⟩
  · intro h i j
    have hreach : G.Reachable i j := h.preconnected i j
    rw [G.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b hprev hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ((finiteGraphToSimpleGraph_adj E a b).mp hstep)

private def finiteHeightSourceStep (n Θ₁ Θ₂ : ℕ+) (Γ : Set Bond)
    (b b' : Bond) : Prop :=
  b ∈ Γ ∧ b' ∈ Γ ∧
    (TiltedIsing.PlaquetteAdj b b' ∨
      (b'.2 = b.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (b'.1 - b.1)))

private theorem finiteHeightSourceStep_samePlaquette
    {n Θ₁ Θ₂ : ℕ+} {L : AddSubgroup Cube} (M : HoneycombTorusMatching
      (diagonalLattice n Θ₁ Θ₂)) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {Γ : Set Bond} {b b' : Bond}
    (hb : b ∈ Γ) (hb' : b' ∈ Γ)
    (hp : MatchingCylinder.project L b = MatchingCylinder.project L b')
    (hL : L = contourSectorLattice n Θ₁ Θ₂ M) :
    finiteHeightSourceStep n Θ₁ Θ₂ Γ b b' := by
  rcases Prod.mk.inj hp with ⟨hbase, horient⟩
  have hdiff : b'.1 - b.1 ∈ L := by
    have hsub : b.1 - b'.1 ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    simpa only [neg_sub] using L.neg_mem hsub
  have hsource : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (b'.1 - b.1) := by
    rw [hL] at hdiff
    exact (restrictedGas_sectorPeriod_iff M hM (b'.1 - b.1)).mp
      (by simpa [contourSectorLattice] using hdiff)
  exact ⟨hb, hb', Or.inr ⟨horient.symm, hsource⟩⟩

private theorem finiteHeightPlaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem finiteHeightCylinderAdjacent_symm {L : AddSubgroup Cube}
    {p q : MatchingCylinder.Plaquette L}
    (h : MatchingCylinder.Adjacent L p q) : MatchingCylinder.Adjacent L q p := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  exact ⟨b', b, hb', hb, finiteHeightPlaquetteAdj_symm hadj⟩

private theorem finiteHeightGraphStep_to_source
    {n Θ₁ Θ₂ : ℕ+} {L : AddSubgroup Cube}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (Γ : Set Bond) (S : Finset (MatchingCylinder.Plaquette L))
    (memΓ : ∀ b, b ∈ Γ ↔ MatchingCylinder.project L b ∈ S)
    (hL : L = contourSectorLattice n Θ₁ Θ₂ M)
    (rep : MatchingCylinder.Plaquette L → Bond)
    (hrep : ∀ p, MatchingCylinder.project L (rep p) = p)
    {p q : MatchingCylinder.Plaquette L}
    (hp : p ∈ S) (hq : q ∈ S)
    (hadj : (MatchingCylinder.graph L).Adj p q) :
    Relation.ReflTransGen (finiteHeightSourceStep n Θ₁ Θ₂ Γ) (rep p) (rep q) := by
  have hadj' : MatchingCylinder.Adjacent L p q := by
    change p ≠ q ∧
      (MatchingCylinder.Adjacent L p q ∨ MatchingCylinder.Adjacent L q p) at hadj
    rcases hadj with ⟨_, h | h⟩
    · exact h
    · exact finiteHeightCylinderAdjacent_symm h
  rcases hadj' with ⟨a, b, ha, hb, hplaquette⟩
  have hmemA : a ∈ Γ := by
    exact (memΓ a).mpr (by rw [ha]; exact hp)
  have hmemB : b ∈ Γ := by
    exact (memΓ b).mpr (by rw [hb]; exact hq)
  have hmemP : rep p ∈ Γ := by
    exact (memΓ (rep p)).mpr (by rw [hrep]; exact hp)
  have hmemQ : rep q ∈ Γ := by
    exact (memΓ (rep q)).mpr (by rw [hrep]; exact hq)
  have hleft := finiteHeightSourceStep_samePlaquette M hM hmemP hmemA
    ((hrep p).trans ha.symm) hL
  have hmid : finiteHeightSourceStep n Θ₁ Θ₂ Γ a b :=
    ⟨hmemA, hmemB, Or.inl hplaquette⟩
  have hright := finiteHeightSourceStep_samePlaquette M hM hmemB hmemQ
    (hb.trans (hrep q).symm) hL
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hleft)
      (Relation.ReflTransGen.single hmid))
    (Relation.ReflTransGen.single hright)

private theorem finiteHeightSourceComponent_of_graphConnected
    {n Θ₁ Θ₂ : ℕ+} {L : AddSubgroup Cube}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (Γ : Set Bond) (S : Finset (MatchingCylinder.Plaquette L))
    (memΓ : ∀ b, b ∈ Γ ↔ MatchingCylinder.project L b ∈ S)
    (hL : L = contourSectorLattice n Θ₁ Θ₂ M)
    (hconn : ((MatchingCylinder.graph L).induce (S : Set _)).Connected)
    {b b' : Bond} (hb : b ∈ Γ) (hb' : b' ∈ Γ) :
    Relation.ReflTransGen (finiteHeightSourceStep n Θ₁ Θ₂ Γ) b b' := by
  classical
  let rep : MatchingCylinder.Plaquette L → Bond := fun p =>
    (Classical.choose (QuotientAddGroup.mk_surjective p.1), p.2)
  have hrep (p : MatchingCylinder.Plaquette L) :
      MatchingCylinder.project L (rep p) = p := by
    rcases p with ⟨q, i⟩
    apply Prod.ext
    · exact Classical.choose_spec (QuotientAddGroup.mk_surjective q)
    · rfl
  let G := (MatchingCylinder.graph L).induce (S : Set _)
  let p : {q : MatchingCylinder.Plaquette L // q ∈ S} :=
    ⟨MatchingCylinder.project L b, (memΓ b).mp hb⟩
  let q : {q : MatchingCylinder.Plaquette L // q ∈ S} :=
    ⟨MatchingCylinder.project L b', (memΓ b').mp hb'⟩
  have hpath : Relation.ReflTransGen G.Adj p q := by
    have hreach : G.Reachable p q := hconn p q
    exact (G.reachable_iff_reflTransGen p q).mp hreach
  have mapPath : ∀ {x y : {q : MatchingCylinder.Plaquette L // q ∈ S}},
      Relation.ReflTransGen G.Adj x y →
        Relation.ReflTransGen (finiteHeightSourceStep n Θ₁ Θ₂ Γ)
          (rep x.1) (rep y.1) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hprev hstep ih =>
      have hstep' : Relation.ReflTransGen (finiteHeightSourceStep n Θ₁ Θ₂ Γ)
          (rep x.1) (rep y.1) :=
        finiteHeightGraphStep_to_source M hM Γ S memΓ hL rep hrep
          x.2 y.2 hstep
      exact Relation.ReflTransGen.trans ih hstep'
  have hrepPath := mapPath hpath
  have hstart : finiteHeightSourceStep n Θ₁ Θ₂ Γ b (rep p.1) :=
    finiteHeightSourceStep_samePlaquette M hM hb
      ((memΓ (rep p.1)).mpr (by rw [hrep]; exact p.2))
      (hrep p.1).symm hL
  have hend : finiteHeightSourceStep n Θ₁ Θ₂ Γ (rep q.1) b' :=
    finiteHeightSourceStep_samePlaquette M hM
      ((memΓ (rep q.1)).mpr (by rw [hrep]; exact q.2)) hb'
      (hrep q.1) hL
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstart) hrepPath)
    (Relation.ReflTransGen.single hend)

theorem matchingSectorFiniteHeightContour_sourceSupport
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (η : MatchingSectorFiniteHeightContour M N) :
    IsContourSupport n Θ₁ Θ₂ N
      {b | MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈ η.1.val} := by
  classical
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let τ : Cube → Bool := fun c => MatchingCylinder.filling η.1 (QuotientAddGroup.mk c)
  let Γ : Set Bond := {b | MatchingCylinder.project L b ∈ η.1.val}
  have hperiodic : ∀ v, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v →
      Function.Periodic τ v := by
    intro v hv c
    have hvL : v ∈ L := by
      change v ∈ contourSectorLattice n Θ₁ Θ₂ M
      rw [contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
      exact (Lozenge.mem_physicalLattice n Θ₁ Θ₂ v).mpr hv
    have hclass : (QuotientAddGroup.mk (c + v) : CubeClass L) =
        QuotientAddGroup.mk c := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa using hvL
    change MatchingCylinder.filling η.1 (QuotientAddGroup.mk (c + v)) = _
    rw [hclass]
  have hτ : IsClosedContourConfig n Θ₁ Θ₂ N τ := by
    constructor
    · intro c
      constructor
      · have h := hperiodic (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ))
          ⟨1, 0, by simp⟩ c
        simpa [Prod.add_def, sub_eq_add_neg] using h
      · have h := hperiodic (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ))
          ⟨0, 1, by simp⟩ c
        simpa [Prod.add_def, sub_eq_add_neg] using h
    · constructor
      · intro c hc
        exact η.property.1 c hc
      · constructor
        · intro c hc
          exact η.property.2 c hc
        · intro c d hc hd
          change τ c = τ d
          change MatchingCylinder.filling η.1 (QuotientAddGroup.mk c) =
            MatchingCylinder.filling η.1 (QuotientAddGroup.mk d)
          rw [η.property.1 c hc, η.property.2 d hd]
  have hdis : disagreementBonds τ = Γ := by
    ext b
    have hboundary := Set.ext_iff.mp
      (matchingSector_boundary_eq n Θ₁ Θ₂ M η.1)
      (MatchingCylinder.project L b)
    change (τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2)) ↔
      MatchingCylinder.project L b ∈ η.1.val at hboundary
    change (τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2)) ↔
      MatchingCylinder.project L b ∈ η.1.val
    exact hboundary
  have hne : Γ.Nonempty := by
    rcases η.1.property.1 with ⟨p, hp⟩
    rcases p with ⟨q, i⟩
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨(c, i), ?_⟩
    change (QuotientAddGroup.mk c, i) ∈ η.1.val
    rw [hc]
    exact hp
  have hmem (b : Bond) : b ∈ Γ ↔
      MatchingCylinder.project L b ∈ η.1.val := Iff.rfl
  have hconn {b b' : Bond} (hb : b ∈ Γ) (hb' : b' ∈ Γ) :=
    finiteHeightSourceComponent_of_graphConnected M hM Γ η.1.val
      hmem (by rfl) η.1.property.2.1 hb hb'
  change IsContourSupport n Θ₁ Θ₂ N Γ
  refine ⟨τ, hτ, hdis, hne, ?_⟩
  intro b hb b' hb'
  have hpath := hconn hb hb'
  change Relation.ReflTransGen (finiteHeightSourceStep n Θ₁ Θ₂ Γ) b b' at hpath
  have htarget : finiteHeightSourceStep n Θ₁ Θ₂ Γ =
      (fun a a' => τ a.1 ≠ τ (a.1 + TiltedIsing.unitVec a.2) ∧
        τ a'.1 ≠ τ (a'.1 + TiltedIsing.unitVec a'.2) ∧
        (TiltedIsing.PlaquetteAdj a a' ∨
          (a'.2 = a.2 ∧ TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (a'.1 - a.1)))) := by
    funext a a'
    apply propext
    simp only [finiteHeightSourceStep]
    rw [← hdis]
    simp only [disagreementBonds, Set.mem_setOf_eq]
  simpa only [TiltedIsing.SamePlaquetteComponent, ← htarget] using hpath

/-- An contour at height `N` lies in the matching-sector height-`N` carrier. -/
@[expose] noncomputable def isingContourToFiniteHeightMatchingSector
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ N) : MatchingSectorFiniteHeightContour M N := by
  refine ⟨isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ, ?_⟩
  change (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c →
      filling (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ)
        (QuotientAddGroup.mk c) = false) ∧
    ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ N c →
      filling (isingContourToMatchingSector n Θ₁ Θ₂ N M hM γ)
        (QuotientAddGroup.mk c) = false
  constructor
  · intro c hc
    rw [isingContourToMatchingSector_filling]
    exact (contourFilling_spec n Θ₁ Θ₂ N γ).1.2.1 c hc
  · intro c hc
    rw [isingContourToMatchingSector_filling]
    exact (contourFilling_spec n Θ₁ Θ₂ N γ).1.2.2.1 c hc

/-- The physical Ising contour determined by a finite-height matching-sector contour. -/
@[expose] noncomputable def finiteHeightMatchingSectorToIsingContour
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (η : MatchingSectorFiniteHeightContour M N) : IsingContour n Θ₁ Θ₂ N :=
  ⟨{b | MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈ η.1.val},
    matchingSectorFiniteHeightContour_sourceSupport M hM N η⟩

/-- Every matching-sector contour admitted at height `N` comes from exactly one contour. -/
theorem isingContourToFiniteHeight_rightInverse
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (η : MatchingSectorFiniteHeightContour M N) :
    isingContourToFiniteHeightMatchingSector M hM N
      (finiteHeightMatchingSectorToIsingContour M hM N η) = η := by
  apply Subtype.ext
  apply Subtype.ext
  apply Finset.ext
  intro p
  change p ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM
      (finiteHeightMatchingSectorToIsingContour M hM N η)).val ↔ p ∈ η.1.val
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  calc
    p ∈ (isingContourToMatchingSector n Θ₁ Θ₂ N M hM
        (finiteHeightMatchingSectorToIsingContour M hM N η)).val ↔
        ∃ b ∈ (finiteHeightMatchingSectorToIsingContour M hM N η).1,
          matchingCylinderPlaquetteMk P b = p :=
      isingContourToMatchingSector_support_iff n Θ₁ Θ₂ N M hM
        (finiteHeightMatchingSectorToIsingContour M hM N η)
        (show MatchingCylinderPlaquette P from p)
    _ ↔ p ∈ η.1.val := by
      constructor
      · rintro ⟨b, hb, hbp⟩
        change MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈ η.1.val at hb
        change matchingCylinderPlaquetteMk P b ∈ η.1.val at hb
        rw [hbp] at hb
        exact hb
      · intro hp
        obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective p.1
        let b : Bond := (c, p.2)
        have hproj : matchingCylinderPlaquetteMk P b = p := by
          exact Prod.ext hc rfl
        have hb : b ∈ (finiteHeightMatchingSectorToIsingContour M hM N η).1 := by
          change MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈ η.1.val
          change matchingCylinderPlaquetteMk P b ∈ η.1.val
          rw [hproj]
          exact hp
        exact ⟨b, hb, hproj⟩

/-- The finite-height carrier and the admitted common-carrier subspace are equivalent. -/
@[expose] noncomputable def isingFiniteHeightContourEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) :
    IsingContour n Θ₁ Θ₂ N ≃ MatchingSectorFiniteHeightContour M N :=
  Equiv.ofBijective (isingContourToFiniteHeightMatchingSector M hM N) ⟨
    (by
      intro γ δ h
      exact isingContourToMatchingSector_injective n Θ₁ Θ₂ N M hM
        (congrArg Subtype.val h)),
    (by
      intro η
      exact ⟨finiteHeightMatchingSectorToIsingContour M hM N η,
        isingContourToFiniteHeight_rightInverse M hM N η⟩)⟩

/-- The ordered finite-height tuple carrier is identified with admitted common tuples. -/
@[expose] noncomputable def isingFiniteHeightTupleEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) :
    (Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) ≃
      MatchingSectorFiniteHeightUrsellTuple M N where
  toFun p := ⟨p.1, fun i => isingFiniteHeightContourEquiv M hM N (p.2 i)⟩
  invFun p := ⟨p.1, fun i => (isingFiniteHeightContourEquiv M hM N).symm (p.2 i)⟩
  left_inv p := by
    rcases p with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → IsingContour n Θ₁ Θ₂ N =>
      (⟨k, ys⟩ : Σ j : ℕ, Fin (j + 1) → IsingContour n Θ₁ Θ₂ N))
    funext i
    exact (isingFiniteHeightContourEquiv M hM N).left_inv (xs i)
  right_inv p := by
    rcases p with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorFiniteHeightContour M N =>
      (⟨k, ys⟩ : MatchingSectorFiniteHeightUrsellTuple M N))
    funext i
    exact (isingFiniteHeightContourEquiv M hM N).right_inv (xs i)

/-- Tuple inclusion commutes with the finite-height and common-carrier transports. -/
theorem isingFiniteHeightTupleEquiv_inclusion
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (K : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) :
    matchingSectorFiniteHeightTupleInclusion M N (isingFiniteHeightTupleEquiv M hM N K) =
      isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM K := by
  rcases K with ⟨k, xs⟩
  apply Sigma.ext rfl
  rfl

private theorem ursellCoefficient_congr_map {P Q : Type*} {k : ℕ}
    (relP : P → P → Prop) (relQ : Q → Q → Prop)
    (f : P → Q) (xs : Fin (k + 1) → P)
    (hrel : ∀ i j, relP (xs i) (xs j) ↔ relQ (f (xs i)) (f (xs j))) :
    ursellCoefficient relP xs = ursellCoefficient relQ (fun i => f (xs i)) := by
  classical
  unfold ursellCoefficient
  apply Finset.sum_congr rfl
  intro E hE
  congr 1
  unfold graphWeight
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : i < j
  · simp only [dif_pos hij]
    by_cases hEij : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
    · simp [hEij, hrel i j]
    · simp [hEij]
  · simp [hij]

/-- The finite-graph Ursell coefficient is preserved by the finite-height carrier map.
The proof uses the actual finite contour incompatibility equivalence, so the connected-graph sum
and its pair factors are unchanged (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorUrsellCoefficient_eq_ising
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) :
    matchingSectorUrsellCoefficient
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) =
      ursellCoefficient contoursIncompatible p.2 := by
  classical
  change ursellCoefficient Incompatible
      (fun i => isingContourToMatchingSector n Θ₁ Θ₂ N M hM (p.2 i)) = _
  exact (ursellCoefficient_congr_map contoursIncompatible Incompatible
    (isingContourToMatchingSector n Θ₁ Θ₂ N M hM) p.2
      (fun i j => isingContoursIncompatible_iff n Θ₁ Θ₂ N M hM
        (p.2 i) (p.2 j))).symm

/-- The common-carrier real Ursell term is the real part of the complex cluster summand.
Its activity and factorial conventions agree exactly (§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorUrsellTupleTerm_eq_isingClusterSummand_re
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ) (β : ℝ)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N) :
    matchingSectorUrsellTupleTerm β
        (isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p) =
      (clusterSummand contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) p).re := by
  classical
  rcases p with ⟨k, xs⟩
  change ((matchingSectorUrsellCoefficient
      (⟨k, fun i => isingContourToMatchingSector n Θ₁ Θ₂ N M hM (xs i)⟩ :
        MatchingSectorUrsellTuple n Θ₁ Θ₂ M)).re *
    (∏ i : Fin (k + 1), MatchingCylinder.activity β
      (isingContourToMatchingSector n Θ₁ Θ₂ N M hM (xs i))) /
      (Nat.factorial (k + 1) : ℝ)) =
    (clusterSummand contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ N) ⟨k, xs⟩).re
  have hcoef := matchingSectorUrsellCoefficient_eq_ising M hM N ⟨k, xs⟩
  have hcoef' : matchingSectorUrsellCoefficient
      (⟨k, fun i => isingContourToMatchingSector n Θ₁ Θ₂ N M hM (xs i)⟩ :
        MatchingSectorUrsellTuple n Θ₁ Θ₂ M) =
      ursellCoefficient contoursIncompatible xs := by
    simpa only [isingUrsellTupleToMatchingSector] using hcoef
  rw [hcoef']
  have hact := isingUrsellTupleToMatchingSector_activityProduct
    n Θ₁ Θ₂ N M hM β ⟨k, xs⟩
  have hact' : (∏ i : Fin (k + 1), MatchingCylinder.activity β
      (isingContourToMatchingSector n Θ₁ Θ₂ N M hM (xs i))) =
      ∏ i : Fin (k + 1), contourActivity n Θ₁ Θ₂ N β (xs i) := by
    simpa only [isingUrsellTupleToMatchingSector] using hact
  rw [hact']
  change ((ursellCoefficient contoursIncompatible xs).re *
      (∏ i : Fin (k + 1), contourActivity n Θ₁ Θ₂ N β (xs i)) /
        (Nat.factorial (k + 1) : ℝ)) =
    (((1 : ℂ) / (Nat.factorial (k + 1) : ℂ)) *
      (ursellCoefficient contoursIncompatible xs *
        ∏ i : Fin (k + 1), (contourActivity n Θ₁ Θ₂ N β (xs i) : ℂ))).re
  rw [← Complex.ofReal_prod]
  have hfac : (1 : ℂ) / (Nat.factorial (k + 1) : ℂ) =
      ((1 : ℝ) / (Nat.factorial (k + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hfac, ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.re_mul_ofReal]
  ring

/-- The common cutoff predicate is exactly the image of the finite-cylinder tuples. -/
theorem matchingSectorUrsellTupleAdmitted_iff_isingImage
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleAdmitted M N K = true ↔
      ∃ p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ N,
        isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p = K := by
  classical
  constructor
  · intro h
    have himage : ∃ K₀ : MatchingSectorFiniteHeightUrsellTuple M N,
        matchingSectorFiniteHeightTupleInclusion M N K₀ = K := by
      simpa [matchingSectorUrsellTupleAdmitted] using h
    rcases himage with ⟨K₀, hK₀⟩
    refine ⟨(isingFiniteHeightTupleEquiv M hM N).symm K₀, ?_⟩
    calc
      isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM
          ((isingFiniteHeightTupleEquiv M hM N).symm K₀) =
        matchingSectorFiniteHeightTupleInclusion M N
          (isingFiniteHeightTupleEquiv M hM N
            ((isingFiniteHeightTupleEquiv M hM N).symm K₀)) :=
          (isingFiniteHeightTupleEquiv_inclusion M hM N _).symm
      _ = matchingSectorFiniteHeightTupleInclusion M N K₀ := by simp
      _ = K := hK₀
  · rintro ⟨p, rfl⟩
    have himage : ∃ K₀ : MatchingSectorFiniteHeightUrsellTuple M N,
        matchingSectorFiniteHeightTupleInclusion M N K₀ =
          isingUrsellTupleToMatchingSector n Θ₁ Θ₂ N M hM p :=
      ⟨isingFiniteHeightTupleEquiv M hM N p,
        isingFiniteHeightTupleEquiv_inclusion M hM N p⟩
    simpa [matchingSectorUrsellTupleAdmitted] using himage

end TiltedIsing.Impl.Ising

end

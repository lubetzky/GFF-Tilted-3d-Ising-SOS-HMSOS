-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingContourKernelFillingGeometry
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic

/-!
# Contour budgets on matching cylinders

The contour activity estimates at §6.6.1 [`sec:ising-bubbles`], are indexed by the
infinite matching cylinder fixed. The support carrier below is the finite plaquette
support of a matching-cylinder contour; the filling is read from the contour witness.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Combinatorics
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open SimpleGraph

private def budgetTranslateBond (δ : Cube) (b : Bond) : Bond := (b.1 + δ, b.2)

private def budgetLocalCandidateBond (b : Bond) (j : Fin 3) (k : Fin 6) : Bond :=
  if k.val = 0 then (b.1, j)
  else if k.val = 1 then (b.1 + TiltedIsing.unitVec j, b.2)
  else if k.val = 2 then (b.1 + TiltedIsing.unitVec b.2, j)
  else if k.val = 3 then (b.1 - TiltedIsing.unitVec j, b.2)
  else if k.val = 4 then (b.1 - TiltedIsing.unitVec j, j)
  else (b.1 - TiltedIsing.unitVec j + TiltedIsing.unitVec b.2, j)

private def budgetLocalCandidates (b : Bond) : Finset Bond :=
  Finset.univ.biUnion fun j : Fin 3 =>
    Finset.univ.image (budgetLocalCandidateBond b j)

private theorem budgetLocalCandidate_mem (b : Bond) (j : Fin 3) (k : Fin 6) :
    budgetLocalCandidateBond b j k ∈ budgetLocalCandidates b := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

private theorem plaquetteAdj_mem_budgetLocalCandidates {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : b' ∈ budgetLocalCandidates b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  rcases hb with hb | hb | hb | hb
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, i) j 0
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, i) j 1
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, i) j 2
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, j) i 0
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, j) i 2
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c, j) i 1
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 3
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 4
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond, add_assoc] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 5
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 4
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 3
    · subst b'
      simpa [budgetLocalCandidates, budgetLocalCandidateBond, add_comm] using
        budgetLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 5
    · subst b'
      exact (hne rfl).elim

private theorem budgetLocalCandidates_card_le (b : Bond) :
    (budgetLocalCandidates b).card ≤ 18 := by
  classical
  unfold budgetLocalCandidates
  calc
    (Finset.univ.biUnion fun j : Fin 3 =>
        Finset.univ.image (budgetLocalCandidateBond b j)).card ≤
      ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.image (budgetLocalCandidateBond b j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 3)), 6 := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.card_image_le).trans_eq (by simp)
    _ = 18 := by simp

private theorem budgetTranslateBond_injective (δ : Cube) :
    Function.Injective (budgetTranslateBond δ) := by
  intro b b' h
  rcases b with ⟨c, i⟩
  rcases b' with ⟨c', i'⟩
  change (c + δ, i) = (c' + δ, i') at h
  have hc : c + δ = c' + δ := congrArg Prod.fst h
  have hi : i = i' := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel hc) hi

private theorem budgetTranslateBond_square_mem (δ c : Cube) (i j : Fin 3) (b : Bond)
    (h : b = (c, i) ∨ b = (c, j) ∨ b = (c + TiltedIsing.unitVec j, i) ∨
      b = (c + TiltedIsing.unitVec i, j)) :
    budgetTranslateBond δ b = (c + δ, i) ∨ budgetTranslateBond δ b = (c + δ, j) ∨
      budgetTranslateBond δ b = (c + δ + TiltedIsing.unitVec j, i) ∨
        budgetTranslateBond δ b = (c + δ + TiltedIsing.unitVec i, j) := by
  rcases h with h | h | h | h
  · subst b
    exact Or.inl (by simp [budgetTranslateBond])
  · subst b
    exact Or.inr (Or.inl (by simp [budgetTranslateBond]))
  · subst b
    exact Or.inr (Or.inr (Or.inl (by
      apply Prod.ext
      · simp [budgetTranslateBond]
        abel
      · rfl)))
  · subst b
    exact Or.inr (Or.inr (Or.inr (by
      apply Prod.ext
      · simp [budgetTranslateBond]
        abel
      · rfl)))

private theorem plaquetteAdj_budgetTranslate {δ : Cube} {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (budgetTranslateBond δ b) (budgetTranslateBond δ b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + δ, i, j, hij,
    budgetTranslateBond_square_mem δ c i j b hb,
    budgetTranslateBond_square_mem δ c i j b' hb'⟩
  intro heq
  exact hne (budgetTranslateBond_injective δ heq)

private theorem plaquetteAdj_budgetSymm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private noncomputable def budgetPlaquetteLift {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (p : MatchingCylinderPlaquette P) : Bond :=
  (Classical.choose (Quotient.exists_rep p.1), p.2)

private theorem budgetPlaquetteLift_spec {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (p : MatchingCylinderPlaquette P) :
    matchingCylinderPlaquetteMk P (budgetPlaquetteLift p) = p := by
  apply Prod.ext
  · exact Classical.choose_spec (Quotient.exists_rep p.1)
  · rfl

private noncomputable def budgetLocalNeighborSet {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (p : MatchingCylinderPlaquette P) :
    Set (MatchingCylinderPlaquette P) := by
  classical
  exact matchingCylinderPlaquetteMk P ''
    (budgetLocalCandidates (budgetPlaquetteLift p) : Set Bond)

private theorem budgetLocalNeighborSet_finite {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (p : MatchingCylinderPlaquette P) :
    (budgetLocalNeighborSet p).Finite := by
  classical
  exact Set.Finite.image _ (Finset.finite_toSet _)

private theorem budgetLocalNeighborSet_ncard_le {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (p : MatchingCylinderPlaquette P) :
    (budgetLocalNeighborSet p).ncard ≤ 18 := by
  classical
  unfold budgetLocalNeighborSet
  calc
    (matchingCylinderPlaquetteMk P ''
        (budgetLocalCandidates (budgetPlaquetteLift p) : Set Bond)).ncard ≤
      (budgetLocalCandidates (budgetPlaquetteLift p) : Set Bond).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = (budgetLocalCandidates (budgetPlaquetteLift p)).card := by simp
    _ ≤ 18 := budgetLocalCandidates_card_le _

private theorem matchingCylinderPlaquetteAdj_mem_budgetLocalNeighborSet
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) : q ∈ budgetLocalNeighborSet p := by
  classical
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hclass : (QuotientAddGroup.mk b.1 : MatchingCylinderCube P) =
      (QuotientAddGroup.mk (budgetPlaquetteLift p).1 : MatchingCylinderCube P) :=
    (congrArg Prod.fst hb).trans
      (congrArg Prod.fst (budgetPlaquetteLift_spec p)).symm
  have hδ : b.1 - (budgetPlaquetteLift p).1 ∈ matchingPeriodLattice P :=
    QuotientAddGroup.eq_iff_sub_mem.mp hclass
  have hshift : budgetTranslateBond (-(b.1 - (budgetPlaquetteLift p).1)) b =
      budgetPlaquetteLift p := by
    apply Prod.ext
    · change b.1 + -(b.1 - (budgetPlaquetteLift p).1) =
        (budgetPlaquetteLift p).1
      abel
    · change b.2 = p.2
      exact congrArg Prod.snd hb
  have hadj' : TiltedIsing.PlaquetteAdj (budgetPlaquetteLift p)
      (budgetTranslateBond (-(b.1 - (budgetPlaquetteLift p).1)) b') := by
    have h := plaquetteAdj_budgetTranslate (δ := -(b.1 - (budgetPlaquetteLift p).1)) hadj
    rw [hshift] at h
    exact h
  have hmem := plaquetteAdj_mem_budgetLocalCandidates hadj'
  change q ∈ matchingCylinderPlaquetteMk P ''
    (budgetLocalCandidates (budgetPlaquetteLift p) : Set Bond)
  apply (Set.mem_image _ _ _).mpr
  refine ⟨budgetTranslateBond (-(b.1 - (budgetPlaquetteLift p).1)) b', hmem, ?_⟩
  calc
    matchingCylinderPlaquetteMk P
        (budgetTranslateBond (-(b.1 - (budgetPlaquetteLift p).1)) b') =
      matchingCylinderPlaquetteMk P b' := by
        apply Prod.ext
        · change (QuotientAddGroup.mk
              (b'.1 + -(b.1 - (budgetPlaquetteLift p).1)) : MatchingCylinderCube P) =
            (QuotientAddGroup.mk b'.1 : MatchingCylinderCube P)
          apply QuotientAddGroup.eq_iff_sub_mem.mpr
          have hδ' : -(b.1 - (budgetPlaquetteLift p).1) ∈ matchingPeriodLattice P :=
            (matchingPeriodLattice P).neg_mem hδ
          have hcalc :
              (b'.1 + -(b.1 - (budgetPlaquetteLift p).1)) - b'.1 =
                -(b.1 - (budgetPlaquetteLift p).1) := by abel
          rw [hcalc]
          exact hδ'
        · rfl
    _ = q := hb'

private theorem matchingCylinderPlaquetteAdj_budgetSymm
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderPlaquetteAdj P q p := by
  rcases h with ⟨b, b', hp, hq, hadj⟩
  exact ⟨b', b, hq, hp, plaquetteAdj_budgetSymm hadj⟩

private theorem matchingCylinderNeighborSet_finite_card_le
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)
    (p : MatchingCylinderPlaquette P) :
    ((matchingCylinderPlaquetteGraph P).neighborSet p).Finite ∧
      ((matchingCylinderPlaquetteGraph P).neighborSet p).ncard ≤ 18 := by
  have hsub : ((matchingCylinderPlaquetteGraph P).neighborSet p) ⊆
      budgetLocalNeighborSet p := by
    intro q hq
    rw [SimpleGraph.mem_neighborSet] at hq
    change p ≠ q ∧
      (matchingCylinderPlaquetteAdj P p q ∨ matchingCylinderPlaquetteAdj P q p) at hq
    rcases hq.2 with h | h
    · exact matchingCylinderPlaquetteAdj_mem_budgetLocalNeighborSet h
    · exact matchingCylinderPlaquetteAdj_mem_budgetLocalNeighborSet
        (matchingCylinderPlaquetteAdj_budgetSymm h)
  constructor
  · exact (budgetLocalNeighborSet_finite p).subset hsub
  · exact (Set.ncard_le_ncard hsub (budgetLocalNeighborSet_finite p)).trans
      (budgetLocalNeighborSet_ncard_le p)

private theorem matchingCylinderGraph_degree_le
    {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L) :
    ∀ p : MatchingCylinderPlaquette P,
      ((matchingCylinderPlaquetteGraph P).neighborSet p).Finite ∧
        ((matchingCylinderPlaquetteGraph P).neighborSet p).ncard ≤ 18 :=
  matchingCylinderNeighborSet_finite_card_le P

/-- The zero-end filling on a matching cylinder is determined by its plaquette boundary. -/
theorem matchingCylinder_filling_unique
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F G : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) → Bool)
    (hF : {q | F q = true}.Finite) (hG : {q | G q = true}.Finite)
    (hboundary : matchingCylinderBoundary
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) F =
      matchingCylinderBoundary
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) G) :
    F = G := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let H : MatchingCylinderCube P → Bool := fun q =>
    if F q = true ∨ G q = true then true else false
  have hH : {q | H q = true}.Finite := by
    apply Set.Finite.subset (hF.union hG)
    intro q hq
    change H q = true at hq
    simp only [H] at hq
    by_cases hcond : F q = true ∨ G q = true
    · exact hcond
    · simp [hcond] at hq
  obtain ⟨k, hk⟩ := matchingCylinder_finite_support_ray_false
    n Θ₁ Θ₂ M H hH (QuotientAddGroup.mk (0, 0, 0))
  have hfalse : F (matchingCylinderDiagonalRay (QuotientAddGroup.mk (0, 0, 0)) k) = false ∧
      G (matchingCylinderDiagonalRay (QuotientAddGroup.mk (0, 0, 0)) k) = false := by
    simp only [H] at hk
    split at hk <;> simp_all
  obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep
    (matchingCylinderDiagonalRay (QuotientAddGroup.mk (0, 0, 0)) k)
  have hsame : ∀ c i, F (QuotientAddGroup.mk c) ≠
      F (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) ↔
      G (QuotientAddGroup.mk c) ≠
      G (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) := by
    intro c i
    have h := congrArg (fun S : Set (MatchingCylinderPlaquette P) =>
      ((QuotientAddGroup.mk c : MatchingCylinderCube P), i) ∈ S) hboundary
    change (F (QuotientAddGroup.mk c) ≠
      F (QuotientAddGroup.mk c + QuotientAddGroup.mk (TiltedIsing.unitVec i))) =
      (G (QuotientAddGroup.mk c) ≠
      G (QuotientAddGroup.mk c + QuotientAddGroup.mk (TiltedIsing.unitVec i))) at h
    exact Iff.of_eq (by simpa only [QuotientAddGroup.mk_add] using h)
  have hbase : F (QuotientAddGroup.mk x₀) = G (QuotientAddGroup.mk x₀) := by
    calc
      F (QuotientAddGroup.mk x₀) =
          F (matchingCylinderDiagonalRay (QuotientAddGroup.mk (0, 0, 0)) k) :=
        congrArg F hx₀
      _ = G (matchingCylinderDiagonalRay (QuotientAddGroup.mk (0, 0, 0)) k) :=
        hfalse.1.trans hfalse.2.symm
      _ = G (QuotientAddGroup.mk x₀) := congrArg G hx₀.symm
  have hlift : (fun c : Cube => F (QuotientAddGroup.mk c)) =
      fun c => G (QuotientAddGroup.mk c) :=
    TiltedIsing.Impl.binary_eq_of_same_disagreements
      (fun c => F (QuotientAddGroup.mk c))
      (fun c => G (QuotientAddGroup.mk c)) hsame x₀ hbase
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H c => exact congrFun hlift c

/-- A contour support is the finite set of quotient plaquettes in its boundary. -/
noncomputable def matchingCylinderContourSupport {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) :
    Finset (MatchingCylinderPlaquette P) :=
  γ.boundary_finite.toFinset

/-- The contour mass is the cardinality of its quotient plaquette support. -/
theorem matchingCylinderContourSize_eq_support_card {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) :
    matchingCylinderContourSize γ = (matchingCylinderContourSupport γ).card := by
  simp only [matchingCylinderContourSize, matchingCylinderContourSupport]
  exact Set.ncard_eq_toFinset_card _ γ.boundary_finite

/-- Two matching-cylinder contours with the same support have the same filling, and hence are
the same contour. -/
theorem matchingCylinderContour_ext_of_support_eq
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ δ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (h : matchingCylinderContourSupport γ = matchingCylinderContourSupport δ) :
    γ = δ := by
  have hb : matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling =
      matchingCylinderBoundary
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) δ.filling := by
    apply Set.ext
    intro p
    have hp := congrArg (fun S : Finset _ => p ∈ S) h
    simpa [matchingCylinderContourSupport] using hp
  have hf := matchingCylinder_filling_unique n Θ₁ Θ₂ M γ.filling δ.filling
    γ.filling_finite δ.filling_finite hb
  cases γ with
  | mk filling hfinite hne hboundary hconnected =>
    cases δ with
    | mk filling' hfinite' hne' hboundary' hconnected' =>
      simp only at hf
      subst filling'
      rfl

/-- Countability of matching-cylinder contours follows from the finite boundary support and the
zero-end uniqueness of its filling. -/
private theorem matchingCylinderContours_countable
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Countable (MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  letI : Countable Cube := inferInstance
  letI : Countable (MatchingCylinderCube P) := Quotient.mk_surjective.countable
  letI : Countable (MatchingCylinderPlaquette P) := inferInstance
  letI : Countable (Finset (MatchingCylinderPlaquette P)) := Finset.countable
  let f : MatchingCylinderContour P → Finset (MatchingCylinderPlaquette P) :=
    matchingCylinderContourSupport
  have hinj : Function.Injective f := by
    intro γ δ h
    exact matchingCylinderContour_ext_of_support_eq n Θ₁ Θ₂ M γ δ h
  exact hinj.countable

/-- The source incompatibility relation: two contours are incompatible when their plaquette
supports overlap or contain plaquettes sharing a dual edge (§6.6.1 [`sec:ising-bubbles`]). -/
def matchingCylinderContoursIncompatible {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ δ : MatchingCylinderContour P) : Prop :=
  ∃ p ∈ matchingCylinderBoundary P γ.filling,
    ∃ q ∈ matchingCylinderBoundary P δ.filling,
      p = q ∨ (matchingCylinderPlaquetteGraph P).Adj p q

/-- Plaquettes that can witness incompatibility with a fixed contour: each support plaquette and
its at most 18 graph neighbors. -/
private noncomputable def matchingCylinderAncestorRoots
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    (γ : MatchingCylinderContour P) : Finset (MatchingCylinderPlaquette P) := by
  classical
  exact (matchingCylinderContourSupport γ).biUnion fun p =>
    {p} ∪ (matchingCylinderGraph_degree_le P p).1.toFinset

private theorem matchingCylinderAncestorRoot_mem
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ δ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (h : matchingCylinderContoursIncompatible γ δ)
    (q : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (hq : q ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) δ.filling)
    (w : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (hw : w ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling)
    (hrel : w = q ∨ (matchingCylinderPlaquetteGraph
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))).Adj w q) :
    q ∈ matchingCylinderAncestorRoots γ := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let G := matchingCylinderPlaquetteGraph P
  have hw' : w ∈ matchingCylinderContourSupport γ :=
    γ.boundary_finite.mem_toFinset.mpr hw
  apply Finset.mem_biUnion.mpr
  refine ⟨w, hw', ?_⟩
  rcases hrel with heq | hadj
  · subst q
    simp [matchingCylinderAncestorRoots]
  · have hne : w ≠ q := by
      intro heq
      subst q
      exact (G.loopless.irrefl w hadj).elim
    have hadjRel : matchingCylinderPlaquetteAdj P w q ∨
        matchingCylinderPlaquetteAdj P q w := by
      change w ≠ q ∧ (matchingCylinderPlaquetteAdj P w q ∨
        matchingCylinderPlaquetteAdj P q w) at hadj
      exact hadj.2
    have hneighbor : q ∈ (matchingCylinderPlaquetteGraph P).neighborSet w := by
      rw [SimpleGraph.mem_neighborSet]
      exact ⟨hne, hadjRel⟩
    have hneighbor' : q ∈ (matchingCylinderGraph_degree_le P w).1.toFinset :=
      (matchingCylinderGraph_degree_le P w).1.mem_toFinset.mpr hneighbor
    exact Finset.mem_union.mpr (Or.inr hneighbor')

private theorem matchingCylinderAncestorRoots_card_le
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    (matchingCylinderAncestorRoots γ).card ≤ 19 * matchingCylinderContourSize γ := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let S := matchingCylinderContourSupport γ
  calc
    (matchingCylinderAncestorRoots γ).card ≤
        ∑ p ∈ S, ({p} ∪ (matchingCylinderGraph_degree_le P p).1.toFinset).card := by
      simp only [matchingCylinderAncestorRoots]
      exact Finset.card_biUnion_le
    _ ≤ ∑ p ∈ S, 19 := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        (({p} : Finset (MatchingCylinderPlaquette P)) ∪
            (matchingCylinderGraph_degree_le P p).1.toFinset).card ≤
            ({p} : Finset (MatchingCylinderPlaquette P)).card +
              (matchingCylinderGraph_degree_le P p).1.toFinset.card :=
          Finset.card_union_le _ _
        _ = 1 + ((matchingCylinderPlaquetteGraph P).neighborSet p).ncard := by
          rw [Finset.card_singleton]
          rw [← Set.ncard_eq_toFinset_card _ (matchingCylinderGraph_degree_le P p).1]
        _ ≤ 1 + 18 := Nat.add_le_add_left (matchingCylinderGraph_degree_le P p).2 _
        _ = 19 := by norm_num
    _ = 19 * matchingCylinderContourSize γ := by
      calc
        _ = S.card * 19 := by simp
        _ = 19 * S.card := Nat.mul_comm _ _
        _ = 19 * (matchingCylinderBoundary P γ.filling).ncard := by
          rw [Set.ncard_eq_toFinset_card _ γ.boundary_finite]
          simp [S, matchingCylinderContourSupport]
        _ = 19 * matchingCylinderContourSize γ := rfl

/-- The source contour activity `z_β(γ)=exp(-β m(γ))` on the matching cylinder. -/
noncomputable def matchingCylinderContourActivity {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (β : ℝ) (γ : MatchingCylinderContour P) : ℝ :=
  Real.exp (-β * (matchingCylinderContourSize γ : ℝ))

/-- The activity multiplied by the source factor `exp((β/8)m)m`, encoded as a nonnegative
extended real so its possibly infinite contour sum has its standard monotone meaning. -/
noncomputable def matchingCylinderWeightedActivity (β : ℝ) (m : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-β * (m : ℝ)) *
    Real.exp (β / 8 * (m : ℝ)) * (m : ℝ))

private theorem matchingCylinderWeightedActivity_eq_pow (β : ℝ) (m : ℕ) :
    matchingCylinderWeightedActivity β m =
      ENNReal.ofReal ((Real.exp (-7 * β / 8)) ^ m * (m : ℝ)) := by
  unfold matchingCylinderWeightedActivity
  congr 1
  calc
    Real.exp (-β * (m : ℝ)) * Real.exp (β / 8 * (m : ℝ)) * (m : ℝ) =
        Real.exp (-β * (m : ℝ) + β / 8 * (m : ℝ)) * (m : ℝ) := by rw [← Real.exp_add]
    _ = Real.exp ((m : ℝ) * (-7 * β / 8)) * (m : ℝ) := by congr 2 <;> ring
    _ = (Real.exp (-7 * β / 8)) ^ m * (m : ℝ) := by rw [Real.exp_nat_mul]

/-- The weighted incompatible-contour sum from §6.6.1 [`sec:ising-bubbles`], with `a=β/8`. -/
noncomputable def matchingCylinderAncestorSum
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (γ : MatchingCylinderContour
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) : ENNReal := by
  classical
  exact ∑' δ : {δ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) //
        matchingCylinderContoursIncompatible γ δ},
    matchingCylinderWeightedActivity β (matchingCylinderContourSize δ.1)

/-- The fixed-cube filling sum from §6.6.1 [`sec:ising-bubbles`], with `a=β/8`. -/
noncomputable def matchingCylinderFillingSum
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) : ENNReal := by
  classical
  exact ∑' γ : {γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) //
        γ.filling v = true},
    matchingCylinderWeightedActivity β (matchingCylinderContourSize γ.1)

private theorem tsum_shells {α : Type*} [Countable α] (p : α → Prop) (s : α → ℕ)
    (w : ℕ → ENNReal)
    (hf : ∀ m, {x : α | p x ∧ s x = m}.Finite) :
    (∑' x : {x : α // p x}, w (s x.1)) =
      ∑' m, (hf m).toFinset.card * w m := by
  classical
  calc
    (∑' x : {x : α // p x}, w (s x.1)) =
        ∑' m, ∑' x : {x : {x : α // p x} // s x.1 = m}, w (s x.1.1) := by
      symm
      exact ENNReal.tsum_fiberwise (fun x : {x : α // p x} => w (s x.1))
        (fun x => s x.1)
    _ = ∑' m, (hf m).toFinset.card * w m := by
      apply tsum_congr
      intro m
      let e : {x : {x : α // p x} // s x.1 = m} ≃ {x : α // p x ∧ s x = m} := {
        toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv x := rfl
        right_inv x := rfl
      }
      have hpre : {x : {x : α // p x} | s x.1 = m}.Finite := by
        have hpre' : ((fun x : {x : α // p x} => x.1) ⁻¹'
            {x : α | p x ∧ s x = m}).Finite :=
          Set.Finite.preimage (f := fun x : {x : α // p x} => x.1)
            (by intro a ha b hb heq; exact Subtype.ext heq) (hf m)
        have heq : {x : {x : α // p x} | s x.1 = m} =
            (fun x : {x : α // p x} => x.1) ⁻¹' {x : α | p x ∧ s x = m} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          constructor
          · intro hx
            exact ⟨x.2, hx⟩
          · rintro ⟨_, hx⟩
            exact hx
        rw [heq]
        exact hpre'
      letI : Fintype {x : {x : α // p x} // s x.1 = m} := hpre.fintype
      letI : Fintype {x : α // p x ∧ s x = m} := (hf m).fintype
      have hcard : Fintype.card {x : {x : α // p x} // s x.1 = m} =
          (hf m).toFinset.card := by
        calc
          Fintype.card {x : {x : α // p x} // s x.1 = m} =
              Fintype.card {x : α // p x ∧ s x = m} := Fintype.card_congr e
          _ = (hf m).toFinset.card := by
            rw [← Nat.card_eq_fintype_card]
            change Nat.card ↑({x : α | p x ∧ s x = m}) = _
            rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (hf m)]
      rw [tsum_fintype]
      simp only [show ∀ x : {x : {x : α // p x} // s x.1 = m}, s x.1 = m from fun x => x.2]
      calc
        ∑ x, w m = (Fintype.card {x : {x : α // p x} // s x.1 = m} : ENNReal) * w m := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (hf m).toFinset.card * w m := by rw [hcard]

/-- The rooted connected-set estimate on the infinite matching-cylinder plaquette graph.
This is the lattice-animal count used in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem matchingCylinderRootedAnimalBound
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (root : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    (rootedConnectedVertexSets
      (matchingCylinderPlaquetteGraph
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) root m).ncard ≤
      18 ^ (2 * (m - 1)) := by
  classical
  exact rootedConnectedSetCount _ 18
    (matchingCylinderGraph_degree_le
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) root m

private theorem matchingCylinderContourSupport_rooted
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (root : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (hroot : root ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling)
    (m : ℕ) (hm : matchingCylinderContourSize γ = m) :
    matchingCylinderContourSupport γ ∈ rootedConnectedVertexSets
      (matchingCylinderPlaquetteGraph
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) root m := by
  classical
  change (matchingCylinderContourSupport γ).card = m ∧
    root ∈ matchingCylinderContourSupport γ ∧
      ((matchingCylinderPlaquetteGraph
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))).induce
        (matchingCylinderContourSupport γ : Set _) ).Connected
  refine ⟨?_, ?_, ?_⟩
  · rw [← matchingCylinderContourSize_eq_support_card, hm]
  · exact γ.boundary_finite.mem_toFinset.mpr hroot
  · rw [matchingCylinderContourSupport, γ.boundary_finite.coe_toFinset]
    exact γ.boundary_connected

/-- With a prescribed root plaquette, the number of size-`m` matching-cylinder contours is at
most the rooted connected-set count on the quotient plaquette graph. -/
theorem matchingCylinderContourCount_rootedBound
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (root : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    ({γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        matchingCylinderContourSize γ = m ∧ root ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling}).ncard ≤
      18 ^ (2 * (m - 1)) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let G := matchingCylinderPlaquetteGraph P
  letI : LocallyFinite G := fun p => (matchingCylinderGraph_degree_le P p).1.fintype
  have htarget : (rootedConnectedVertexSets G root m).Finite :=
    rootedConnectedVertexSets_finite G root m
  calc
    ({γ : MatchingCylinderContour P |
      matchingCylinderContourSize γ = m ∧ root ∈ matchingCylinderBoundary P γ.filling}).ncard ≤
        (rootedConnectedVertexSets G root m).ncard := by
      refine Set.ncard_le_ncard_of_injOn (t := rootedConnectedVertexSets G root m)
        (ht := htarget) matchingCylinderContourSupport ?_ ?_
      · intro γ hγ
        exact matchingCylinderContourSupport_rooted n Θ₁ Θ₂ M γ root hγ.2 m hγ.1
      · intro γ hγ δ hδ hs
        exact matchingCylinderContour_ext_of_support_eq n Θ₁ Θ₂ M γ δ hs
    _ ≤ 18 ^ (2 * (m - 1)) := matchingCylinderRootedAnimalBound n Θ₁ Θ₂ M root m

private theorem matchingCylinderContourSet_rooted_finite
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (root : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    {γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        matchingCylinderContourSize γ = m ∧ root ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling}.Finite := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let G := matchingCylinderPlaquetteGraph P
  letI : LocallyFinite G := fun p => (matchingCylinderGraph_degree_le P p).1.fintype
  have htarget : (rootedConnectedVertexSets G root m).Finite :=
    rootedConnectedVertexSets_finite G root m
  have hinj : Set.InjOn matchingCylinderContourSupport
      (matchingCylinderContourSupport ⁻¹' rootedConnectedVertexSets G root m) := by
    intro γ hγ δ hδ hsupport
    exact matchingCylinderContour_ext_of_support_eq n Θ₁ Θ₂ M γ δ hsupport
  have hpre : (matchingCylinderContourSupport ⁻¹'
      rootedConnectedVertexSets G root m).Finite := htarget.preimage hinj
  apply hpre.subset
  intro γ hγ
  exact matchingCylinderContourSupport_rooted n Θ₁ Θ₂ M γ root hγ.2 m hγ.1

/-- The set of size-`m` contours incompatible with a fixed contour is finite, since its support
must meet a finite neighborhood of the fixed contour and the rooted animal count is finite. -/
private theorem matchingCylinderIncompatibleContourSet_finite
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    {δ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        matchingCylinderContoursIncompatible γ δ ∧
          matchingCylinderContourSize δ = m}.Finite := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let R := matchingCylinderAncestorRoots γ
  have hrootFinite (q : MatchingCylinderPlaquette P) :
      {δ : MatchingCylinderContour P | matchingCylinderContourSize δ = m ∧
        q ∈ matchingCylinderBoundary P δ.filling}.Finite :=
    matchingCylinderContourSet_rooted_finite n Θ₁ Θ₂ M q m
  have hunion : (⋃ q ∈ R, {δ : MatchingCylinderContour P |
      matchingCylinderContourSize δ = m ∧ q ∈ matchingCylinderBoundary P δ.filling}).Finite := by
    apply R.finite_toSet.biUnion
    intro q hq
    exact hrootFinite q
  have hsub : {δ : MatchingCylinderContour P |
      matchingCylinderContoursIncompatible γ δ ∧ matchingCylinderContourSize δ = m} ⊆
      ⋃ q ∈ R, {δ : MatchingCylinderContour P |
        matchingCylinderContourSize δ = m ∧ q ∈ matchingCylinderBoundary P δ.filling} := by
    intro δ hδ
    obtain ⟨w, hw, q, hq, hrel⟩ := hδ.1
    have hqR := matchingCylinderAncestorRoot_mem n Θ₁ Θ₂ M γ δ hδ.1 q hq w hw hrel
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqR, hδ.2, hq⟩⟩
  exact hunion.subset hsub

/-- Number of size-`m` contours incompatible with a fixed contour. The root is restricted to its
support and the 18 neighboring plaquettes at each support face, then the rooted animal bound is
applied on the infinite matching-cylinder graph. -/
theorem matchingCylinderAncestorCountBound
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    ({δ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        matchingCylinderContoursIncompatible γ δ ∧
          matchingCylinderContourSize δ = m}).ncard ≤
      19 * matchingCylinderContourSize γ * 18 ^ (2 * (m - 1)) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let R := matchingCylinderAncestorRoots γ
  have hrootFinite (q : MatchingCylinderPlaquette P) :
      {δ : MatchingCylinderContour P | matchingCylinderContourSize δ = m ∧
        q ∈ matchingCylinderBoundary P δ.filling}.Finite :=
    matchingCylinderContourSet_rooted_finite n Θ₁ Θ₂ M q m
  have htarget : (⋃ q ∈ R, {δ : MatchingCylinderContour P |
      matchingCylinderContourSize δ = m ∧ q ∈ matchingCylinderBoundary P δ.filling}).Finite := by
    apply R.finite_toSet.biUnion
    intro q hq
    exact hrootFinite q
  have hsub : {δ : MatchingCylinderContour P |
      matchingCylinderContoursIncompatible γ δ ∧ matchingCylinderContourSize δ = m} ⊆
      ⋃ q ∈ R, {δ : MatchingCylinderContour P |
        matchingCylinderContourSize δ = m ∧
          q ∈ matchingCylinderBoundary P δ.filling} := by
    intro δ hδ
    obtain ⟨w, hw, q, hq, hrel⟩ := hδ.1
    have hqR := matchingCylinderAncestorRoot_mem n Θ₁ Θ₂ M γ δ hδ.1 q hq w hw hrel
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqR, hδ.2, hq⟩⟩
  calc
    ({δ : MatchingCylinderContour P |
      matchingCylinderContoursIncompatible γ δ ∧ matchingCylinderContourSize δ = m}).ncard ≤
        (⋃ q ∈ R, {δ : MatchingCylinderContour P |
          matchingCylinderContourSize δ = m ∧
            q ∈ matchingCylinderBoundary P δ.filling}).ncard := by
      refine Set.ncard_le_ncard_of_injOn (t := ⋃ q ∈ R, {δ : MatchingCylinderContour P |
        matchingCylinderContourSize δ = m ∧
          q ∈ matchingCylinderBoundary P δ.filling}) (ht := htarget) id ?_ ?_
      · intro δ hδ
        exact hsub hδ
      · intro δ hδ δ' hδ' heq
        exact heq
    _ ≤ ∑ q ∈ R, ({δ : MatchingCylinderContour P |
        matchingCylinderContourSize δ = m ∧
          q ∈ matchingCylinderBoundary P δ.filling}).ncard :=
      Finset.set_ncard_biUnion_le R _
    _ ≤ ∑ _q ∈ R, 18 ^ (2 * (m - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact matchingCylinderContourCount_rootedBound n Θ₁ Θ₂ M q m
    _ = R.card * 18 ^ (2 * (m - 1)) := by simp [R]
    _ ≤ 19 * matchingCylinderContourSize γ * 18 ^ (2 * (m - 1)) := by
      exact Nat.mul_le_mul_right _ (matchingCylinderAncestorRoots_card_le n Θ₁ Θ₂ M γ)

private def budgetIntOffsets (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)

private def budgetCubeOffsets (r : ℕ) : Finset Cube :=
  budgetIntOffsets r ×ˢ (budgetIntOffsets r ×ˢ budgetIntOffsets r)

private theorem budgetIntOffsets_card (r : ℕ) : (budgetIntOffsets r).card = 2 * r + 1 := by
  simp only [budgetIntOffsets, Int.card_Icc]
  rw [show (r : ℤ) + 1 - (-(r : ℤ)) = (2 : ℤ) * r + 1 by ring]
  rw [show (2 : ℤ) * r + 1 = ((2 * r + 1 : ℕ) : ℤ) by push_cast; omega]
  rw [Int.toNat_natCast]

private theorem budgetCubeOffsets_card (r : ℕ) :
    (budgetCubeOffsets r).card = (2 * r + 1) ^ 3 := by
  simp [budgetCubeOffsets, budgetIntOffsets_card, Finset.card_product,
    pow_succ, Nat.mul_assoc]

/-- Plaquette roots within quotient ℓ∞ distance `5m` of a fixed cube. The quotient image can
only reduce the count, so the cover contributes at most the `3(10m+1)^3` possible roots. -/
private noncomputable def matchingCylinderFillingRoots
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    Finset (MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  exact (budgetCubeOffsets (5 * m) ×ˢ (Finset.univ : Finset (Fin 3))).image
    (fun x : Cube × Fin 3 => (v + QuotientAddGroup.mk x.1, x.2))

private theorem matchingCylinderFillingRoots_card_le
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    (matchingCylinderFillingRoots n Θ₁ Θ₂ M v m).card ≤ 3 * (10 * m + 1) ^ 3 := by
  classical
  calc
    (matchingCylinderFillingRoots n Θ₁ Θ₂ M v m).card ≤
        (budgetCubeOffsets (5 * m) ×ˢ (Finset.univ : Finset (Fin 3))).card :=
      Finset.card_image_le
    _ = (budgetCubeOffsets (5 * m)).card * 3 := by simp [Finset.card_product]
    _ = 3 * (10 * m + 1) ^ 3 := by
      rw [budgetCubeOffsets_card]
      rw [show 2 * (5 * m) + 1 = 10 * m + 1 by omega]
      exact Nat.mul_comm _ _

private theorem matchingCylinderFillingRoots_contains
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (m : ℕ) (hm : matchingCylinderContourSize γ = m) (hfill : γ.filling v = true) :
    ∃ p ∈ matchingCylinderFillingRoots n Θ₁ Θ₂ M v m,
      p ∈ matchingCylinderBoundary
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  obtain ⟨p, hp, hd⟩ := matchingCylinderContour_filledCube_near n Θ₁ Θ₂ M γ v hfill
  rcases hd with ⟨d, hclass, hd₁, hd₂, hd₃⟩
  let r : ℕ := 5 * m
  have hcoord₁ : |d.1| ≤ (5 * m : ℤ) := by
    rw [hm] at hd₁
    simpa [Nat.cast_mul] using hd₁
  have hcoord₂ : |d.2.1| ≤ (5 * m : ℤ) := by
    rw [hm] at hd₂
    simpa [Nat.cast_mul] using hd₂
  have hcoord₃ : |d.2.2| ≤ (5 * m : ℤ) := by
    rw [hm] at hd₃
    simpa [Nat.cast_mul] using hd₃
  have hdm : |(-d.1)| ≤ (r : ℤ) ∧ |(-d.2.1)| ≤ (r : ℤ) ∧
      |(-d.2.2)| ≤ (r : ℤ) := by
    simpa [r, abs_neg] using ⟨hcoord₁, hcoord₂, hcoord₃⟩
  have hmem : -d ∈ budgetCubeOffsets r := by
    simp only [budgetCubeOffsets, Finset.mem_product, budgetIntOffsets, Finset.mem_Icc]
    rcases hdm with ⟨h₁, h₂, h₃⟩
    rcases abs_le.mp h₁ with ⟨h₁l, h₁u⟩
    rcases abs_le.mp h₂ with ⟨h₂l, h₂u⟩
    rcases abs_le.mp h₃ with ⟨h₃l, h₃u⟩
    exact ⟨⟨h₁l, h₁u⟩, ⟨⟨h₂l, h₂u⟩, ⟨h₃l, h₃u⟩⟩⟩
  have hbase : v + QuotientAddGroup.mk (-d) = p.1 := by
    calc
      v + QuotientAddGroup.mk (-d) = v - QuotientAddGroup.mk d := by
        rw [QuotientAddGroup.mk_neg]
        abel
      _ = p.1 := by rw [hclass]; abel
  refine ⟨p, ?_, hp⟩
  unfold matchingCylinderFillingRoots
  apply Finset.mem_image.mpr
  refine ⟨(-d, p.2), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
  exact Prod.ext hbase rfl

private theorem matchingCylinder_exp_decay_bound (β : ℝ) (hβ : 1000000 ≤ β) :
    Real.exp (-7 * β / 8) ≤ 1 / 875001 := by
  have hx : (875000 : ℝ) ≤ 7 * β / 8 := by norm_num at hβ ⊢; nlinarith
  have hexp : (875001 : ℝ) ≤ Real.exp (7 * β / 8) := by
    have h := Real.add_one_le_exp (7 * β / 8)
    linarith
  calc
    Real.exp (-7 * β / 8) = (Real.exp (7 * β / 8))⁻¹ := by
      rw [show -7 * β / 8 = -(7 * β / 8) by ring, Real.exp_neg]
    _ ≤ (875001 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 hexp
    _ = 1 / 875001 := by norm_num

private theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hone : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      calc
        m + 1 ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih hone
        _ = 2 ^ (m + 1) := by rw [pow_succ]; omega

private theorem nat_fourth_le_sixteen_pow (m : ℕ) : m ^ 4 ≤ 16 ^ m := by
  have h := Nat.pow_le_pow_left (nat_le_two_pow m) 4
  calc
    m ^ 4 ≤ (2 ^ m) ^ 4 := h
    _ = 16 ^ m := by
      calc
        (2 ^ m) ^ 4 = 2 ^ (m * 4) := by rw [pow_mul]
        _ = 2 ^ (4 * m) := by congr 1; omega
        _ = (2 ^ 4) ^ m := by rw [← pow_mul]
        _ = 16 ^ m := by norm_num

private theorem ancestor_nat_shell_factor (m : ℕ) (hm : 0 < m) :
    18 ^ (2 * (m - 1)) * m ≤ 648 ^ m := by
  have hpow : 18 ^ (2 * (m - 1)) ≤ 324 ^ m := by
    have hexp : 2 * (m - 1) ≤ 2 * m := by omega
    calc
      18 ^ (2 * (m - 1)) ≤ 18 ^ (2 * m) := Nat.pow_le_pow_right (by omega) hexp
      _ = 324 ^ m := by rw [pow_mul]; norm_num
  calc
    18 ^ (2 * (m - 1)) * m ≤ 324 ^ m * 2 ^ m :=
      Nat.mul_le_mul hpow (nat_le_two_pow m)
    _ = 648 ^ m := by rw [← Nat.mul_pow, show 324 * 2 = 648 by norm_num]

private theorem filling_nat_shell_factor (m : ℕ) (hm : 0 < m) :
    3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) * m ≤ 3993 * 5184 ^ m := by
  have hlin : 10 * m + 1 ≤ 11 * m := by omega
  have hpoly : (10 * m + 1) ^ 3 * m ≤ 1331 * 16 ^ m := by
    calc
      (10 * m + 1) ^ 3 * m ≤ (11 * m) ^ 3 * m := by gcongr
      _ = 1331 * m ^ 4 := by ring
      _ ≤ 1331 * 16 ^ m := Nat.mul_le_mul_left _ (nat_fourth_le_sixteen_pow m)
  have hroot : 18 ^ (2 * (m - 1)) ≤ 324 ^ m := by
    have hexp : 2 * (m - 1) ≤ 2 * m := by omega
    calc
      18 ^ (2 * (m - 1)) ≤ 18 ^ (2 * m) := Nat.pow_le_pow_right (by omega) hexp
      _ = 324 ^ m := by rw [pow_mul]; norm_num
  calc
    3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) * m =
        3 * ((10 * m + 1) ^ 3 * m) * 18 ^ (2 * (m - 1)) := by ring
    _ ≤ 3 * (1331 * 16 ^ m) * 324 ^ m := by gcongr
    _ = (3 * 1331) * (16 ^ m * 324 ^ m) := by ring
    _ = 3993 * (16 * 324) ^ m := by rw [← Nat.mul_pow]
    _ = 3993 * 5184 ^ m := by norm_num

private theorem tsum_ofReal_geometric_succ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1))) = ENNReal.ofReal (q / (1 - q)) := by
  have hs : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hs' : Summable (fun k : ℕ => q ^ (k + 1)) := by
    simpa [pow_succ'] using hs.mul_left q
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hq0 _) hs']
  apply congrArg ENNReal.ofReal
  calc
    ∑' k : ℕ, q ^ (k + 1) = q * ∑' k : ℕ, q ^ k := by
      simpa [pow_succ'] using (Summable.tsum_mul_left q hs)
    _ = q * ((1 - q)⁻¹) := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = q / (1 - q) := by rw [div_eq_mul_inv]

private theorem tsum_cond_geometric_succ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, if 0 < m then ENNReal.ofReal (q ^ m) else 0) =
      ENNReal.ofReal (q / (1 - q)) := by
  let e : ℕ ≃ {m : ℕ // 0 < m} := {
    toFun := fun k => ⟨k + 1, by omega⟩
    invFun := fun m => Nat.pred m.1
    left_inv := by intro k; simp
    right_inv := by intro m; apply Subtype.ext; exact Nat.succ_pred_eq_of_pos m.2
  }
  calc
    (∑' m : ℕ, if 0 < m then ENNReal.ofReal (q ^ m) else 0) =
        ∑' m : {m : ℕ // 0 < m}, ENNReal.ofReal (q ^ m.1) := by
      symm
      change (∑' m : ↑({m : ℕ | 0 < m}), ENNReal.ofReal (q ^ m.1)) = _
      have h := tsum_subtype ({m : ℕ | 0 < m}) (fun m => ENNReal.ofReal (q ^ m))
      simpa [Set.indicator_apply] using h
    _ = ∑' k : ℕ, ENNReal.ofReal (q ^ (k + 1)) := by
      symm
      exact Equiv.tsum_eq e (fun m : {m : ℕ // 0 < m} => ENNReal.ofReal (q ^ m.1))
    _ = ENNReal.ofReal (q / (1 - q)) := tsum_ofReal_geometric_succ q hq0 hq1

private theorem matchingCylinderContourSize_pos {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) :
    0 < matchingCylinderContourSize γ := by
  unfold matchingCylinderContourSize
  exact (Set.ncard_pos γ.boundary_finite).2 γ.boundary_nonempty

private theorem ancestor_real_shell_factor (N mass m : ℕ) (r : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r)
    (hN : N ≤ 19 * mass * 18 ^ (2 * (m - 1))) :
    (N : ℝ) * r ^ m * (m : ℝ) ≤
      19 * (mass : ℝ) * (648 * r) ^ m := by
  have hN' : (N : ℝ) ≤ 19 * (mass : ℝ) * (18 ^ (2 * (m - 1)) : ℝ) := by
    exact_mod_cast hN
  have hfactor :
      (18 ^ (2 * (m - 1)) : ℝ) * (m : ℝ) ≤ (648 : ℝ) ^ m := by
    exact_mod_cast ancestor_nat_shell_factor m hm
  calc
    (N : ℝ) * r ^ m * (m : ℝ) ≤
        (19 * (mass : ℝ) * (18 ^ (2 * (m - 1)) : ℝ)) * r ^ m * (m : ℝ) := by
      gcongr
    _ ≤ 19 * (mass : ℝ) * (648 : ℝ) ^ m * r ^ m := by
      have hnonneg : 0 ≤ 19 * (mass : ℝ) * r ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hfactor hnonneg
      nlinarith [hmul]
    _ = 19 * (mass : ℝ) * ((648 : ℝ) ^ m * r ^ m) := by ring
    _ = 19 * (mass : ℝ) * (648 * r) ^ m := by rw [← mul_pow]

private theorem filling_real_shell_factor (N m : ℕ) (r : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r)
    (hN : N ≤ 3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1))) :
    (N : ℝ) * r ^ m * (m : ℝ) ≤ 3993 * (5184 * r) ^ m := by
  have hN' : (N : ℝ) ≤
      3 * (10 * (m : ℝ) + 1) ^ 3 * (18 ^ (2 * (m - 1)) : ℝ) := by
    exact_mod_cast hN
  have hfactor :
      (3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) * m : ℕ) ≤
        3993 * 5184 ^ m := filling_nat_shell_factor m hm
  have hfactor' :
      3 * (10 * (m : ℝ) + 1) ^ 3 * (18 ^ (2 * (m - 1)) : ℝ) * (m : ℝ) ≤
        3993 * (5184 : ℝ) ^ m := by
    exact_mod_cast hfactor
  calc
    (N : ℝ) * r ^ m * (m : ℝ) ≤
        (3 * (10 * (m : ℝ) + 1) ^ 3 * (18 ^ (2 * (m - 1)) : ℝ)) * r ^ m *
          (m : ℝ) := by gcongr
    _ ≤ 3993 * (5184 : ℝ) ^ m * r ^ m := by
      have hnonneg : 0 ≤ r ^ m := pow_nonneg hr _
      have hmul := mul_le_mul_of_nonneg_right hN' hnonneg
      nlinarith [hmul, hfactor']
    _ = 3993 * ((5184 : ℝ) ^ m * r ^ m) := by ring
    _ = 3993 * (5184 * r) ^ m := by rw [← mul_pow]

private theorem ennreal_nat_mul_ofReal (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (N : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal ((N : ℝ) * x) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]

private theorem ancestor_ennreal_shell_bound (N mass m : ℕ) (β r : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r) (hrexp : r = Real.exp (-7 * β / 8))
    (hN : N ≤ 19 * mass * 18 ^ (2 * (m - 1))) :
    (N : ENNReal) * matchingCylinderWeightedActivity β m ≤
      ENNReal.ofReal (19 * (mass : ℝ) * (648 * r) ^ m) := by
  rw [matchingCylinderWeightedActivity_eq_pow]
  rw [ennreal_nat_mul_ofReal N _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [mul_assoc, hrexp] using ancestor_real_shell_factor N mass m r hm hr hN

private theorem filling_ennreal_shell_bound (N m : ℕ) (β r : ℝ)
    (hm : 0 < m) (hr : 0 ≤ r) (hrexp : r = Real.exp (-7 * β / 8))
    (hN : N ≤ 3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1))) :
    (N : ENNReal) * matchingCylinderWeightedActivity β m ≤
      ENNReal.ofReal (3993 * (5184 * r) ^ m) := by
  rw [matchingCylinderWeightedActivity_eq_pow]
  rw [ennreal_nat_mul_ofReal N _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [mul_assoc, hrexp] using filling_real_shell_factor N m r hm hr hN

private theorem matchingCylinderFillingContourSet_finite
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    {γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        γ.filling v = true ∧ matchingCylinderContourSize γ = m}.Finite := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let R := matchingCylinderFillingRoots n Θ₁ Θ₂ M v m
  have hrootFinite (q : MatchingCylinderPlaquette P) :
      {γ : MatchingCylinderContour P | matchingCylinderContourSize γ = m ∧
        q ∈ matchingCylinderBoundary P γ.filling}.Finite :=
    matchingCylinderContourSet_rooted_finite n Θ₁ Θ₂ M q m
  have hunion : (⋃ q ∈ R, {γ : MatchingCylinderContour P |
      matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling}).Finite := by
    apply R.finite_toSet.biUnion
    intro q hq
    exact hrootFinite q
  have hsub : {γ : MatchingCylinderContour P |
      γ.filling v = true ∧ matchingCylinderContourSize γ = m} ⊆
      ⋃ q ∈ R, {γ : MatchingCylinderContour P |
        matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling} := by
    intro γ hγ
    obtain ⟨q, hqR, hq⟩ := matchingCylinderFillingRoots_contains n Θ₁ Θ₂ M γ v m hγ.2 hγ.1
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqR, hγ.2, hq⟩⟩
  exact hunion.subset hsub

/-- The fixed-cube contour count from the filling geometry and rooted animal estimate. The
`3(10m+1)^3` roots are the quotient plaquettes within distance `5m`; each root contributes at
most `18^(2(m-1))` connected supports. -/
theorem matchingCylinderFillingCountBound
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (m : ℕ) :
    ({γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) |
        γ.filling v = true ∧ matchingCylinderContourSize γ = m}).ncard ≤
      3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let R := matchingCylinderFillingRoots n Θ₁ Θ₂ M v m
  have hrootFinite (q : MatchingCylinderPlaquette P) :
      {γ : MatchingCylinderContour P | matchingCylinderContourSize γ = m ∧
        q ∈ matchingCylinderBoundary P γ.filling}.Finite :=
    matchingCylinderContourSet_rooted_finite n Θ₁ Θ₂ M q m
  have htarget : (⋃ q ∈ R, {γ : MatchingCylinderContour P |
      matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling}).Finite := by
    apply R.finite_toSet.biUnion
    intro q hq
    exact hrootFinite q
  have hsub : {γ : MatchingCylinderContour P |
      γ.filling v = true ∧ matchingCylinderContourSize γ = m} ⊆
      ⋃ q ∈ R, {γ : MatchingCylinderContour P |
        matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling} := by
    intro γ hγ
    obtain ⟨q, hqR, hq⟩ := matchingCylinderFillingRoots_contains n Θ₁ Θ₂ M γ v m hγ.2 hγ.1
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqR, hγ.2, hq⟩⟩
  calc
    ({γ : MatchingCylinderContour P |
      γ.filling v = true ∧ matchingCylinderContourSize γ = m}).ncard ≤
        (⋃ q ∈ R, {γ : MatchingCylinderContour P |
          matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling}).ncard := by
      refine Set.ncard_le_ncard_of_injOn (t := ⋃ q ∈ R, {γ : MatchingCylinderContour P |
        matchingCylinderContourSize γ = m ∧
          q ∈ matchingCylinderBoundary P γ.filling}) (ht := htarget) id ?_ ?_
      · intro γ hγ
        exact hsub hγ
      · intro γ hγ δ hδ heq
        exact heq
    _ ≤ ∑ q ∈ R, ({γ : MatchingCylinderContour P |
        matchingCylinderContourSize γ = m ∧ q ∈ matchingCylinderBoundary P γ.filling}).ncard :=
      Finset.set_ncard_biUnion_le R _
    _ ≤ ∑ _q ∈ R, 18 ^ (2 * (m - 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      exact matchingCylinderContourCount_rootedBound n Θ₁ Θ₂ M q m
    _ = R.card * 18 ^ (2 * (m - 1)) := by simp [R]
    _ ≤ 3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) :=
      Nat.mul_le_mul_right _ (matchingCylinderFillingRoots_card_le n Θ₁ Θ₂ M v m)

/-- A uniform subcritical constant for the ancestor budget at §6.6.1 [`sec:ising-bubbles`]. -/
@[expose] noncomputable def matchingCylinderAncestorKappa (_β : ℝ) : ℝ := 1 / 4

/-- **Statement (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).**

Verbatim Lean statement:
`(n Θ₁ Θ₂ : ℕ+) → (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) →
 (β : ℝ) → 1000000 ≤ β → (γ : MatchingCylinderContour
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) →
 matchingCylinderAncestorSum n Θ₁ Θ₂ M β γ ≤
 ENNReal.ofReal (matchingCylinderAncestorKappa β *
 (matchingCylinderContourSize γ : ℝ)) ∧ matchingCylinderAncestorKappa β < 1 / 2`.

Source correspondence, one clause per source item:
- Cylinder dimensions and auxiliary matching sector: `(n Θ₁ Θ₂)` and `M` are the first binders;
 the carrier is the infinite matching cylinder.
- `a=β/8`: this is the parameter of `matchingCylinderWeightedActivity` used in the sum.
- “β sufficiently large”: the explicit premise is `1000000 ≤ β`.
- “For every contour γ”: the final contour binder ranges over the matching-cylinder contours.
- The weighted incompatible-contour sum with mass factor is at most `κβ m(γ)`: this is the
 first conjunct, with its nonnegative sum represented in `ENNReal`.
- `κβ<1/2`: this is the second conjunct.
- Uniformity over auxiliary zero-density sectors: the theorem quantifies over `M`; the chosen
 `matchingCylinderAncestorKappa` is independent of `M`. -/
theorem isingAncestorBudget
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (hβ : 1000000 ≤ β)
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    matchingCylinderAncestorSum n Θ₁ Θ₂ M β γ ≤
      ENNReal.ofReal (matchingCylinderAncestorKappa β *
        (matchingCylinderContourSize γ : ℝ)) ∧
      matchingCylinderAncestorKappa β < 1 / 2 := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  letI : Countable (MatchingCylinderContour P) := matchingCylinderContours_countable n Θ₁ Θ₂ M
  let r : ℝ := Real.exp (-7 * β / 8)
  let q : ℝ := 648 * r
  have hr : 0 ≤ r := by positivity
  have hrsmall : r ≤ 1 / 875001 := by
    exact matchingCylinder_exp_decay_bound β hβ
  have hqsmall : q ≤ 1 / 1000 := by
    dsimp [q, r]
    calc
      648 * Real.exp (-7 * β / 8) ≤ 648 * (1 / 875001) := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := lt_of_le_of_lt hqsmall (by norm_num)
  let S : ℕ → Set (MatchingCylinderContour P) := fun m =>
    {δ | matchingCylinderContoursIncompatible γ δ ∧ matchingCylinderContourSize δ = m}
  have hfinite : ∀ m, (S m).Finite := by
    intro m
    exact matchingCylinderIncompatibleContourSet_finite n Θ₁ Θ₂ M γ m
  have hgroup : matchingCylinderAncestorSum n Θ₁ Θ₂ M β γ =
      ∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m := by
    unfold matchingCylinderAncestorSum
    exact tsum_shells (matchingCylinderContoursIncompatible γ)
      matchingCylinderContourSize (matchingCylinderWeightedActivity β) hfinite
  have hzero : (hfinite 0).toFinset.card = 0 := by
    by_contra hne
    have hcard : 0 < (hfinite 0).toFinset.card := Nat.pos_of_ne_zero hne
    have hncard : 0 < (S 0).ncard := by
      rw [Set.ncard_eq_toFinset_card (S 0) (hfinite 0)]
      exact hcard
    obtain ⟨δ, hδ⟩ := (Set.ncard_pos (hfinite 0)).mp hncard
    have hδ' := hδ
    change matchingCylinderContoursIncompatible γ δ ∧
      matchingCylinderContourSize δ = 0 at hδ'
    exact (Nat.ne_of_gt (matchingCylinderContourSize_pos δ)) hδ'.2
  have hterms : ∀ m,
      (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m ≤
        if 0 < m then ENNReal.ofReal
          (19 * (matchingCylinderContourSize γ : ℝ) * q ^ m) else 0 := by
    intro m
    by_cases hm : 0 < m
    · rw [if_pos hm]
      have hcount : (S m).ncard ≤
          19 * matchingCylinderContourSize γ * 18 ^ (2 * (m - 1)) := by
        exact matchingCylinderAncestorCountBound n Θ₁ Θ₂ M γ m
      rw [← Set.ncard_eq_toFinset_card (S m) (hfinite m)]
      simpa [q, r] using ancestor_ennreal_shell_bound
        (S m).ncard (matchingCylinderContourSize γ) m β r hm hr rfl hcount
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst m
      simp [hzero, matchingCylinderWeightedActivity]
  have hsumle :
      (∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m) ≤
        ∑' m, if 0 < m then ENNReal.ofReal
          (19 * (matchingCylinderContourSize γ : ℝ) * q ^ m) else 0 :=
    ENNReal.tsum_le_tsum hterms
  have hfactor :
      (∑' m, if 0 < m then ENNReal.ofReal
          (19 * (matchingCylinderContourSize γ : ℝ) * q ^ m) else 0) =
        ENNReal.ofReal (19 * (matchingCylinderContourSize γ : ℝ)) *
          ENNReal.ofReal (q / (1 - q)) := by
    calc
      _ = ∑' m, ENNReal.ofReal (19 * (matchingCylinderContourSize γ : ℝ)) *
            (if 0 < m then ENNReal.ofReal (q ^ m) else 0) := by
        apply tsum_congr
        intro m
        by_cases hm : 0 < m
        · have hmul : ENNReal.ofReal
              (19 * (matchingCylinderContourSize γ : ℝ) * q ^ m) =
                ENNReal.ofReal (19 * (matchingCylinderContourSize γ : ℝ)) *
                  ENNReal.ofReal (q ^ m) := by
              rw [ENNReal.ofReal_mul (by positivity)]
          simpa [hm] using hmul
        · simp [hm]
      _ = ENNReal.ofReal (19 * (matchingCylinderContourSize γ : ℝ)) *
            (∑' m, if 0 < m then ENNReal.ofReal (q ^ m) else 0) := ENNReal.tsum_mul_left
      _ = _ := by rw [tsum_cond_geometric_succ q hq0 hq1]
  have hratio : 19 * q / (1 - q) ≤ 1 / 4 := by
    have hden : 0 < 1 - q := by linarith
    apply (div_le_iff₀ hden).2
    nlinarith [hqsmall]
  have hmass : 0 ≤ (matchingCylinderContourSize γ : ℝ) := Nat.cast_nonneg _
  have hreal : 19 * (matchingCylinderContourSize γ : ℝ) * (q / (1 - q)) ≤
      (1 / 4 : ℝ) * (matchingCylinderContourSize γ : ℝ) := by
    calc
      _ = (matchingCylinderContourSize γ : ℝ) * (19 * q / (1 - q)) := by ring
      _ ≤ (matchingCylinderContourSize γ : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hratio hmass
      _ = _ := by ring
  have htotal : matchingCylinderAncestorSum n Θ₁ Θ₂ M β γ ≤
      ENNReal.ofReal ((1 / 4 : ℝ) * (matchingCylinderContourSize γ : ℝ)) := by
    calc
      _ = ∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m := hgroup
      _ ≤ _ := hsumle
      _ = ENNReal.ofReal (19 * (matchingCylinderContourSize γ : ℝ)) *
            ENNReal.ofReal (q / (1 - q)) := hfactor
      _ = ENNReal.ofReal
            (19 * (matchingCylinderContourSize γ : ℝ) * (q / (1 - q))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  refine ⟨?_, ?_⟩
  · simpa [matchingCylinderAncestorKappa] using htotal
  · norm_num [matchingCylinderAncestorKappa]

/-- Fixed quantitative estimate used to instantiate the absolute constants in the source node. -/
private theorem isingFillingBudget_fixed
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ) (hβ : 1000000 ≤ β)
    (v : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    matchingCylinderFillingSum n Θ₁ Θ₂ M β v ≤
      ENNReal.ofReal (42000000 * Real.exp (-β / 2)) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  letI : Countable (MatchingCylinderContour P) := matchingCylinderContours_countable n Θ₁ Θ₂ M
  let r : ℝ := Real.exp (-7 * β / 8)
  let q : ℝ := 5184 * r
  have hr : 0 ≤ r := by positivity
  have hrsmall : r ≤ 1 / 875001 := matchingCylinder_exp_decay_bound β hβ
  have hqsmall : q ≤ 1 / 100 := by
    dsimp [q, r]
    calc
      5184 * Real.exp (-7 * β / 8) ≤ 5184 * (1 / 875001) := by gcongr
      _ ≤ 1 / 100 := by norm_num
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := lt_of_le_of_lt hqsmall (by norm_num)
  let S : ℕ → Set (MatchingCylinderContour P) := fun m =>
    {γ | γ.filling v = true ∧ matchingCylinderContourSize γ = m}
  have hfinite : ∀ m, (S m).Finite := by
    intro m
    exact matchingCylinderFillingContourSet_finite n Θ₁ Θ₂ M v m
  have hgroup : matchingCylinderFillingSum n Θ₁ Θ₂ M β v =
      ∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m := by
    unfold matchingCylinderFillingSum
    exact tsum_shells (fun γ : MatchingCylinderContour P => γ.filling v = true)
      matchingCylinderContourSize (matchingCylinderWeightedActivity β) hfinite
  have hzero : (hfinite 0).toFinset.card = 0 := by
    by_contra hne
    have hcard : 0 < (hfinite 0).toFinset.card := Nat.pos_of_ne_zero hne
    have hncard : 0 < (S 0).ncard := by
      rw [Set.ncard_eq_toFinset_card (S 0) (hfinite 0)]
      exact hcard
    obtain ⟨γ, hγ⟩ := (Set.ncard_pos (hfinite 0)).mp hncard
    have hγ' := hγ
    change γ.filling v = true ∧ matchingCylinderContourSize γ = 0 at hγ'
    exact (Nat.ne_of_gt (matchingCylinderContourSize_pos γ)) hγ'.2
  have hterms : ∀ m,
      (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m ≤
        if 0 < m then ENNReal.ofReal (3993 * q ^ m) else 0 := by
    intro m
    by_cases hm : 0 < m
    · rw [if_pos hm]
      have hcount : (S m).ncard ≤ 3 * (10 * m + 1) ^ 3 * 18 ^ (2 * (m - 1)) :=
        matchingCylinderFillingCountBound n Θ₁ Θ₂ M v m
      rw [← Set.ncard_eq_toFinset_card (S m) (hfinite m)]
      simpa [q, r] using filling_ennreal_shell_bound
        (S m).ncard m β r hm hr rfl hcount
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst m
      simp [hzero, matchingCylinderWeightedActivity]
  have hsumle :
      (∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m) ≤
        ∑' m, if 0 < m then ENNReal.ofReal (3993 * q ^ m) else 0 :=
    ENNReal.tsum_le_tsum hterms
  have hfactor :
      (∑' m, if 0 < m then ENNReal.ofReal (3993 * q ^ m) else 0) =
        ENNReal.ofReal 3993 * ENNReal.ofReal (q / (1 - q)) := by
    calc
      _ = ∑' m, ENNReal.ofReal 3993 *
            (if 0 < m then ENNReal.ofReal (q ^ m) else 0) := by
        apply tsum_congr
        intro m
        by_cases hm : 0 < m
        · have hmul : ENNReal.ofReal (3993 * q ^ m) =
              ENNReal.ofReal 3993 * ENNReal.ofReal (q ^ m) := by
              rw [ENNReal.ofReal_mul (by norm_num)]
          simpa [hm] using hmul
        · simp [hm]
      _ = ENNReal.ofReal 3993 * (∑' m, if 0 < m then ENNReal.ofReal (q ^ m) else 0) :=
        ENNReal.tsum_mul_left
      _ = _ := by rw [tsum_cond_geometric_succ q hq0 hq1]
  have htail : q / (1 - q) ≤ 2 * q := by
    have hden : 0 < 1 - q := by linarith
    apply (div_le_iff₀ hden).2
    nlinarith [hqsmall]
  have hβ0 : 0 ≤ β := by linarith
  have hr_exp : r ≤ Real.exp (-β / 2) := by
    change Real.exp (-7 * β / 8) ≤ Real.exp (-β / 2)
    apply Real.exp_le_exp.mpr
    nlinarith [hβ0]
  have hreal : 3993 * (q / (1 - q)) ≤ 42000000 * Real.exp (-β / 2) := by
    calc
      3993 * (q / (1 - q)) ≤ 3993 * (2 * q) :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
      _ = 41399424 * r := by dsimp [q]; ring_nf
      _ ≤ 41399424 * Real.exp (-β / 2) :=
        mul_le_mul_of_nonneg_left hr_exp (by norm_num)
      _ ≤ 42000000 * Real.exp (-β / 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_nonneg _)
  have htotal : matchingCylinderFillingSum n Θ₁ Θ₂ M β v ≤
      ENNReal.ofReal (42000000 * Real.exp (-β / 2)) := by
    calc
      _ = ∑' m, (hfinite m).toFinset.card * matchingCylinderWeightedActivity β m := hgroup
      _ ≤ _ := hsumle
      _ = ENNReal.ofReal 3993 * ENNReal.ofReal (q / (1 - q)) := hfactor
      _ = ENNReal.ofReal (3993 * (q / (1 - q))) := by
        exact (ENNReal.ofReal_mul (p := 3993) (q := q / (1 - q)) (by norm_num)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  exact htotal

/-- **Statement (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).**

Verbatim Lean statement:
`∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 ∀ (n Θ₁ Θ₂ : ℕ+) (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (β : ℝ), 1000000 ≤ β →
 ∀ v: MatchingCylinderCube
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)),
 matchingCylinderFillingSum n Θ₁ Θ₂ M β v ≤
 ENNReal.ofReal (C * Real.exp (-c * β))`.

Source correspondence, one clause per source item:
- Absolute constants `C,c`: they are existentially quantified before all cylinder, sector,
 temperature, and cube parameters.
- The source parameter `a=β/8`: it is used in `matchingCylinderWeightedActivity` in the sum.
- “β sufficiently large”: the explicit premise is `1000000 ≤ β`.
- “For each cube v”: the cube binder follows the cylinder, sector, and temperature binders.
- The contour activity sum over fillings containing `v`, with mass weight: this is
 `matchingCylinderFillingSum`; its nonnegative value is represented in `ENNReal` and bounded by
 `ENNReal.ofReal (C * Real.exp (-c * β))`.
- Independence of `v`, cutoff, periods, and auxiliary sector: `C,c` precede and do not depend on
 any of these binders; the carrier is the infinite matching cylinder. -/
theorem isingFillingBudget :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (β : ℝ), 1000000 ≤ β →
        ∀ v : MatchingCylinderCube
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)),
          matchingCylinderFillingSum n Θ₁ Θ₂ M β v ≤
            ENNReal.ofReal (C * Real.exp (-c * β)) := by
  refine ⟨42000000, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ M β hβ v
  have h := isingFillingBudget_fixed n Θ₁ Θ₂ M β hβ v
  have hexp : Real.exp (-β / 2) = Real.exp (-( (1 / 2 : ℝ) * β)) := by
    congr 1
    ring
  rw [hexp] at h
  have harg : -((1 / 2 : ℝ) * β) = -(1 / 2 : ℝ) * β := by ring
  rw [harg] at h
  exact h

end TiltedIsing.Impl.Ising

end


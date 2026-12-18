-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourGas
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Erasure.StepsCore

import Mathlib.Tactic

/-!
# Finite quotient plaquette carrier for the contour tree budget

The source counts connected plaquette sets on a finite tilted cylinder and invokes a rooted
lattice-animal bound (§6.6.1 [`sec:ising-bubbles`]). The carrier below is the quotient
of bond plaquettes by the cylinder's two tilted periods, restricted to representatives in a
finite fundamental box. -/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- The period-equivalence relation on lifted bond plaquettes in the tilted cylinder. -/
def PeriodEquivalentPlaquette (n Θ₁ Θ₂ : ℕ+) (b b' : Bond) : Prop :=
  ∃ δ : Cube, TiltedIsing.InPeriodLattice n Θ₁ Θ₂ δ ∧ b = translateBond δ b'

private theorem inPeriodLattice_add (n Θ₁ Θ₂ : ℕ+) {u v : Cube}
    (hu : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ u)
    (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (u + v) := by
  rcases hu with ⟨a, b, rfl⟩
  rcases hv with ⟨c, d, rfl⟩
  refine ⟨a + c, b + d, ?_⟩
  ext <;> simp <;> ring

/-- Setoid of plaquette lifts modulo the tilted period lattice. -/
def periodPlaquetteSetoid (n Θ₁ Θ₂ : ℕ+) : Setoid Bond where
  r := PeriodEquivalentPlaquette n Θ₁ Θ₂
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      refine ⟨(0, 0, 0), ?_, ?_⟩
      · exact ⟨0, 0, by simp⟩
      · apply Prod.ext
        · simp [translateBond]
        · rfl
    · intro b b' h
      rcases h with ⟨δ, hδ, heq⟩
      refine ⟨-δ, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ, ?_⟩
      have heq' : b = (b'.1 + δ, b'.2) := by simpa [translateBond] using heq
      have hcoord : b.1 = b'.1 + δ := congrArg (fun x : Bond => x.1) heq'
      have hdir : b.2 = b'.2 := by
        simpa using congrArg (fun x : Bond => x.2) heq'
      apply Prod.ext
      · calc
          b'.1 = b'.1 + (δ + -δ) := by simp
          _ = (b'.1 + δ) + -δ := by simp [add_assoc]
          _ = b.1 + -δ := by rw [← hcoord]
      · exact hdir.symm
    · intro b b' b'' h₁ h₂
      rcases h₁ with ⟨δ, hδ, heq⟩
      rcases h₂ with ⟨ε, hε, heq'⟩
      refine ⟨δ + ε, inPeriodLattice_add n Θ₁ Θ₂ hδ hε, ?_⟩
      have heq'' : b = (b'.1 + δ, b'.2) := by simpa [translateBond] using heq
      have heq''' : b' = (b''.1 + ε, b''.2) := by simpa [translateBond] using heq'
      have hcoord : b.1 = b'.1 + δ := congrArg (fun x : Bond => x.1) heq''
      have hcoord' : b'.1 = b''.1 + ε := congrArg (fun x : Bond => x.1) heq'''
      have hdir : b.2 = b'.2 := by
        simpa using congrArg (fun x : Bond => x.2) heq''
      have hdir' : b'.2 = b''.2 := by
        simpa using congrArg (fun x : Bond => x.2) heq'''
      apply Prod.ext
      · calc
          b.1 = b'.1 + δ := hcoord
          _ = (b''.1 + ε) + δ := by rw [hcoord']
          _ = b''.1 + (δ + ε) := by simp [add_assoc, add_comm ε δ]
      · exact hdir.trans hdir'

/-- Bond plaquettes modulo the tilted periods (§6.6.1 [`sec:ising-bubbles`]). -/
abbrev CylinderPlaquetteQuotient (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (periodPlaquetteSetoid n Θ₁ Θ₂)

/-- Quotient-cylinder plaquettes are adjacent when some pair of their lifts shares a dual edge. -/
def CylinderPlaquetteAdjacent (n Θ₁ Θ₂ : ℕ+)
    (q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂) : Prop :=
  ∃ b b' : Bond,
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q ∧
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' = q' ∧
    TiltedIsing.PlaquetteAdj b b'

/-- The simple graph of quotient plaquettes sharing an edge. -/
def cylinderPlaquetteGraph (n Θ₁ Θ₂ : ℕ+) :
    SimpleGraph (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
  SimpleGraph.fromRel (CylinderPlaquetteAdjacent n Θ₁ Θ₂)

theorem cylinderPlaquetteAdjacent_symm (n Θ₁ Θ₂ : ℕ+)
    {q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂}
    (h : CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q') :
    CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  rcases hadj with ⟨hne, c, i, j, hij, hleft, hright⟩
  exact ⟨b', b, hb', hb, hne.symm, c, i, j, hij, hright, hleft⟩

private def localPlaquetteCandidateBond (b : Bond) (j : Fin 3) (k : Fin 6) : Bond :=
  if k.val = 0 then (b.1, j)
  else if k.val = 1 then (b.1 + TiltedIsing.unitVec j, b.2)
  else if k.val = 2 then (b.1 + TiltedIsing.unitVec b.2, j)
  else if k.val = 3 then (b.1 - TiltedIsing.unitVec j, b.2)
  else if k.val = 4 then (b.1 - TiltedIsing.unitVec j, j)
  else (b.1 - TiltedIsing.unitVec j + TiltedIsing.unitVec b.2, j)

private def localPlaquetteCandidates (b : Bond) : Finset Bond :=
  Finset.univ.biUnion fun j : Fin 3 =>
    Finset.univ.image (localPlaquetteCandidateBond b j)

private theorem localPlaquetteCandidate_mem (b : Bond) (j : Fin 3) (k : Fin 6) :
    localPlaquetteCandidateBond b j k ∈ localPlaquetteCandidates b := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

private theorem plaquetteAdj_mem_localCandidates {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : b' ∈ localPlaquetteCandidates b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  rcases hb with hb | hb | hb | hb
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, i) j 0
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, i) j 1
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, i) j 2
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, j) i 0
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, j) i 2
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c, j) i 1
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 3
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 4
    · subst b'
      exact (hne rfl).elim
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond, add_assoc] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec j, i) j 5
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 4
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 3
    · subst b'
      simpa [localPlaquetteCandidates, localPlaquetteCandidateBond, add_comm] using
        localPlaquetteCandidate_mem (c + TiltedIsing.unitVec i, j) i 5
    · subst b'
      exact (hne rfl).elim

private theorem localPlaquetteCandidates_card_le (b : Bond) :
    (localPlaquetteCandidates b).card ≤ 18 := by
  classical
  unfold localPlaquetteCandidates
  calc
    (Finset.univ.biUnion fun j : Fin 3 =>
        Finset.univ.image (localPlaquetteCandidateBond b j)).card ≤
      ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.image (localPlaquetteCandidateBond b j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 3)), 6 := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.card_image_le).trans_eq (by simp)
    _ = 18 := by simp

private theorem plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem translateBond_injective (δ : Cube) : Function.Injective (translateBond δ) := by
  intro b b' h
  rcases b with ⟨c, i⟩
  rcases b' with ⟨c', i'⟩
  change (c + δ, i) = (c' + δ, i') at h
  have hc : c + δ = c' + δ := congrArg Prod.fst h
  have hi : i = i' := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel hc) hi

private theorem translateBond_step (δ c : Cube) (i j : Fin 3) :
    translateBond δ (c + TiltedIsing.unitVec j, i) =
      (c + δ + TiltedIsing.unitVec j, i) := by
  apply Prod.ext
  · simp [translateBond]
    abel
  · rfl

private theorem translateBond_square_mem (δ c : Cube) (i j : Fin 3) (b : Bond)
    (h : b = (c, i) ∨ b = (c, j) ∨
      b = (c + TiltedIsing.unitVec j, i) ∨
        b = (c + TiltedIsing.unitVec i, j)) :
    translateBond δ b = (c + δ, i) ∨ translateBond δ b = (c + δ, j) ∨
      translateBond δ b = (c + δ + TiltedIsing.unitVec j, i) ∨
        translateBond δ b = (c + δ + TiltedIsing.unitVec i, j) := by
  rcases h with h | h | h | h
  · subst b
    exact Or.inl (by simp [translateBond])
  · subst b
    exact Or.inr (Or.inl (by simp [translateBond]))
  · subst b
    exact Or.inr (Or.inr (Or.inl (translateBond_step δ c i j)))
  · subst b
    exact Or.inr (Or.inr (Or.inr (translateBond_step δ c j i)))

private theorem plaquetteAdj_translate (δ : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond δ b) (translateBond δ b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + δ, i, j, hij, translateBond_square_mem δ c i j b hb,
    translateBond_square_mem δ c i j b' hb'⟩
  intro heq
  exact hne (translateBond_injective δ heq)

private theorem translateBond_cancel (δ : Cube) (b : Bond) :
    translateBond (-δ) (translateBond δ b) = b := by
  rcases b with ⟨c, i⟩
  apply Prod.ext
  · simp [translateBond]
  · rfl

/-- A chosen lift of a quotient plaquette, used only to state its finite local neighborhood. -/
noncomputable def cylinderPlaquetteLift {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) : Bond :=
  Classical.choose (Quotient.exists_rep q)

private theorem cylinderPlaquetteLift_spec {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

private def cylinderPlaquetteLocalNeighborSet {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) : Set (CylinderPlaquetteQuotient n Θ₁ Θ₂) :=
  Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) ''
    (localPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond)

private theorem cylinderPlaquetteLocalNeighborSet_finite {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (cylinderPlaquetteLocalNeighborSet q).Finite := by
  exact (Finset.finite_toSet (localPlaquetteCandidates (cylinderPlaquetteLift q))).image _

private theorem cylinderPlaquetteLocalNeighborSet_ncard_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (cylinderPlaquetteLocalNeighborSet q).ncard ≤ 18 := by
  unfold cylinderPlaquetteLocalNeighborSet
  calc
    (Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) ''
        (localPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond)).ncard ≤
      (localPlaquetteCandidates (cylinderPlaquetteLift q) : Set Bond).ncard :=
      Set.ncard_image_le
    _ = (localPlaquetteCandidates (cylinderPlaquetteLift q)).card := by simp
    _ ≤ 18 := localPlaquetteCandidates_card_le _

private theorem cylinderPlaquetteAdjacent_mem_localNeighborSet {n Θ₁ Θ₂ : ℕ+}
    {q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂}
    (h : CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q') : q' ∈
      cylinderPlaquetteLocalNeighborSet q := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hclass : Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b =
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) := by
    calc
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q := hb
      _ = Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (cylinderPlaquetteLift q) :=
        (cylinderPlaquetteLift_spec q).symm
  rcases Quotient.exact hclass with ⟨δ, hδ, hbd⟩
  have hadj' : TiltedIsing.PlaquetteAdj (cylinderPlaquetteLift q)
      (translateBond (-δ) b') := by
    have htrans := plaquetteAdj_translate (-δ) hadj
    rw [hbd, translateBond_cancel] at htrans
    exact htrans
  have hmem := plaquetteAdj_mem_localCandidates hadj'
  refine ⟨translateBond (-δ) b', hmem, ?_⟩
  calc
    Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) (translateBond (-δ) b') =
        Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b' := by
          apply Quotient.sound
          exact ⟨-δ, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ, rfl⟩
    _ = q' := hb'

theorem cylinderPlaquetteNeighborSet_finite_card_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q).Finite ∧
      ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q).ncard ≤ 18 := by
  have hsub : ((cylinderPlaquetteGraph n Θ₁ Θ₂).neighborSet q) ⊆
      cylinderPlaquetteLocalNeighborSet q := by
    intro q' hq'
    rw [SimpleGraph.mem_neighborSet] at hq'
    change q ≠ q' ∧
      (CylinderPlaquetteAdjacent n Θ₁ Θ₂ q q' ∨
        CylinderPlaquetteAdjacent n Θ₁ Θ₂ q' q) at hq'
    rcases hq'.2 with hforward | hbackward
    · exact cylinderPlaquetteAdjacent_mem_localNeighborSet hforward
    · exact cylinderPlaquetteAdjacent_mem_localNeighborSet
        (cylinderPlaquetteAdjacent_symm n Θ₁ Θ₂ hbackward)
  constructor
  · exact (cylinderPlaquetteLocalNeighborSet_finite q).subset hsub
  · exact (Set.ncard_le_ncard hsub (cylinderPlaquetteLocalNeighborSet_finite q)).trans
      (cylinderPlaquetteLocalNeighborSet_ncard_le q)

/-- Rooted connected plaquette sets in the finite tilted-cylinder quotient satisfy the depth-first
animal bound used in the polymer estimate (§6.6.1 [`sec:ising-bubbles`]). -/
theorem cylinderPlaquetteRootedConnectedSetCount (n Θ₁ Θ₂ : ℕ+)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (m : ℕ) :
    (TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets
      (cylinderPlaquetteGraph n Θ₁ Θ₂) q m).ncard ≤ 18 ^ (2 * (m - 1)) := by
  classical
  exact TiltedIsing.Impl.Combinatorics.rootedConnectedSetCount
    (cylinderPlaquetteGraph n Θ₁ Θ₂) 18
    (fun q => cylinderPlaquetteNeighborSet_finite_card_le q) q m

/-- Vertical half-height of the finite cylinder's fundamental representative box. -/
@[expose] def cylinderPlaquetteHeightBound (Θ₁ Θ₂ : ℕ+) (M : ℕ) : ℤ :=
  (M : ℤ) + 2 * ((Θ₁ : ℕ) : ℤ) + 2 * ((Θ₂ : ℕ) : ℤ) + 2

/-- Bond representatives in one horizontal period cell and between the two fixed end slabs. -/
@[expose] def cylinderPlaquetteRepresentativeSet (n Θ₁ Θ₂ : ℕ+) (M : ℕ) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
    -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ b.1.2.2 ∧
      b.1.2.2 ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M}

/-- The finite quotient carrier of plaquettes in the finite tilted cylinder. -/
@[expose] def FiniteCylinderPlaquette (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {q : CylinderPlaquetteQuotient n Θ₁ Θ₂ //
    ∃ b ∈ cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M,
      Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b = q}

private theorem cylinderPlaquetteRepresentativeSet_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M).Finite := by
  let X : Set ℤ := Set.Ico 0 ((n : ℕ) : ℤ)
  let Y : Set ℤ := Set.Ico 0 ((n : ℕ) : ℤ)
  let B := cylinderPlaquetteHeightBound Θ₁ Θ₂ M
  let Z : Set ℤ := Set.Icc (-B) B
  let C : Set Cube := {c | c.1 ∈ X ∧ c.2.1 ∈ Y ∧ c.2.2 ∈ Z}
  let P : Set Bond := C ×ˢ (Set.univ : Set (Fin 3))
  have hX : X.Finite := Set.finite_Ico _ _
  have hY : Y.Finite := Set.finite_Ico _ _
  have hZ : Z.Finite := Set.finite_Icc _ _
  have hC : C.Finite := by
    have hprod : (X ×ˢ (Y ×ˢ Z)).Finite := hX.prod (hY.prod hZ)
    apply hprod.subset
    intro c hc
    change c.1 ∈ X ∧ c.2.1 ∈ Y ∧ c.2.2 ∈ Z at hc
    exact hc
  have hP : P.Finite := by
    change (C ×ˢ (Set.univ : Set (Fin 3))).Finite
    exact hC.prod (Set.toFinite (Set.univ : Set (Fin 3)))
  apply hP.subset
  intro b hb
  change 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
      -cylinderPlaquetteHeightBound Θ₁ Θ₂ M ≤ b.1.2.2 ∧
        b.1.2.2 ≤ cylinderPlaquetteHeightBound Θ₁ Θ₂ M at hb
  rcases hb with ⟨hx0, hxn, hy0, hyn, hz0, hzB⟩
  have hbX : b.1.1 ∈ X := by simpa [X, Set.mem_Ico] using And.intro hx0 hxn
  have hbY : b.1.2.1 ∈ Y := by simpa [Y, Set.mem_Ico] using And.intro hy0 hyn
  have hbZ : b.1.2.2 ∈ Z := by
    simpa [Z, Set.mem_Icc, B] using And.intro hz0 hzB
  apply Set.mem_prod.mpr
  constructor
  · change b.1.1 ∈ X ∧ b.1.2.1 ∈ Y ∧ b.1.2.2 ∈ Z
    exact ⟨hbX, hbY, hbZ⟩
  · exact Set.mem_univ _

/-- The active finite-cylinder plaquette quotient is finite. Its representatives are the
fundamental-box plaquettes, and quotienting identifies precisely the tilted translates. -/
theorem finiteCylinderPlaquette_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Finite (FiniteCylinderPlaquette n Θ₁ Θ₂ M) := by
  classical
  let R := cylinderPlaquetteRepresentativeSet n Θ₁ Θ₂ M
  let hR := cylinderPlaquetteRepresentativeSet_finite n Θ₁ Θ₂ M
  letI : Fintype {b : Bond // b ∈ R} := hR.fintype
  let f : {b : Bond // b ∈ R} → FiniteCylinderPlaquette n Θ₁ Θ₂ M := fun b =>
    ⟨Quotient.mk (periodPlaquetteSetoid n Θ₁ Θ₂) b.1, ⟨b.1, b.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro q
    rcases q.2 with ⟨b, hb, hq⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    apply Subtype.ext
    exact hq
  exact Finite.of_surjective f hf

end TiltedIsing.Impl.Ising

end

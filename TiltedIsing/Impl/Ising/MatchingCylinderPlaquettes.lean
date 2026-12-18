-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.DiagonalHeightFunction
public import TiltedIsing.Impl.Ising.PolymerTreeBudget

import Mathlib.Tactic

/-! # Plaquette animals on arbitrary infinite matching cylinders

The plaquette carrier of the proof of Proposition 6.25 [`prop:ising-contour-kernel`].
No height cutoff or positivity of the three face densities is imposed. Taking
`L = matchingPeriodLattice P` gives every matching sector. The local counting
argument works for every translation subgroup, with the same degree bound 18.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Cube classes on the infinite cylinder (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
abbrev CubeClass (L : AddSubgroup Cube) := Cube ⧸ L

/-- Plaquette classes retain their normal orientation (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
abbrev Plaquette (L : AddSubgroup Cube) := CubeClass L × Fin 3

/-- Projection of a lifted plaquette to the cylinder. -/
def project (L : AddSubgroup Cube) (b : Bond) : Plaquette L :=
  (QuotientAddGroup.mk b.1, b.2)

/-- Shared-edge adjacency before deletion of quotient loops (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def Adjacent (L : AddSubgroup Cube) (q q' : Plaquette L) : Prop :=
  ∃ b b' : Bond, project L b = q ∧ project L b' = q' ∧
    TiltedIsing.PlaquetteAdj b b'

/-- The plaquette graph on the infinite matching cylinder. -/
def graph (L : AddSubgroup Cube) : SimpleGraph (Plaquette L) :=
  SimpleGraph.fromRel (Adjacent L)

private theorem adjacent_symm (L : AddSubgroup Cube) {q q' : Plaquette L}
    (h : Adjacent L q q') : Adjacent L q' q := by
  rcases h with ⟨b, b', hb, hb', hne, c, i, j, hij, hl, hr⟩
  exact ⟨b', b, hb', hb, hne.symm, c, i, j, hij, hr, hl⟩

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

/-- A representative of a plaquette, used only for its finite local neighborhood. -/
noncomputable def lift {L : AddSubgroup Cube} (q : Plaquette L) : Bond :=
  ((QuotientAddGroup.mk_surjective q.1).choose, q.2)

private theorem lift_spec {L : AddSubgroup Cube} (q : Plaquette L) :
    project L (lift q) = q := by
  apply Prod.ext
  · exact (QuotientAddGroup.mk_surjective q.1).choose_spec
  · rfl

private theorem project_translate (L : AddSubgroup Cube) (δ : Cube) (hδ : δ ∈ L)
    (b : Bond) : project L (translateBond δ b) = project L b := by
  apply Prod.ext
  · apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa [translateBond] using hδ
  · rfl

private theorem adjacent_mem_candidates {L : AddSubgroup Cube} {q q' : Plaquette L}
    (h : Adjacent L q q') :
    q' ∈ (localPlaquetteCandidates (lift q)).image (project L) := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have heq := hb.trans (lift_spec q).symm
  have hc : (QuotientAddGroup.mk b.1 : CubeClass L) =
      QuotientAddGroup.mk (lift q).1 := congrArg Prod.fst heq
  have hd : b.2 = (lift q).2 := congrArg (fun q : Plaquette L => q.2) heq
  let δ := b.1 - (lift q).1
  have hδ : δ ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hbd : b = translateBond δ (lift q) := by
    apply Prod.ext
    · change b.1 = (lift q).1 + (b.1 - (lift q).1)
      abel
    · exact hd
  have htrans := plaquetteAdj_translate (-δ) hadj
  rw [hbd, translateBond_cancel] at htrans
  apply Finset.mem_image.mpr
  exact ⟨translateBond (-δ) b', plaquetteAdj_mem_localCandidates htrans,
    (project_translate L (-δ) (L.neg_mem hδ) b').trans hb'⟩

/-- Uniform finite degree, including sectors with zero coordinate face density. -/
theorem neighborSet_finite_card_le (L : AddSubgroup Cube) (q : Plaquette L) :
    ((graph L).neighborSet q).Finite ∧ ((graph L).neighborSet q).ncard ≤ 18 := by
  let s := (localPlaquetteCandidates (lift q)).image (project L)
  have hsub : (graph L).neighborSet q ⊆ (s : Set (Plaquette L)) := by
    intro q' hq'
    change q ≠ q' ∧ (Adjacent L q q' ∨ Adjacent L q' q) at hq'
    rcases hq'.2 with h | h
    · exact adjacent_mem_candidates h
    · exact adjacent_mem_candidates (adjacent_symm L h)
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  calc
    _ ≤ (s : Set (Plaquette L)).ncard := Set.ncard_le_ncard hsub s.finite_toSet
    _ = s.card := by simp
    _ ≤ (localPlaquetteCandidates (lift q)).card := Finset.card_image_le
    _ ≤ 18 := localPlaquetteCandidates_card_le _

/-- Rooted connected-set count on every infinite matching cylinder, with a
constant independent of the period lattice (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem rootedConnectedSetCount (L : AddSubgroup Cube) (q : Plaquette L) (m : ℕ) :
    (TiltedIsing.Impl.Combinatorics.rootedConnectedVertexSets (graph L) q m).ncard ≤
      18 ^ (2 * (m - 1)) := by
  classical
  exact TiltedIsing.Impl.Combinatorics.rootedConnectedSetCount
    (graph L) 18 (neighborSet_finite_card_le L) q m

end
end TiltedIsing.Impl.Ising.MatchingCylinder
end

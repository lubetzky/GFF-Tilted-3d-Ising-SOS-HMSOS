-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasReserve
public import TiltedIsing.Impl.Interface.Perturbation

import Mathlib.Tactic

/-!
# Matching-cylinder Ursell labels for the effective Ising interaction

The labels in the source contact functional are ordered clusters of zero-end contours on
`ℤ³/Γ_M` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). This module records their carrier, mass,
coefficient, contact test, and temperature-dependent activity using the infinite-height
matching-cylinder contour carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge

noncomputable section

/-- The contact carrier of an ordered matching-cylinder cluster, including each contour's
closed edge-neighborhood (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingMatchingClusterContactCarrier {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin (K.1 + 1) =>
    (K.2 i).val.biUnion closedNeighbors

/-- The source contact test: some contour of the ordered cluster overlaps the interface or
shares an edge with it (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingMatchingContourContacts
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (I : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) : Prop :=
  ∃ q ∈ γ.val, ∃ p ∈ I, q = p ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj q p

/-- The cluster carrier meets an interface exactly when one of its constituent contours is
incompatible with it. -/
def isingMatchingClusterContacts
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (I : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) : Prop :=
  ∃ p ∈ isingMatchingClusterContactCarrier K, p ∈ I

/-- The source mass `m_X = Σ_i |γ_i|` on the infinite-height cylinder. -/
def isingMatchingClusterMass
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℕ :=
  matchingSectorUrsellTupleMass K

/-- The source coefficient `b_X = -φᵀ(X)/k!`; the factorial is included here because labels are
ordered (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingMatchingClusterCoefficient
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℝ :=
  -((matchingSectorUrsellCoefficient K).re / (Nat.factorial (K.1 + 1) : ℝ))

/-- Activity of an ordered cluster at `t`, with the factorial already in its coefficient
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
def isingMatchingClusterActivity (t : ℝ)
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : ℝ :=
  isingMatchingClusterCoefficient K *
    Real.exp (-t * (isingMatchingClusterMass K : ℝ))

/-- Membership in the contact carrier is precisely the ordered-cluster touch test in the
source contour gas. -/
theorem mem_isingMatchingClusterContactCarrier_iff
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    p ∈ isingMatchingClusterContactCarrier K ↔
      matchingSectorUrsellTupleTouches K p = true := by
  classical
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hp⟩
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp⟩
    have hsupport : q ∈ matchingSectorUrsellTupleSupport K :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
    have hrel : q = p ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj q p := by
      rw [mem_closedNeighbors] at hp
      exact hp
    exact (matchingSectorUrsellTupleTouches_iff K p).mpr ⟨q, hsupport, hrel⟩
  · intro htouch
    rcases (matchingSectorUrsellTupleTouches_iff K p).mp htouch with ⟨q, hq, hqp⟩
    rcases Finset.mem_biUnion.mp hq with ⟨i, _, hq⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨q, hq, (mem_closedNeighbors q p).mpr hqp⟩⟩

/-- The cluster carrier contact indicator agrees with constituent-contour incompatibility. -/
theorem isingMatchingClusterContacts_iff
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (I : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) :
    isingMatchingClusterContacts K I ↔
      ∃ i : Fin (K.1 + 1), isingMatchingContourContacts (K.2 i) I := by
  classical
  constructor
  · rintro ⟨p, hp, hpI⟩
    have htouch := (mem_isingMatchingClusterContactCarrier_iff K p).mp hp
    rcases (matchingSectorUrsellTupleTouches_iff K p).mp htouch with ⟨q, hq, hqp⟩
    rcases Finset.mem_biUnion.mp hq with ⟨i, _, hq⟩
    refine ⟨i, q, hq, p, hpI, ?_⟩
    rcases hqp with heq | hadj
    · exact Or.inl heq
    · exact Or.inr hadj
  · rintro ⟨i, q, hq, p, hpI, hqp⟩
    have htouch : matchingSectorUrsellTupleTouches K p = true :=
      (matchingSectorUrsellTupleTouches_iff K p).mpr
        ⟨q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩, hqp⟩
    exact ⟨p, (mem_isingMatchingClusterContactCarrier_iff K p).mpr htouch, hpI⟩

/-- The source carrier has the uniform bounded-degree estimate
`|N_X| ≤ 19 m_X` on every matching cylinder (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
The closed neighborhood has at most 19 plaquettes, and the tuple mass is the sum of the
individual contour support sizes. -/
theorem isingMatchingClusterContactCarrier_card_le
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    (isingMatchingClusterContactCarrier K).card ≤
      19 * isingMatchingClusterMass K := by
  classical
  calc
    (isingMatchingClusterContactCarrier K).card ≤
        ∑ i : Fin (K.1 + 1), ((K.2 i).val.biUnion closedNeighbors).card := by
          unfold isingMatchingClusterContactCarrier
          exact Finset.card_biUnion_le
    _ ≤ ∑ i : Fin (K.1 + 1),
        ∑ p ∈ (K.2 i).val, (closedNeighbors p).card := by
          apply Finset.sum_le_sum
          intro i hi
          exact Finset.card_biUnion_le
    _ ≤ ∑ i : Fin (K.1 + 1),
        ∑ _p ∈ (K.2 i).val, 19 := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro p hp
          exact closedNeighbors_card_le p
    _ = 19 * isingMatchingClusterMass K := by
          simp only [isingMatchingClusterMass, matchingSectorUrsellTupleMass,
            MatchingCylinder.mass, Finset.sum_const, nsmul_eq_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          exact Nat.mul_comm _ _

/-- The closed edge-neighborhood carrier of a retained ordered contour cluster is connected
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). The nonzero Ursell coefficient forces the union of
contour supports to be connected, and adjoining each support's closed neighborhood preserves
connectedness. -/
theorem isingMatchingClusterContactCarrier_connected_of_nonzeroCoefficient
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (hcoeff : matchingSectorUrsellCoefficient K ≠ 0) :
    ((graph (contourSectorLattice n Θ₁ Θ₂ M)).induce
      (isingMatchingClusterContactCarrier K : Set _)).Connected := by
  classical
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let G := graph L
  let S := matchingSectorUrsellTupleSupport K
  let N := isingMatchingClusterContactCarrier K
  have hS : (G.induce (S : Set (Plaquette L))).Connected := by
    simpa [L, G, S] using
      matchingSectorUrsellTupleSupport_connected_of_nonzeroCoefficient M K hcoeff
  have hSN : (S : Set (Plaquette L)) ⊆ (N : Set (Plaquette L)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hpi⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨p, hpi, ?_⟩
    exact (mem_closedNeighbors p p).2 (Or.inl rfl)
  let inclusion : G.induce (S : Set (Plaquette L)) →g
      G.induce (N : Set (Plaquette L)) := {
    toFun := fun p => ⟨p.1, hSN p.2⟩
    map_rel' := by
      intro p q hpq
      exact hpq }
  have hN_nonempty : Nonempty {p : Plaquette L // p ∈ (N : Set (Plaquette L))} := by
    obtain ⟨p, hp⟩ := (K.2 ⟨0, Nat.zero_lt_succ K.1⟩).property.1
    have hpS : p ∈ S := by
      exact Finset.mem_biUnion.mpr
        ⟨⟨0, Nat.zero_lt_succ K.1⟩, Finset.mem_univ _, hp⟩
    exact ⟨⟨p, hSN hpS⟩⟩
  letI : Nonempty {p : Plaquette L // p ∈ (N : Set (Plaquette L))} := hN_nonempty
  refine ⟨?_⟩
  intro x y
  rcases Finset.mem_biUnion.mp x.2 with ⟨i, hi, hx⟩
  rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hpx⟩
  have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
  have hpx' := (mem_closedNeighbors p x.1).mp hpx
  rcases Finset.mem_biUnion.mp y.2 with ⟨j, hj, hy⟩
  rcases Finset.mem_biUnion.mp hy with ⟨q, hq, hqy⟩
  have hqS : q ∈ S := Finset.mem_biUnion.mpr ⟨j, hj, hq⟩
  have hqy' := (mem_closedNeighbors q y.1).mp hqy
  let pS : {z : Plaquette L // z ∈ (S : Set (Plaquette L))} := ⟨p, hpS⟩
  let qS : {z : Plaquette L // z ∈ (S : Set (Plaquette L))} := ⟨q, hqS⟩
  let pN : {z : Plaquette L // z ∈ (N : Set (Plaquette L))} := ⟨p, hSN hpS⟩
  let qN : {z : Plaquette L // z ∈ (N : Set (Plaquette L))} := ⟨q, hSN hqS⟩
  have hx_to_p : (G.induce (N : Set (Plaquette L))).Reachable x pN := by
    rcases hpx' with hEq | hAdj
    · have hEq' : x = pN := Subtype.ext hEq.symm
      rw [hEq']
    · have hAdj' : (G.induce (N : Set (Plaquette L))).Adj x pN := by
        change G.Adj x.1 p
        exact SimpleGraph.Adj.symm hAdj
      exact hAdj'.reachable
  have hp_to_hq : (G.induce (N : Set (Plaquette L))).Reachable pN qN := by
    exact SimpleGraph.Reachable.map inclusion (hS.preconnected pS qS)
  have hq_to_y : (G.induce (N : Set (Plaquette L))).Reachable qN y := by
    rcases hqy' with hEq | hAdj
    · have hEq' : qN = y := Subtype.ext hEq
      rw [hEq']
    · have hAdj' : (G.induce (N : Set (Plaquette L))).Adj qN y := by
        change G.Adj q y.1
        exact hAdj
      exact hAdj'.reachable
  exact hx_to_p.trans (hp_to_hq.trans hq_to_y)

/-- The source mass, coefficient, contact test, and activity identify the matching-cylinder
cluster term with the interface contact functional (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).
The factorial occurs once, in `b_X`, since the ordered tuple itself is the label. -/
theorem ising_admissible_perturbation_matchingSector_cluster_label_identification
    (t : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    isingMatchingClusterMass K =
      ∑ i : Fin (K.1 + 1), mass (K.2 i) ∧
    isingMatchingClusterCoefficient K =
      -((matchingSectorUrsellCoefficient K).re / (Nat.factorial (K.1 + 1) : ℝ)) ∧
    (∀ p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
      p ∈ isingMatchingClusterContactCarrier K ↔
        matchingSectorUrsellTupleTouches K p = true) ∧
    (∀ I : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
      isingMatchingClusterContacts K I ↔
        ∃ i : Fin (K.1 + 1), isingMatchingContourContacts (K.2 i) I) ∧
    isingMatchingClusterActivity t K =
      -matchingSectorUrsellTupleTerm t K := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro p
    exact mem_isingMatchingClusterContactCarrier_iff K p
  · intro I
    exact isingMatchingClusterContacts_iff K I
  · unfold isingMatchingClusterActivity isingMatchingClusterCoefficient
      isingMatchingClusterMass matchingSectorUrsellTupleTerm
      matchingSectorUrsellTupleMass MatchingCylinder.activity
    have hexp :
        Real.exp (-t * (∑ i : Fin (K.1 + 1), (mass (K.2 i) : ℝ))) =
          ∏ i : Fin (K.1 + 1), Real.exp (-t * (mass (K.2 i) : ℝ)) := by
      rw [show -t * (∑ i : Fin (K.1 + 1), (mass (K.2 i) : ℝ)) =
          ∑ i : Fin (K.1 + 1), (-t * (mass (K.2 i) : ℝ)) by simp [Finset.mul_sum]]
      simpa using
        (Real.exp_sum (Finset.univ : Finset (Fin (K.1 + 1)))
          (fun i => -t * (mass (K.2 i) : ℝ)))
    simp only [Nat.cast_sum]
    rw [hexp]
    ring

end
end TiltedIsing.Impl.Ising

end

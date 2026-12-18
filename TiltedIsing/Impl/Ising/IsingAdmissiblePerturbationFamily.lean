-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLabels
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationNonempty
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPlanarLabels
public import TiltedIsing.Impl.Interface.Perturbation

import Mathlib.Tactic

/-!
# Sector geometry for the effective interaction labels

This module identifies the plaquette coordinates of the matching-sector contour gas with the
auxiliary interface cylinder coordinates (Proposition 6.24 [`prop:ising-admissible-perturbation`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

noncomputable section

/-- Retained ordered Ursell clusters on one auxiliary matching cylinder. -/
abbrev IsingEffectiveCylinderLabel (S : InterfaceMatchingSector) :=
  {K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching //
    matchingSectorUrsellCoefficient K ≠ 0}

/-- The actual plaquette types of the planar and cylinder contact families. -/
abbrev IsingEffectiveFamilyPlaquette (w : Option InterfaceMatchingSector) :=
  match w with
  | none => Bond
  | some S => InterfaceCylinderPlaquette S

/-- The actual ordered-cluster labels of the planar and cylinder contact families. -/
abbrev IsingEffectiveFamilyLabel (w : Option InterfaceMatchingSector) :=
  match w with
  | none => PlanarIsingContactLabel
  | some S => IsingEffectiveCylinderLabel S

/-- The contact family is countable in every world. -/
theorem isingEffectiveFamilyLabel_countable (w : Option InterfaceMatchingSector) :
    Countable (IsingEffectiveFamilyLabel w) := by
  cases w with
  | none => infer_instance
  | some S => infer_instance

/-- The ordered-cluster label families are nonempty in the plane and on every matching
cylinder. This rules out empty-family vacuity while retaining the source's nonzero-Ursell filter.
 -/
theorem isingEffectiveFamilyLabels_nonempty :
    Nonempty (IsingEffectiveFamilyLabel none) ∧
      ∀ S, Nonempty (IsingEffectiveFamilyLabel (some S)) := by
  constructor
  · exact planarIsingContactLabels_nonempty
  · intro S
    exact isingAdmissiblePerturbationCylinderLabels_nonempty_for_sector S

/-- The matching-cylinder plaquette coordinates and the interface-cylinder coordinates have
the same period quotient; only the order of the normal and base coordinates differs. -/
def isingEffectiveContourSectorPlaquetteEquiv (S : InterfaceMatchingSector) :
    Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) ≃
      InterfaceCylinderPlaquette S := by
  have hL : contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching = S.periodLattice := by
    rfl
  let e : CubeClass (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) ≃
      Cube ⧸ S.periodLattice :=
    Equiv.cast (congrArg (fun L : AddSubgroup Cube => Cube ⧸ L) hL)
  exact (Equiv.prodCongr e (Equiv.refl _)).trans (Equiv.prodComm _ _)

@[simp] theorem isingEffectiveContourSectorPlaquetteEquiv_apply
    (S : InterfaceMatchingSector)
    (p : Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching)) :
    isingEffectiveContourSectorPlaquetteEquiv S p = (p.2, p.1) := by
  rfl

private theorem isingEffectiveContourSectorPlaquetteLift_iff
    (S : InterfaceMatchingSector)
    (p : Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching)) (b : Bond) :
    b ∈ InterfaceCylinderPlaquette.lift S
        (isingEffectiveContourSectorPlaquetteEquiv S p) ↔
      project (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) b = p := by
  rcases p with ⟨q, i⟩
  rw [isingEffectiveContourSectorPlaquetteEquiv_apply]
  simp [InterfaceCylinderPlaquette.lift, project, and_comm] <;> intro _ <;> rfl

private theorem isingEffectiveContourSectorPlaquetteAdj_iff
    (S : InterfaceMatchingSector)
    (p q : Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching)) :
    interfaceCylinderPlaquetteAdj S
        (isingEffectiveContourSectorPlaquetteEquiv S p)
        (isingEffectiveContourSectorPlaquetteEquiv S q) ↔
      p ≠ q ∧ Adjacent (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) p q := by
  constructor
  · rintro ⟨hne, b, hb, b', hb', hadj⟩
    refine ⟨?_, b, b', ?_, ?_, hadj⟩
    · intro heq
      apply hne
      rw [heq]
    · exact (isingEffectiveContourSectorPlaquetteLift_iff S p b).mp hb
    · exact (isingEffectiveContourSectorPlaquetteLift_iff S q b').mp hb'
  · rintro ⟨hne, b, b', hb, hb', hadj⟩
    refine ⟨?_, b, ?_, b', ?_, hadj⟩
    · intro heq
      exact hne ((isingEffectiveContourSectorPlaquetteEquiv S).injective heq)
    · exact (isingEffectiveContourSectorPlaquetteLift_iff S p b).mpr hb
    · exact (isingEffectiveContourSectorPlaquetteLift_iff S q b').mpr hb'

theorem isingEffectiveContourSectorPlaquetteGraph_adj_iff
    (S : InterfaceMatchingSector)
    (p q : Plaquette (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching)) :
    (interfaceCylinderPlaquetteGraph S).Adj
        (isingEffectiveContourSectorPlaquetteEquiv S p)
        (isingEffectiveContourSectorPlaquetteEquiv S q) ↔
      (graph (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching)).Adj p q := by
  have hrel := isingEffectiveContourSectorPlaquetteAdj_iff S p q
  have hsymm : Adjacent (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) q p ↔
      Adjacent (contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching) p q := by
    constructor
    · rintro ⟨b, b', hb, hb', h⟩
      exact ⟨b', b, hb', hb, by
        rcases h with ⟨hne, c, i, j, hij, h₁, h₂⟩
        exact ⟨hne.symm, c, i, j, hij, h₂, h₁⟩⟩
    · rintro ⟨b, b', hb, hb', h⟩
      exact ⟨b', b, hb', hb, by
        rcases h with ⟨hne, c, i, j, hij, h₁, h₂⟩
        exact ⟨hne.symm, c, i, j, hij, h₂, h₁⟩⟩
  change interfaceCylinderPlaquetteAdj S _ _ ↔ _
  rw [hrel]
  change _ ∧ _ ↔ _ ∧ (_ ∨ _)
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, hsymm.mp h⟩

/-- The interface-coordinate carrier of an ordered matching-cylinder cluster. -/
def isingEffectiveCylinderCarrier (S : InterfaceMatchingSector)
    (x : IsingEffectiveCylinderLabel S) : Finset (InterfaceCylinderPlaquette S) :=
  (isingMatchingClusterContactCarrier x.1).map
    (isingEffectiveContourSectorPlaquetteEquiv S).toEmbedding

/-- The concrete contact family for the full-lattice and matching-cylinder ordered clusters. -/
noncomputable def isingEffectiveInterfaceContactFamily : InterfaceContactFamily 19 where
  Sector := InterfaceMatchingSector
  Plaquette := IsingEffectiveFamilyPlaquette
  Label := IsingEffectiveFamilyLabel
  countableLabel := isingEffectiveFamilyLabel_countable
  graph := fun w =>
    match w with
    | none => planarPlaquetteGraph
    | some S => interfaceCylinderPlaquetteGraph S
  planarPlaquetteEquiv := Equiv.refl _
  planarGraph_matches := by
    intro p q
    change planarPlaquetteGraph.Adj p q ↔ interfacePlaquetteGraph.Adj p q
    change p ≠ q ∧ (TiltedIsing.PlaquetteAdj p q ∨ TiltedIsing.PlaquetteAdj q p) ↔
      TiltedIsing.PlaquetteAdj p q
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
        exact ⟨hne.symm, c, i, j, hij, hq, hp⟩
    · intro h
      exact ⟨h.1, Or.inl h⟩
  carrier := by
    intro w x
    cases w with
    | none => exact planarIsingClusterContactCarrier x.1
    | some S => exact isingEffectiveCylinderCarrier S x
  mass := by
    intro w x
    cases w with
    | none => exact planarIsingClusterMass x.1
    | some _ => exact isingMatchingClusterMass x.1
  coefficient := by
    intro w x
    cases w with
    | none => exact planarIsingClusterCoefficient x.1
    | some _ => exact isingMatchingClusterCoefficient x.1
  mass_pos := by
    intro w x
    cases w with
    | none => exact planarIsingClusterMass_pos x.1
    | some _ =>
        unfold isingMatchingClusterMass
        have h0 : 1 ≤ mass (x.1.2 ⟨0, Nat.zero_lt_succ x.1.1⟩) :=
          mass_pos _
        have hsum : mass (x.1.2 ⟨0, Nat.zero_lt_succ x.1.1⟩) ≤
            ∑ i : Fin (x.1.1 + 1), mass (x.1.2 i) :=
          Finset.single_le_sum
            (f := fun i : Fin (x.1.1 + 1) => mass (x.1.2 i))
            (fun i hi => Nat.zero_le _) (Finset.mem_univ _)
        simpa [matchingSectorUrsellTupleMass] using h0.trans hsum
  carrier_nonempty := by
    intro w x
    cases w with
    | none => exact planarIsingClusterContactCarrier_nonempty x.1
    | some S =>
        classical
        let i : Fin (x.1.1 + 1) := ⟨0, Nat.zero_lt_succ x.1.1⟩
        obtain ⟨p, hp⟩ := (x.1.2 i).property.1
        apply Finset.Nonempty.map
        refine ⟨p, ?_⟩
        unfold isingMatchingClusterContactCarrier
        apply Finset.mem_biUnion.mpr
        refine ⟨i, Finset.mem_univ _, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨p, hp, (mem_closedNeighbors p p).2 (Or.inl rfl)⟩
  carrier_connected := by
    intro w x
    cases w with
    | none =>
        exact planarIsingClusterContactCarrier_connected_of_nonzeroCoefficient
          x.1 x.2
    | some S =>
        classical
        let e := isingEffectiveContourSectorPlaquetteEquiv S
        let L := contourSectorLattice S.n S.Θ₁ S.Θ₂ S.matching
        let sourceCarrier := isingMatchingClusterContactCarrier x.1
        let targetCarrier := isingEffectiveCylinderCarrier S x
        have hsource : ((graph L).induce (sourceCarrier : Set _)).Connected := by
          simpa [L, sourceCarrier] using
            isingMatchingClusterContactCarrier_connected_of_nonzeroCoefficient
              S.matching x.1 x.2
        have hpreimage (y : {p : InterfaceCylinderPlaquette S // p ∈ targetCarrier}) :
            e.symm y.1 ∈ sourceCarrier := by
          have hy := y.property
          change y.1 ∈ sourceCarrier.map e.toEmbedding at hy
          rcases Finset.mem_map.mp hy with ⟨a, ha, hea⟩
          have hae : a = e.symm y.1 := by
            apply e.injective
            simpa [hea]
          simpa [hae] using ha
        let f : (graph L).induce (sourceCarrier : Set (Plaquette L)) →g
            (interfaceCylinderPlaquetteGraph S).induce (targetCarrier : Set _) := {
          toFun := fun p => ⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
          map_rel' := by
            intro p q hpq
            exact (isingEffectiveContourSectorPlaquetteGraph_adj_iff S p.1 q.1).mpr hpq }
        have htargetNonempty :
            Nonempty {p : InterfaceCylinderPlaquette S // p ∈ targetCarrier} := by
          let i : Fin (x.1.1 + 1) := ⟨0, Nat.zero_lt_succ x.1.1⟩
          obtain ⟨p, hp⟩ := (x.1.2 i).property.1
          have hp' : p ∈ sourceCarrier := by
            unfold sourceCarrier isingMatchingClusterContactCarrier
            apply Finset.mem_biUnion.mpr
            refine ⟨i, Finset.mem_univ _, ?_⟩
            apply Finset.mem_biUnion.mpr
            exact ⟨p, hp, (mem_closedNeighbors p p).2 (Or.inl rfl)⟩
          exact ⟨⟨e p, Finset.mem_map.mpr ⟨p, hp', rfl⟩⟩⟩
        letI : Nonempty {p : InterfaceCylinderPlaquette S // p ∈ targetCarrier} :=
          htargetNonempty
        let g : {p : InterfaceCylinderPlaquette S // p ∈ targetCarrier} →
            {p : Plaquette L // p ∈ sourceCarrier} := fun y =>
          ⟨e.symm y.1, hpreimage y⟩
        refine ⟨?_⟩
        intro y z
        have hwalk : ((graph L).induce (sourceCarrier : Set _)).Reachable (g y) (g z) :=
          hsource.preconnected (g y) (g z)
        have hmap := SimpleGraph.Reachable.map f hwalk
        have hfgy : f (g y) = y := by
          apply Subtype.ext
          rfl
        have hfgz : f (g z) = z := by
          apply Subtype.ext
          rfl
        simpa [hfgy, hfgz] using hmap
  carrier_size_le := by
    intro w x
    cases w with
    | none =>
        simpa [planarIsingClusterMass] using
          planarIsingClusterContactCarrier_card_le x.1
    | some S =>
        simpa [isingEffectiveCylinderCarrier, isingMatchingClusterMass] using
          isingMatchingClusterContactCarrier_card_le x.1

theorem isingEffectiveInterfaceContactFamily_labels_nonempty :
    Nonempty (isingEffectiveInterfaceContactFamily.Label none) ∧
      ∀ S, Nonempty (isingEffectiveInterfaceContactFamily.Label (some S)) :=
  isingEffectiveFamilyLabels_nonempty

/-- The matching-sector family records the source carrier, mass, factorial-normalized
coefficient, contact event, and activity of every retained ordered cluster
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
theorem isingEffectiveInterfaceContactFamily_cluster_label_identification
    (t : ℝ) (S : InterfaceMatchingSector)
    (K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching)
    (hK : matchingSectorUrsellCoefficient K ≠ 0) :
    isingEffectiveInterfaceContactFamily.mass (some S) ⟨K, hK⟩ =
        isingMatchingClusterMass K ∧
      isingEffectiveInterfaceContactFamily.coefficient (some S) ⟨K, hK⟩ =
        isingMatchingClusterCoefficient K ∧
      contactActivity isingEffectiveInterfaceContactFamily t (some S) ⟨K, hK⟩ =
        isingMatchingClusterActivity t K ∧
      (∀ p : InterfaceCylinderPlaquette S,
        p ∈ isingEffectiveInterfaceContactFamily.carrier (some S) ⟨K, hK⟩ ↔
          ∃ q ∈ isingMatchingClusterContactCarrier K,
            p = isingEffectiveContourSectorPlaquetteEquiv S q) ∧
      (∀ I : Finset (InterfaceCylinderPlaquette S),
        (∃ p ∈ I, p ∈ isingEffectiveInterfaceContactFamily.carrier (some S) ⟨K, hK⟩) ↔
          ∃ p ∈ I, ∃ q ∈ isingMatchingClusterContactCarrier K,
            p = isingEffectiveContourSectorPlaquetteEquiv S q) := by
  classical
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro p
    change p ∈ (isingMatchingClusterContactCarrier K).map
      (isingEffectiveContourSectorPlaquetteEquiv S).toEmbedding ↔ _
    constructor
    · intro hp
      rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
      exact ⟨q, hq, hqp.symm⟩
    · rintro ⟨q, hq, hpq⟩
      exact Finset.mem_map.mpr ⟨q, hq, hpq.symm⟩
  · intro I
    constructor
    · rintro ⟨p, hpI, hp⟩
      rcases Finset.mem_map.mp hp with ⟨q, hq, hqp⟩
      exact ⟨_, by simpa [hqp] using hpI, q, hq, hqp.symm⟩
    · rintro ⟨p, hpI, q, hq, hpq⟩
      refine ⟨p, hpI, Finset.mem_map.mpr ⟨q, hq, ?_⟩⟩
      exact hpq.symm

end
end TiltedIsing.Impl.Ising

end

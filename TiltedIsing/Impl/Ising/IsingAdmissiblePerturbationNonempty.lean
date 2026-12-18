-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLabels
public import TiltedIsing.Impl.Ising.MatchingCylinderContourInstance

import Mathlib.Tactic

/-!
# Nonempty ordered-cluster labels in every auxiliary sector

The source retains ordered clusters with nonzero Ursell coefficient
(the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). This module constructs a one-contour cluster on each
matching cylinder, so the cylinder label family is not empty. -/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

noncomputable section
open scoped Classical

/-- A concrete sector in the local-embedding regime used for the non-vacuity witness. -/
def isingAdmissiblePerturbationWitnessSector : InterfaceMatchingSector :=
  ⟨3, 3, 3, by norm_num, CW.colMatching 3 3 3⟩

/-- No coordinate unit vector is a period in the concrete witness cylinder. This is the
geometric condition needed for the one-cube contour witness. -/
theorem interfaceMatchingSector_unitVec_not_mem_periodLattice
    (S : InterfaceMatchingSector) (i : Fin 3) :
    TiltedIsing.unitVec i ∉ S.periodLattice := by
  rw [S.periodLattice_eq_periodHom_range]
  rintro ⟨t, ht⟩
  have hproj := matchingPeriodHom_projection S.planeMatching t
  have hunit : diagProj (TiltedIsing.unitVec i) = t.val := by
    rw [← ht]
    exact hproj
  have hprojected : diagProj (TiltedIsing.unitVec i) ∈
      diagonalLattice S.n S.Θ₁ S.Θ₂ := by
    rw [hunit]
    exact t.property
  have hnonzero : diagProj (TiltedIsing.unitVec i) ≠ 0 := by
    rw [diagProj_unitVec]
    fin_cases i <;> norm_num
  have hshort := diagonalLattice_shortest S.n S.Θ₁ S.Θ₂
    (diagProj (TiltedIsing.unitVec i)) hprojected hnonzero
  have hn : (3 : ℤ) ≤ (S.n : ℤ) := by
    exact_mod_cast S.localEmbedding
  have hsmall : |(diagProj (TiltedIsing.unitVec i)).1| +
      |(diagProj (TiltedIsing.unitVec i)).2| ≤ 2 := by
    rw [diagProj_unitVec]
    fin_cases i <;> norm_num
  omega

/-- A one-cube zero-end contour on the infinite-height cylinder of any auxiliary sector. -/
noncomputable def isingAdmissiblePerturbationUnitCubeContour
    (S : InterfaceMatchingSector) : MatchingSectorContour S.n S.Θ₁ S.Θ₂ S.matching :=
  matchingCylinderSupportContour S.n S.Θ₁ S.Θ₂ S.matching
    (CW.cubeContour S.planeMatching
      (interfaceMatchingSector_unitVec_not_mem_periodLattice S))

/-- A concrete one-cube zero-end contour on the cylinder of `S`. -/
noncomputable def isingAdmissiblePerturbationWitnessContour :
    MatchingSectorContour isingAdmissiblePerturbationWitnessSector.n
      isingAdmissiblePerturbationWitnessSector.Θ₁
      isingAdmissiblePerturbationWitnessSector.Θ₂
      isingAdmissiblePerturbationWitnessSector.matching :=
  isingAdmissiblePerturbationUnitCubeContour isingAdmissiblePerturbationWitnessSector

/-- Every matching cylinder has a nonzero one-contour ordered-cluster label. -/
def isingAdmissiblePerturbationUnitCubeCluster (S : InterfaceMatchingSector) :
    MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching :=
  ⟨0, fun _ => isingAdmissiblePerturbationUnitCubeContour S⟩

/-- The one-contour Ursell coefficient is one on every matching cylinder. -/
theorem isingAdmissiblePerturbationUnitCubeCluster_coefficient
    (S : InterfaceMatchingSector) :
    matchingSectorUrsellCoefficient (isingAdmissiblePerturbationUnitCubeCluster S) = 1 := by
  classical
  have hEdgeEmpty : IsEmpty (FiniteGraphEdge 0) := by
    refine ⟨fun e => ?_⟩
    have heq : e.val.1 = e.val.2 := Fin.ext (by omega)
    exact (not_lt_of_ge heq.ge) e.property
  letI : Subsingleton (FiniteGraph 0) := ⟨fun E F => by
    apply Finset.ext
    intro e
    exact isEmptyElim e⟩
  change ursellCoefficient Incompatible (fun _ : Fin 1 =>
    isingAdmissiblePerturbationUnitCubeContour S) = 1
  unfold ursellCoefficient
  rw [Fintype.sum_eq_single (∅ : FiniteGraph 0)]
  · have hconn : graphConnected (∅ : FiniteGraph 0) := by
      intro i j
      have hij : i = j := Fin.ext (by omega)
      subst j
      exact Relation.ReflTransGen.refl
    rw [if_pos hconn]
    simp [graphWeight, graphAdjacent]
  · intro E hE
    exact (hE (Subsingleton.elim E ∅)).elim

/-- The ordered one-contour cluster retained by the effective interaction. -/
def isingAdmissiblePerturbationWitnessCluster :
    MatchingSectorUrsellTuple isingAdmissiblePerturbationWitnessSector.n
      isingAdmissiblePerturbationWitnessSector.Θ₁
      isingAdmissiblePerturbationWitnessSector.Θ₂
      isingAdmissiblePerturbationWitnessSector.matching :=
  isingAdmissiblePerturbationUnitCubeCluster isingAdmissiblePerturbationWitnessSector

/-- The one-contour Ursell coefficient is one, hence this witness is a retained cluster label. -/
theorem isingAdmissiblePerturbationWitnessCluster_coefficient :
    matchingSectorUrsellCoefficient
      isingAdmissiblePerturbationWitnessCluster = 1 := by
  simpa [isingAdmissiblePerturbationWitnessCluster] using
    isingAdmissiblePerturbationUnitCubeCluster_coefficient
      isingAdmissiblePerturbationWitnessSector

/-- Nonempty cylinder labels over each sector, with the source restriction to nonzero
Ursell coefficients. -/
theorem isingAdmissiblePerturbationCylinderLabels_nonempty_for_sector
    (S : InterfaceMatchingSector) :
    Nonempty {K : MatchingSectorUrsellTuple S.n S.Θ₁ S.Θ₂ S.matching //
      matchingSectorUrsellCoefficient K ≠ 0} := by
  refine ⟨⟨isingAdmissiblePerturbationUnitCubeCluster S, ?_⟩⟩
  rw [isingAdmissiblePerturbationUnitCubeCluster_coefficient]
  norm_num

/-- The nonempty cylinder label fiber for every matching sector, with labels represented by
ordered zero-end contour clusters and the source's nonzero-Ursell restriction. -/
theorem isingAdmissiblePerturbationCylinderLabels_nonempty :
    Nonempty {K : MatchingSectorUrsellTuple
      isingAdmissiblePerturbationWitnessSector.n
      isingAdmissiblePerturbationWitnessSector.Θ₁
      isingAdmissiblePerturbationWitnessSector.Θ₂
      isingAdmissiblePerturbationWitnessSector.matching //
        matchingSectorUrsellCoefficient K ≠ 0} := by
  refine ⟨⟨isingAdmissiblePerturbationWitnessCluster, ?_⟩⟩
  rw [isingAdmissiblePerturbationWitnessCluster_coefficient]
  norm_num

end
end TiltedIsing.Impl.Ising

end

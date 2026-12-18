-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumRoots
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import Mathlib.Tactic

/-! # The input footprint of the planar ultraviolet vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Lozenge

/-- The cells in the support of the planar input tuple of a fully contracted
first-step term. Both thin and fat labels at a pattern have the same support. -/
@[expose] noncomputable def witnessFirstStepPlanarVacuumCells
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Finset HexCoord :=
  (Finset.univ.biUnion fun v => rgPlanarPatternSupportFinset (i.2 v).1).image Prod.fst

/-- The vacuum root set projects with the same tuple projection as the
regular first-step fibres. This equality also applies to lifts whose
different inputs overlap after projection (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepVacuumCells_project
    (T : RGTorusShape) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hi : ∀ j, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (i.2 j).1 : Set HexVertex)) :
    witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T i hi) =
      (witnessFirstStepPlanarVacuumCells i).image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) := by
  let q := quotientHex (rgPeriodLattice T.basis)
  have hsupport (j : Fin (i.1 + 1)) :
      rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T (i.2 j).1 (hi j)) =
        (rgPlanarPatternSupportFinset (i.2 j).1).image q := by
    rw [rgTorusPatternSupport, torusFirstStep_projectPlanarPattern_edges]
    simp only [rgPlanarPatternSupportFinset, rgTorusEdgeFamilySupport, Finset.biUnion_image,
      Finset.image_biUnion]
    apply Finset.biUnion_congr rfl
    intro e he
    have hedge : honeycomb.Adj e.1 e.2 :=
      (i.2 j).1.1.2.1 e ((i.2 j).1.2.1.mem_toFinset.mp he)
    rw [torusFirstTrees_projectedEdge_support T e hedge]
    simp [q]
  unfold witnessFirstStepVacuumCells witnessFirstStepPlanarVacuumCells
  simp only [torusFirstStepCanonicalTupleProject, torusFirstTreesInputSupport, hsupport]
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨u.1, Finset.mem_image.mpr
      ⟨u, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_image.mpr ⟨q u, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩, rfl⟩

/-- An embedded full input footprint gives the same apportioned root
weight on the plane and on the torus, including the case where the chosen
root is absent. This uses injectivity only on the tuple's cells together
with its proposed root. -/
theorem witnessFirstStepVacuumRootWeight_project
    (T : RGTorusShape) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hi : ∀ j, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (i.2 j).1 : Set HexVertex))
    (x : HexCoord)
    (hinj : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (insert x (witnessFirstStepPlanarVacuumCells i : Set HexCoord)))
    (z : ℂ) :
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    let P := witnessFirstStepPlanarVacuumCells i
    let Q := witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T i hi)
    (if q x ∈ Q then z / (Q.card : ℂ) else 0) =
      if x ∈ P then z / (P.card : ℂ) else 0 := by
  intro q P Q
  have hQ : Q = P.image q := witnessFirstStepVacuumCells_project T i hi
  have hcard : Q.card = P.card := by
    rw [hQ]
    exact Finset.card_image_of_injOn (hinj.mono (Set.subset_insert x _))
  have hmem : q x ∈ Q ↔ x ∈ P := by
    rw [hQ]
    constructor
    · intro h
      obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp h
      have he : v = x := hinj (Set.mem_insert_of_mem _ hv) (Set.mem_insert _ _) hvx
      exact he ▸ hv
    · intro h
      exact Finset.mem_image.mpr ⟨x, h, rfl⟩
  simp only [hcard, hmem]

end TiltedIsing.Impl.Transfer

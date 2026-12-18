-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryProjectedChanges
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictionBase
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryStageEnds

/-! # Projected changed columns of isolated auxiliary histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem interfaceVerticalCubeStarAdj (z : Square) (k : ℤ) :
    TiltedIsing.StarAdj (z.1, z.2, k) (z.1, z.2, k + 1) := by
  constructor
  · intro h
    have hk := congrArg (fun c : Cube => c.2.2) h
    simp at hk
  · simp

/-- The changed cubes of two graph configurations in a fixed vertical column are joined by
face steps. This is the interval part of the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. -/
private theorem auxiliaryGraphChangedColumnProjection_attached_of_graph {n Θ₁ Θ₂ : ℕ+}
    (φ : Cube → Bool) (hφ : IsGraphConfiguration φ)
    (σ : Cube → Bool) (hσ : IsGraphConfiguration σ)
    (z : Square)
    (P : Set OrientedReferenceFace)
    (hanchor : columnReferenceFace φ z ∈ P)
    (hchange : ∃ k : ℤ, σ (z.1, z.2, k) ≠ φ (z.1, z.2, k)) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ c})).Connected ∧
    (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P ∩
      quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ c}).Nonempty := by
  classical
  let G := honeycombTorus n Θ₁ Θ₂
  let L := diagonalLattice n Θ₁ Θ₂
  let A := quotientHex L '' projectedFootprintTriangleSupport P
  let a := min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight φ z)
  let b := max (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight φ z)
  let rootHeight := if TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ z
    then TiltedIsing.columnHeight φ z - 1 else TiltedIsing.columnHeight φ z
  let D : Set Cube := {c | squareOfCube c = z ∧ σ c ≠ φ c}
  have hheight : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight φ z := by
    intro he
    obtain ⟨k, hk⟩ := hchange
    have hk' := (graph_spin_ne_iff_interval σ φ hσ
      hφ z k).mp hk
    rw [he, min_self, max_self] at hk'
    omega
  have hinterval (k : ℤ) :
      σ (z.1, z.2, k) ≠ φ (z.1, z.2, k) ↔ a ≤ k ∧ k < b := by
    dsimp [a, b]
    exact graph_spin_ne_iff_interval σ φ hσ
      hφ z k
  have hrootInt : a ≤ rootHeight ∧ rootHeight < b := by
    dsimp [a, b, rootHeight]
    split <;> omega
  have hrootChange : σ (z.1, z.2, rootHeight) ≠ φ (z.1, z.2, rootHeight) :=
    hinterval rootHeight |>.2 hrootInt
  let rootCube : Cube := (z.1, z.2, rootHeight)
  have hrootD : rootCube ∈ D := by
    change squareOfCube rootCube = z ∧ _
    exact ⟨rfl, hrootChange⟩
  have hchangedD (k : ℤ) (hk : a ≤ k ∧ k < b) : (z.1, z.2, k) ∈ D := by
    change squareOfCube (z.1, z.2, k) = z ∧ _
    exact ⟨rfl, (hinterval k).2 hk⟩
  let leftCube : Cube := (z.1, z.2, a)
  have hleftD : leftCube ∈ D := hchangedD a ⟨le_rfl, by
    dsimp [a, b]
    omega⟩
  have hleftReach : ∀ k : ℤ, (hk : a ≤ k) → (hkb : k < b) →
      (interfaceCubeStarGraph.induce D).Reachable ⟨leftCube, hleftD⟩
        ⟨(z.1, z.2, k), hchangedD k ⟨hk, hkb⟩⟩ := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base =>
        intro hkb
        exact SimpleGraph.Reachable.refl _
    | succ k hk ih =>
        intro hkb
        have hmid : (z.1, z.2, k) ∈ D := hchangedD k ⟨hk, by omega⟩
        have hnext : (z.1, z.2, k + 1) ∈ D := hchangedD (k + 1) ⟨by omega, hkb⟩
        have hstep : (interfaceCubeStarGraph.induce D).Adj
            ⟨(z.1, z.2, k), hmid⟩ ⟨(z.1, z.2, k + 1), hnext⟩ :=
          interfaceVerticalCubeStarAdj z k
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hstep)
  have hD : (interfaceCubeStarGraph.induce D).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨⟨leftCube, hleftD⟩, ?_⟩
    rintro ⟨c, hc⟩
    rcases hc with ⟨hcZ, hcChange⟩
    rcases c with ⟨cx, cy, ck⟩
    have hcZ' : (cx, cy) = z := by simpa [squareOfCube] using hcZ
    have hcx : cx = z.1 := congrArg Prod.fst hcZ'
    have hcy : cy = z.2 := congrArg Prod.snd hcZ'
    subst cx
    subst cy
    have hcInt := (hinterval ck).mp hcChange
    have hreach := hleftReach ck hcInt.1 hcInt.2
    exact hreach
  let U := ⋃ c ∈ D, interfaceCubeQuotientProjection
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) c
  have hU : (G.induce U).Connected := by
    simpa [U] using interfaceCubeProjection_union_connected_of_starConnected
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) D hD
  let q := columnReferenceFace φ z
  have hfaceIncident :
      cubeBoundaryBond rootCube (2, decide (TiltedIsing.columnHeight σ z <
        TiltedIsing.columnHeight φ z)) = q.1 := by
    by_cases hlt : TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ z
    · simp [q, rootCube, rootHeight, columnReferenceFace, cubeBoundaryBond, hlt]
    · simp [q, rootCube, rootHeight, columnReferenceFace, cubeBoundaryBond, hlt,
        TiltedIsing.unitVec]
  let v := (plaquetteEdge q.1.1 q.1.2).1
  have hvA : quotientHex L v ∈ A := ⟨v, ⟨q, hanchor, Or.inl rfl⟩, rfl⟩
  have hvU : quotientHex L v ∈ U := by
    simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image]
    refine ⟨rootCube, hrootD, v, ?_, rfl⟩
    change v ∈ cubeProjectionTriangles rootCube
    apply Finset.mem_biUnion.mpr
    refine ⟨(2, decide (TiltedIsing.columnHeight σ z < TiltedIsing.columnHeight φ z)),
      Finset.mem_univ _, ?_⟩
    rw [hfaceIncident]
    simp [v, projectedPlaquetteTriangles]
  have hUset : U = quotientHex L ''
      projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ c} := by
    ext w
    constructor
    · intro hw
      simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image] at hw
      obtain ⟨c, hcD, x, hx, hEq⟩ := hw
      refine ⟨x, ?_, hEq⟩
      exact ⟨c, hcD, hx⟩
    · rintro ⟨x, hx, hEq⟩
      obtain ⟨c, hcColumn, hx⟩ := hx
      simp only [U, Set.mem_iUnion, interfaceCubeQuotientProjection, Set.mem_image]
      exact ⟨c, hcColumn, x, hx, hEq⟩
  constructor
  · rw [← hUset]
    exact hU
  · rw [← hUset]
    exact ⟨quotientHex L v, hvA, hvU⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "φ" => auxiliaryReference S
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂

/-- Each changed column of either isolated lower stage has a connected projection
meeting the old footprint of its own base component (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryIsolatedLowerColumn_connected
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryHistoryBaseComponent X) (inner : Bool) (z : Square) :
    let keep := fun D => D = B
    let σ := if inner then cylInterfaceRestrictedOutput H F keep
      else cylInterfaceRestrictedIntermediate H F keep
    let A := quotientHex Λ '' projectedFootprintTriangleSupport
      (cylInterfaceBaseFootprintComponents H F B).1
    let D := quotientHex Λ '' projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ φ c}
    (∃ k : ℤ, σ (z.1, z.2, k) ≠ φ (z.1, z.2, k)) →
      ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce D).Connected ∧ (A ∩ D).Nonempty := by
  intro keep σ A D hchange
  let Y := auxiliaryRestrictedHistory X keep hS
  have hφ : IsGraphConfiguration φ := graphConfiguration_of_verticalAntitone _
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  have hσ : IsGraphConfiguration σ := by
    cases inner
    · exact (auxiliaryRestrictedIntermediate_hmsos X keep hS).1
    · exact isGraphConfiguration_of_antitone2_ends (auxiliaryRestrictedLower_orders X keep).2.2
        (auxiliaryRestrictedLower_verticalEnds X keep hS).2
  have hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight φ z := by
    intro he
    obtain ⟨k, hk⟩ := hchange
    exact hk ((hσ z k).trans (he ▸ hφ z k).symm)
  have hremoved : columnReferenceFace φ z ∈ orientedReferenceFaces φ \
      orientedReferenceFaces σ :=
    ⟨columnReferenceFace_mem _ hφ z,
      fun h => hne ((columnReferenceFace_mem_iff _ _ hσ z).mp h).symm⟩
  have hOld : columnReferenceFace φ z ∈ auxiliaryHistoryOldFaces Y := by
    have hr := auxiliaryHistory_removedFaces_subset_old Y
    cases inner
    · exact hr.1 hremoved
    · exact hr.2.1 hremoved
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hOld
  have hB := auxiliaryRestrictedBaseComponent_oldFootprint X keep hS C
  have he : (auxiliaryRestrictedBaseComponentEquiv X keep hS C).val = B :=
    (auxiliaryRestrictedBaseComponentEquiv X keep hS C).property
  rw [he] at hB
  exact auxiliaryGraphChangedColumnProjection_attached_of_graph φ hφ σ hσ z
    (cylInterfaceBaseFootprintComponents H F B).1 (hB ▸ hC) hchange

end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryIsolatedBlocks
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsAttachment
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryColumnOwner
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryThirdAttachment
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryProjectedChanges
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv

/-! # Attaching isolated changes to revised base footprints -/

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
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) (B : AuxiliaryLiftFirstBaseComponent X)

local notation "H" => X.history.lower
local notation "F" => X.history.verticalDefects
local notation "ρ" => auxiliaryReference S
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "Keep" => (fun D => D = B)
local notation "Y" => auxiliaryLiftFirstRestrictedHistory X Keep hS
local notation "A" => Prod.fst (cylLiftFirstInterfaceBaseFootprintComponents H F B)

private theorem anchor_of_object (a : CylLiftFirstInterfaceBaseObject (Y).history.lower (Y).history.verticalDefects)
    {f : OrientedReferenceFace} (hf : f ∈ cylLiftFirstInterfaceBaseAssignedFootprint (Y).history.lower
      (Y).history.verticalDefects a) : f ∈ A := by
  let G := cylLiftFirstInterfaceBaseOverlapGraph (Y).history.lower (Y).history.verticalDefects
  let C := G.connectedComponentMk a
  have hC := auxiliaryLiftFirstRestrictedBaseComponent_oldFootprint X Keep hS C
  have he : (auxiliaryLiftFirstRestrictedBaseComponentEquiv X Keep hS C).val = B :=
    (auxiliaryLiftFirstRestrictedBaseComponentEquiv X Keep hS C).property
  rw [he] at hC
  rw [← hC]
  exact Set.mem_iUnion₂.mpr ⟨a, (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mpr rfl, hf⟩

include hS in
/-- The projection of each isolated changed lower column attaches to the
base footprint exactly at a reference dot retained by a lift-first owner. -/
theorem auxiliaryLiftFirstIsolatedLowerColumn_connected (inner : Bool) (z : Square) :
    let σ := if inner then cylLiftFirstInterfaceRestrictedOutput H F Keep
      else cylLiftFirstInterfaceRestrictedIntermediate H F Keep
    let D := quotientHex Λ '' projectCubeSet {c | squareOfCube c = z ∧ σ c ≠ ρ c}
    (∃ k : ℤ, σ (z.1, z.2, k) ≠ ρ (z.1, z.2, k)) →
      ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce D).Connected ∧
        (quotientHex Λ '' projectedFootprintTriangleSupport A ∩ D).Nonempty := by
  intro σ D hchange
  have hρ : IsGraphConfiguration ρ := graphConfiguration_of_verticalAntitone _
    (auxiliaryReference_hasFiberEnds S 2 hS.ne') (auxiliaryReference_isMonotone S).2.2
  have hσ : IsGraphConfiguration σ := by
    cases inner
    · exact (Y).history.lower.intermediateHmsos.1
    · exact isGraphConfiguration_of_antitone2_ends (Y).history.lower.finalSos (Y).history.lower.finalPeriodic.2
  have hdot : columnReferenceFace ρ z ∈ A := by
    obtain ⟨k, hk⟩ := hchange
    have owner : ∃ d : CylHistoryDefect (Y).history.lower,
        cylHistoryDefectChangesColumn (Y).history.lower z d := by
      by_cases he : (Y).history.lower.intermediate (z.1, z.2, k) = ρ (z.1, z.2, k)
      · cases inner
        · exact (hk he).elim
        · have hc : (Y).history.lower.finalSurface (z.1, z.2, k) ≠
              (Y).history.lower.intermediate (z.1, z.2, k) := by rwa [he]
          rw [(Y).history.lower.finalIsPatch] at hc
          obtain ⟨d, hd, hv⟩ := cyl_patch_changed_spin_member _ (Y).history.lower.innerSeparated _ hc
          exact ⟨.inr ⟨d, hd⟩, k, hv⟩
      · rw [(Y).history.lower.intermediateIsPatch] at he
        obtain ⟨d, hd, hv⟩ := cyl_patch_changed_spin_member _ (Y).history.lower.outerSeparated _ he
        exact ⟨.inl ⟨d, hd⟩, k, hv⟩
    obtain ⟨d, hd⟩ := owner
    refine anchor_of_object X hS B
      (cylLiftFirstInterfaceLowerBaseObject (Y).history.lower (Y).history.verticalDefects d) ?_
    exact Set.mem_iUnion₂.mpr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl,
      cylLiftFirstHistoryDefectChangesColumn_face_mem (Y).history.lower hρ z d hd⟩
  exact auxiliaryGraphChangedColumnProjection_attached_of_graph ρ hρ σ hσ z A hdot hchange

include hS in
/-- The first-exit plaquette of an isolated third-step sign region either
lies on the same lifted reference collar or is incident to a lower change.
Thus its projected path attaches to the revised expansion input. -/
theorem auxiliaryLiftFirstIsolatedThirdStage_signReach_touches (c : Cube) :
    let I := cylLiftFirstInterfaceRestrictedInterface X.history Keep
    let σ := cylLiftFirstInterfaceRestrictedOutput H F Keep
    let W := quotientHex Λ '' (projectedFootprintTriangleSupport A ∪ projectCubeSet {x | σ x ≠ ρ x})
    I c ≠ σ c → ∃ x ∈ W,
      ∃ y ∈ interfaceThirdStageProjectedSignReach (n := S.n) (Θ₁ := S.Θ₁) (Θ₂ := S.Θ₂) I σ c,
        x = y ∨ (honeycombTorus S.n S.Θ₁ S.Θ₂).Adj x y := by
  classical
  intro I σ W hc
  obtain ⟨q, exit, hq, hstep, hsign, hagree⟩ := auxiliaryHistory_thirdStage_signExit Y c hc
  have hsignQ : I q = I c := by
    change Relation.ReflTransGen (fun u v => (I u = I c ∧ I u ≠ σ u) ∧
      (I v = I c ∧ I v ≠ σ v) ∧ TiltedIsing.StarAdj u v) c q at hq
    cases hq with
    | refl => rfl
    | tail _ h => exact h.2.1.1
  have hspin : σ q ≠ σ exit := by
    intro he
    exact (interfaceThirdStageSignReach_subset hc hq) (hsignQ.trans (hsign.symm.trans (hagree.trans he.symm)))
  have hchange := interfaceThirdStageSignReach_subset hc hq
  obtain ⟨b, hb, hb₀, hb₁, u, hu, v, hv, huv⟩ :=
    interfaceStarAdj_boundaryPlaquetteTouch hstep hspin
  have hvA : quotientHex Λ v ∈ W := by
    refine ⟨v, ?_, rfl⟩
    let f : OrientedReferenceFace := (b, σ b.1)
    by_cases hf : f ∈ orientedReferenceFaces ρ
    · left
      refine ⟨f, ?_, ?_⟩
      · have hpatch : combineCylAxisDefectFamily (auxiliaryPeriodMap S) 2 σ
            (Y).history.verticalDefects (Y).history.verticalSeparated q ≠ σ q :=
          (Y).history.interfaceIsPatch ▸ hchange
        obtain ⟨d, hd, hqd⟩ := cyl_patch_changed_spin_support
          (Y).history.verticalDefects (Y).history.verticalSeparated q hpatch
        let a : CylLiftFirstInterfaceBaseObject (Y).history.lower (Y).history.verticalDefects := .inr ⟨d, hd⟩
        have howner : f ∈ cylLiftFirstInterfaceBaseAssignedFootprint (Y).history.lower
            (Y).history.verticalDefects a := by
          let z := squareOfCube q
          have hz : z ∈ cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 d.support z :=
            ⟨hqd, .refl⟩
          have hsub : ({z} : Set Square) ⊆ cylLiftedSupportComponent (auxiliaryPeriodMap S) 2 d.support z :=
            fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ hz
          exact Set.mem_iUnion₂.mpr ⟨z, hqd, hf,
            nbhd2_mono_of_subset hsub hb₀, nbhd2_mono_of_subset hsub hb₁⟩
        exact anchor_of_object X hS B a howner
      · simpa [f, projectedPlaquetteTriangles] using hv
    · right
      by_cases hleft : σ b.1 = ρ b.1
      · have hright : σ (b.1 + TiltedIsing.unitVec b.2) ≠
            ρ (b.1 + TiltedIsing.unitVec b.2) := by
          intro he
          apply hf
          exact (orientedReferenceFaces_mem_congr σ ρ f hleft he).mp ⟨hb, rfl⟩
        refine ⟨b.1 + TiltedIsing.unitVec b.2, hright, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨(b.2, false), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩
      · refine ⟨b.1, hleft, ?_⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨(b.2, true), Finset.mem_univ _, by simpa [cubeBoundaryBond] using hv⟩
  refine ⟨quotientHex Λ v, hvA, quotientHex Λ u, ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨q, hq, u, hu, rfl⟩
  · rcases huv with he | hadj
    · exact Or.inl (congrArg (quotientHex Λ) he.symm)
    · exact Or.inr ((quotientHoneycomb_adj_iff Λ _ _).mpr
        ⟨v, u, rfl, rfl, honeycomb.adj_symm hadj⟩)

end TiltedIsing.Impl.Interface

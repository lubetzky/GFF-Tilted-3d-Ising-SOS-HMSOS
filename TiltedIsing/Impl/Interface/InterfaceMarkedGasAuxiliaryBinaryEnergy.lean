-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryChanges
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryIsolatedMarks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive

/-! # Additive excess under binary insertion of auxiliary histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "ref" => auxiliaryReference S
local notation "Pₛ" => auxiliaryPeriodMap S

private theorem auxiliaryFullChangedCube_mem_expandedFaces (Z : AuxiliaryInterfaceHistory S)
    (c : Cube) (hc : Z.history.interface c ≠ ref c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces ref)
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    cylOrientedFace Pₛ q ∈ auxiliaryHistoryExpandedFaces Z := by
  have hn : cylInterfaceRestrictedInterface Z.history (fun _ => True) c ≠ ref c := by
    rwa [auxiliaryRestrictedInterface_all Z]
  obtain ⟨B, _, hB⟩ := auxiliaryRestrictedInterface_changedCube_mem_footprint Z _ c hn hq hvq hvc
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, hB⟩

include h in
private theorem auxiliaryFullChangedCube_foreign_eq (c d : Cube) {v : HexVertex}
    (hc : v ∈ cubeProjectionTriangles c) (hd : v ∈ cubeProjectionTriangles d)
    (hX : X.history.interface c ≠ ref c) :
    Y.history.interface d = ref d := by
  by_contra hY
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  exact Finset.disjoint_left.mp h (auxiliaryFullChangedCube_mem_expandedFaces X c hX hq hvq hc)
    (auxiliaryFullChangedCube_mem_expandedFaces Y d hY hq hvq hd)

private theorem aux_bool_eq_of_ne_iff (a b r : Bool) (h : a ≠ r ↔ b ≠ r) :
    a = b := by
  cases a <;> cases b <;> cases r <;> simp_all

/-- At every bond the inserted interface records the union of the two changes in
disagreement, and a bond can be changed by at most one of the originals. -/
theorem auxiliaryUnion_bondChange (b : Bond) :
    let changeOn (σ : Cube → Bool) := ¬ (IsReferencePlaquette σ b ↔ IsReferencePlaquette ref b)
    (changeOn (auxiliaryUnionInterface X Y h hS) ↔
      changeOn X.history.interface ∨ changeOn Y.history.interface) ∧
      ¬ (changeOn X.history.interface ∧ changeOn Y.history.interface) := by
  let c := b.1
  let d := b.1 + TiltedIsing.unitVec b.2
  let v := (plaquetteEdge b.1 b.2).1
  obtain ⟨hc, hd⟩ := plaquette_firstTriangle_mem_both_endpoints b
  have test (A B Z : Cube → Bool) (r : Cube → Bool)
      (hZ : ∀ e, Z e ≠ r e ↔ A e ≠ r e ∨ B e ≠ r e)
      (hA : A c = r c ∧ A d = r d) :
      (¬ (Z c ≠ Z d ↔ r c ≠ r d) ↔
        ¬ (A c ≠ A d ↔ r c ≠ r d) ∨ ¬ (B c ≠ B d ↔ r c ≠ r d)) ∧
        ¬ (¬ (A c ≠ A d ↔ r c ≠ r d) ∧ ¬ (B c ≠ B d ↔ r c ≠ r d)) := by
    have hZc : Z c = B c := aux_bool_eq_of_ne_iff _ _ _ ((hZ c).trans (by simp [hA.1]))
    have hZd : Z d = B d := aux_bool_eq_of_ne_iff _ _ _ ((hZ d).trans (by simp [hA.2]))
    rw [hZc, hZd, hA.1, hA.2]
    simp
  change (¬ ((auxiliaryUnionInterface X Y h hS) c ≠ (auxiliaryUnionInterface X Y h hS) d ↔
        ref c ≠ ref d) ↔
      ¬ (X.history.interface c ≠ X.history.interface d ↔ ref c ≠ ref d) ∨
        ¬ (Y.history.interface c ≠ Y.history.interface d ↔ ref c ≠ ref d)) ∧
      ¬ (¬ (X.history.interface c ≠ X.history.interface d ↔ ref c ≠ ref d) ∧
        ¬ (Y.history.interface c ≠ Y.history.interface d ↔ ref c ≠ ref d))
  by_cases hx : X.history.interface c = ref c ∧ X.history.interface d = ref d
  · exact test _ _ _ _ (auxiliaryUnionInterface_change_iff X Y h hS) hx
  · have hy : Y.history.interface c = ref c ∧ Y.history.interface d = ref d := by
      by_cases he : X.history.interface c = ref c
      · have hxd : X.history.interface d ≠ ref d := fun hf => hx ⟨he, hf⟩
        exact ⟨auxiliaryFullChangedCube_foreign_eq X Y h d c hd hc hxd,
          auxiliaryFullChangedCube_foreign_eq X Y h d d hd hd hxd⟩
      · exact ⟨auxiliaryFullChangedCube_foreign_eq X Y h c c hc hc he,
          auxiliaryFullChangedCube_foreign_eq X Y h c d hc hd he⟩
    obtain ⟨h₁, h₂⟩ := test Y.history.interface X.history.interface
      (auxiliaryUnionInterface X Y h hS) ref
      (fun e => (auxiliaryUnionInterface_change_iff X Y h hS e).trans or_comm) hy
    exact ⟨h₁.trans or_comm, fun hh => h₂ hh.symm⟩

private theorem binaryEnergy_card_difference {A : Type} (X R : Finset A) :
    (X.card : ℝ) - R.card = (X \ R).card - (R \ X).card := by
  have hX : ((X \ R).card : ℝ) + (X ∩ R).card = X.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter X R
  have hR : ((R \ X).card : ℝ) + (X ∩ R).card = R.card := by
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter R X
  linarith

private theorem binaryContactChange_of_bondChange (A B C R : Prop)
    (h : (¬ (C ↔ R) ↔ ¬ (A ↔ R) ∨ ¬ (B ↔ R)) ∧ ¬ (¬ (A ↔ R) ∧ ¬ (B ↔ R))) :
    (C ∧ ¬ R ∨ R ∧ ¬ C ↔ (A ∧ ¬ R ∨ R ∧ ¬ A) ∨ (B ∧ ¬ R ∨ R ∧ ¬ B)) ∧
      ¬ ((A ∧ ¬ R ∨ R ∧ ¬ A) ∧ (B ∧ ¬ R ∨ R ∧ ¬ B)) := by
  tauto

/-- Binary insertion combines disjoint plaquette changes on the contact carrier. -/
theorem auxiliaryUnion_contactChange {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (A B : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (hab : Disjoint (auxiliaryHistoryExpandedFaces A) (auxiliaryHistoryExpandedFaces B))
    (hs : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) (p : U.family.Plaquette (some s)) :
    let R := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
    let P := interfacePerturbedContactFaces U s A.history.interface
    let Q := interfacePerturbedContactFaces U s B.history.interface
    let W := interfacePerturbedContactFaces U s (auxiliaryUnionHistory A B hab hs).history.interface
    (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R) := by
  let S := U.sectorEquiv s
  let φ := auxiliaryReference S
  let C := auxiliaryUnionHistory A B hab hs
  let R := interfacePerturbedContactFaces U s φ
  let P := interfacePerturbedContactFaces U s A.history.interface
  let Q := interfacePerturbedContactFaces U s B.history.interface
  let W := interfacePerturbedContactFaces U s C.history.interface
  let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p)
  have hap (σ : Cube → Bool) (hp : CylPeriodic (auxiliaryPeriodMap S) σ)
      (hf : (auxiliaryInterfacePlaquettes S σ).Finite) :
      p ∈ interfacePerturbedContactFaces U s σ ↔ IsReferencePlaquette σ b := by
    rw [auxiliaryContactFace_equiv_mem U s σ hf p,
      ← interfaceCylinderPlaquetteProjection_liftOne S (U.auxiliaryPlaquetteEquiv s p)]
    exact auxiliaryInterfacePlaquettes_mem_projection_iff hp b
  have hW : p ∈ W ↔ IsReferencePlaquette C.history.interface b :=
    hap _ C.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s C hs)
  have hP : p ∈ P ↔ IsReferencePlaquette A.history.interface b :=
    hap _ A.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s A hs)
  have hQ : p ∈ Q ↔ IsReferencePlaquette B.history.interface b :=
    hap _ B.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s B hs)
  have hR : p ∈ R ↔ IsReferencePlaquette φ b :=
    hap _ (auxiliaryReference_periodic S) (auxiliaryReference_plaquettes_finite S)
  change (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R)
  simp only [Finset.mem_symmDiff, hW, hP, hQ, hR]
  have hbond := auxiliaryUnion_bondChange A B hab hs b
  change (¬ (IsReferencePlaquette C.history.interface b ↔ IsReferencePlaquette φ b) ↔
      ¬ (IsReferencePlaquette A.history.interface b ↔ IsReferencePlaquette φ b) ∨
        ¬ (IsReferencePlaquette B.history.interface b ↔ IsReferencePlaquette φ b)) ∧
    ¬ (¬ (IsReferencePlaquette A.history.interface b ↔ IsReferencePlaquette φ b) ∧
      ¬ (IsReferencePlaquette B.history.interface b ↔ IsReferencePlaquette φ b)) at hbond
  exact binaryContactChange_of_bondChange _ _ _ _ hbond

private theorem binary_card_difference_add {A : Type} (W P Q R : Finset A)
    (hmem : ∀ p, (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R)) :
    (W.card : ℝ) - R.card = (P.card - R.card) + (Q.card - R.card) := by
  have hadd : W \ R = (P \ R) ∪ (Q \ R) := by
    ext p
    by_cases hr : p ∈ R
    · simp [hr]
    · simpa only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union,
        hr, not_false_eq_true, and_true, false_and, or_false] using (hmem p).1
  have hrem : R \ W = (R \ P) ∪ (R \ Q) := by
    ext p
    by_cases hr : p ∈ R
    · simpa only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union,
        hr, not_true_eq_false, and_false, true_and, false_or] using (hmem p).1
    · simp [hr]
  have hdadd : Disjoint (P \ R) (Q \ R) := by
    exact Finset.disjoint_left.mpr fun p hp hq => (hmem p).2
      ⟨Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hp)),
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hq))⟩
  have hdrem : Disjoint (R \ P) (R \ Q) := by
    exact Finset.disjoint_left.mpr fun p hp hq => (hmem p).2
      ⟨Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hp)),
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hq))⟩
  rw [binaryEnergy_card_difference W R, binaryEnergy_card_difference P R,
    binaryEnergy_card_difference Q R, hadd, hrem, Finset.card_union_of_disjoint hdadd,
    Finset.card_union_of_disjoint hdrem]
  push_cast
  ring

/-- Genuine disjoint insertion adds the Ising excess on the actual matching cylinder. -/
theorem auxiliaryUnionHistory_excess_add {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (A B : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (hab : Disjoint (auxiliaryHistoryExpandedFaces A) (auxiliaryHistoryExpandedFaces B))
    (hs : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) :
    (auxiliaryUnionHistory A B hab hs).history.excess = A.history.excess + B.history.excess := by
  let S := U.sectorEquiv s
  let C := auxiliaryUnionHistory A B hab hs
  let R := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let P := interfacePerturbedContactFaces U s A.history.interface
  let Q := interfacePerturbedContactFaces U s B.history.interface
  let W := interfacePerturbedContactFaces U s C.history.interface
  have hW := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s C hs)
  have hP := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s A hs)
  have hQ := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s B hs)
  have hR := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryReference_plaquettes_finite S)
  change W.card = _ at hW
  change P.card = _ at hP
  change Q.card = _ at hQ
  change R.card = _ at hR
  change (C.history.excess : ℝ) = A.history.excess + B.history.excess
  unfold CylCompleteHistory.excess
  rw [← hW, ← hP, ← hQ, ← hR]
  exact binary_card_difference_add W P Q R (auxiliaryUnion_contactChange U s A B hab hs)

end
end TiltedIsing.Impl.Interface

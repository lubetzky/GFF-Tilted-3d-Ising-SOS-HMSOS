-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorWitness
public import TiltedIsing.Impl.Interface.InterfaceWitnessExistence

/-! # Witness existence over an arbitrary periodic reference lift -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

local instance reanchoredWitnessExistTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance reanchoredWitnessExistVertexEq (n a b : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n a b)) := Classical.decEq _

/-- The periodic stack construction uses the matching of the given monotone
lift. The argument applies to the cover of any compatible low-cost family
with connected footprint in the periodic witness regime. -/
theorem interface_periodicWitness_exists_of_reference :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → 0 < β ∧ ∀ {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)), InterfaceAtomsCompatible B →
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        (↑(familyPattern B) :
          Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      interfaceHistoryBudget β * (∑ a ∈ B, interfaceProposedGroupEnergy a) < (familyPattern B).card →
      ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
        PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC interfaceCoverc
          (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
          (surfacePlaquetteImage φ.1) (familyTiles B) W
          (fun i : ↥(familyPieces B) => i.1) ∧
        interfaceHistoryBudget β ≤ W.card := by
  obtain ⟨hC, hc, hcover⟩ := interfaceCover_spec
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp (historyScales interfaceCoverC hC)
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨hβpos, -, -, -, -, hR, hL, hBd⟩ := hβ₀ β hβ
  refine ⟨hβpos, fun {n Θ₁ Θ₂} φ hφ B hcompat hconn hsys hlow => ?_⟩
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  have hMa : ∀ e ∈ surfacePlaquetteImage φ.1, F.matching.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [F, physicalFootprintReference] using F.matching_agreement
  -- the excess of the component is at least two
  have hBne : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [familyPattern, Sos.EnlargedGas.mixedFamilyPattern] at hlow
  have hEge : (2 : ℝ) ≤ ∑ a ∈ B, interfaceProposedGroupEnergy a := by
    obtain ⟨a, ha⟩ := hBne
    have h1 : interfaceProposedGroupEnergy a ≤ ∑ a ∈ B, interfaceProposedGroupEnergy a :=
      Finset.single_le_sum (f := fun a => interfaceProposedGroupEnergy a)
        (fun b _ => by linarith [interfaceProposedGroupEnergy_ge_two b]) ha
    linarith [interfaceProposedGroupEnergy_ge_two a]
  set E := ∑ a ∈ B, interfaceProposedGroupEnergy a with hE
  have hBdpos : 0 < interfaceHistoryBudget β := interfaceHistoryBudget_pos hβpos
  -- the cover data
  let P := familyPieces B
  let pieces : ↥P → StackCoverPiece := fun i => i.1
  have hT : (↑(familyTiles B) : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := familyTiles_subset_tiling B
  have hconn' : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (familyTiles B) : Set _)).Connected := by
    rw [periodicPatternSupport_familyTiles]
    exact hconn
  have hcov : familyTiles B = Finset.univ.biUnion
      (fun i : ↥P => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) := by
    ext t
    have key : t ∈ (↑(familyTiles B) : Set (PeriodicTile n Θ₁ Θ₂)) ↔
        ∃ p ∈ P, t ∈ projectedPieceTiles n Θ₁ Θ₂ p := by
      have := congrArg (fun S : Set (PeriodicTile n Θ₁ Θ₂) => t ∈ S) (familyPieces_tiles B)
      simpa [P] using this.symm
    rw [Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨p, hp, ht⟩ := key.mp (Finset.mem_coe.mpr h)
      exact ⟨⟨p, hp⟩, Finset.mem_univ _, ht⟩
    · rintro ⟨i, -, ht⟩
      exact Finset.mem_coe.mp (key.mpr ⟨i.1, i.2, ht⟩)
  have hcount : (Fintype.card ↥P : ℝ) ≤ 78 * E := by
    rw [Fintype.card_coe]; exact familyPieces_card_le B
  have hmult : ∀ q ∈ familyTiles B,
      ((Finset.univ.filter fun i : ↥P => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤
        78 := by
    intro q _
    have h1 : (P.filter fun p => q ∈ projectedPieceTiles n Θ₁ Θ₂ p).card ≤ 76 :=
      familyPieces_mult_le B hcompat q
    have h2 : (Finset.univ.filter fun i : ↥P => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card ≤
        (P.filter fun p => q ∈ projectedPieceTiles n Θ₁ Θ₂ p).card := by
      apply Finset.card_le_card_of_injOn (fun i : ↥P => i.1)
      · intro i hi
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2⟩)
      · intro i _ j _ hij
        exact Subtype.ext hij
    have : (Finset.univ.filter fun i : ↥P => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card ≤
        78 := by omega
    exact_mod_cast this
  have hrows : ∀ i J, pieces i = .inr J →
      (J.tiles : Set (HexVertex × HexVertex)) ⊆ surfacePlaquetteImage φ.1 :=
    fun i J hJ => (familyPieces_rows B i.2 hJ).1
  have hinj : ∀ i ∈ retainedRows pieces (historyLength β), ∀ J, pieces i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _) :=
    fun i _ J hJ => (familyPieces_rows B i.2 hJ).2
  have hmass : interfaceHistoryBudget β * E ≤ ((familyTiles B).card : ℝ) := by
    rw [familyTiles_card]; exact hlow.le
  have hE1 : (1 : ℝ) ≤ E := by linarith
  obtain ⟨W, hW⟩ := hcover n Θ₁ Θ₂ (historyRadius β) (historyLength β) (interfaceHistoryBudget β) E
    hR hL (hBd.trans (historyBudget_le_interfaceHistoryBudget β)) hE1 hsys
    ↥P (surfacePlaquetteImage φ.1) hmatch.2 F.matching hMa
    (familyTiles B) pieces hT hconn' hcov hcount hmult hrows hinj hmass
  refine ⟨W, hW, ?_⟩
  have hTW : familyTiles B ⊆ W := hW.contains
  have hcard : ((familyTiles B).card : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTW
  have : interfaceHistoryBudget β ≤ interfaceHistoryBudget β * E := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hE1 hBdpos.le
  have hlt : interfaceHistoryBudget β * E < ((familyTiles B).card : ℝ) := by
    rw [familyTiles_card]; exact hlow
  linarith

/-- The stack at the given lift supplies the six-class witness required by
the actual enlargement at that reference. -/
theorem interface_witnessAt_exists_of_reference :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (B : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)),
        InterfaceAtomsCompatible B →
        ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
          ((familyPattern B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
            Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        interfaceHistoryBudget β * (∑ a ∈ B, interfaceProposedGroupEnergy a) < (familyPattern B).card →
        ∃ W, InterfaceWitnessAtReference U β B W := by
  obtain ⟨β₀, hβ₀⟩ := interface_periodicWitness_exists_of_reference
  refine ⟨β₀, fun {C₀} U β hβ {n Θ₁ Θ₂} φ hφ B hcompat hconn hsys hlow => ?_⟩
  obtain ⟨hβpos, hex⟩ := hβ₀ β hβ
  obtain ⟨W, hW, hsize⟩ := hex φ hφ B hcompat hconn hsys hlow
  refine ⟨W, hlow, hW, ?_, hsize⟩
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  have hMa : ∀ e ∈ surfacePlaquetteImage φ.1, F.matching.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [F, physicalFootprintReference] using F.matching_agreement
  have hmem := RG.PeriodicStackWitnessConclusion.mem_markedWitnessFamily_atBudget hW hsize
    interfaceCover_spec.1.le hβpos.le hmatch.2 F.matching hMa
  exact markedWitnessFamilyAtBudget_mono (interfaceCoverC_le_witnessConstantOf U) hβpos.le (interfaceHistoryBudget_nonneg β) hmem

/-- Every enlargement contains the expanded pattern at its reference lift. -/
theorem interfaceWitnessEnlargementAtReference_cover
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) :
    familyPattern B ⊆ interfaceWitnessEnlargementAtReference U β B := by
  unfold interfaceWitnessEnlargementAtReference
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

/-- Whenever a witness exists, its carried faces give the additional faces
of the enlargement. The construction fixes the witness tile set. -/
theorem interfaceWitnessEnlargementAtReference_mem_iff_of_witness
    {C₀ : ℕ} {U : InterfacePerturbation C₀} {β : ℝ}
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)}
    {W : Finset (PeriodicTile n a b)} (hW : InterfaceWitnessAtReference U β B W)
    (q : InterfaceFaceOf n a b) :
    q ∈ interfaceWitnessEnlargementAtReference U β B ↔ q ∈ familyPattern B ∨
      (q ∈ interfacePositiveBudgetReferencePatch n a b φ ∧
        InterfaceFaceCarriedBy (periodicTilePattern n a b W) q) := by
  have hex : ∃ W, InterfaceWitnessAtReference U β B W := ⟨W, hW⟩
  have he : Classical.choose hex = W := Finset.coe_injective
    ((Classical.choose_spec hex).2.1.construction.trans hW.2.1.construction.symm)
  rw [interfaceWitnessEnlargementAtReference, dite_eq_left hex, he]
  simp only [Finset.mem_union, Finset.mem_filter]

end
end TiltedIsing.Impl.Interface

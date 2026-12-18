-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessDictionary
public import TiltedIsing.Impl.Interface.InterfaceCoverConstants
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.RG.MarkedWitnessFamily
public import TiltedIsing.Impl.Sos.SosWitnessTorus

/-! # The periodic stack enlargement of an expanded component (`prop:interface-mixed-envelopes`)

See the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; §4 [`sec:model-grassmann`].  The proof counts the pieces of the cover (at most `75E/2`, of multiplicity at most `3·25 = 75`) and concludes: "`prop:stack-witness,prop:periodic-witness` give the witness bounds."  Here the cover is the
three-stage row and dot cover `familyPieces B` of an expanded component `B` (`InterfaceFamilyCover`),
`C₀ = 78`, `m = E_B`, and the periodic witness proposition is `PeriodicWitnessCover` with the
absolute constants `interfaceCoverC`, `interfaceCoverc` of `InterfaceCoverConstants`.

`interface_periodicWitness_exists`: for `β` large (an absolute threshold), every low-cost expanded
component of pairwise compatible base components with connected footprint, on a torus of systole at
least `R/c`, has a periodic stack witness `W` (`PeriodicStackWitnessConclusion`, for the cover
`familyPieces B`) of size at least `interfaceHistoryBudget β`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

local instance witnessExistTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance witnessExistQuotientDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

section Dictionary

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ

/-- The triangle support of the tiles of the expanded pattern is the triangle support of the
pattern. -/
theorem periodicPatternSupport_familyTiles (B : Finset Atom) :
    (↑(periodicPatternSupport n Θ₁ Θ₂ (familyTiles B)) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      interfaceQuotientPatternTriangles
        (↑(familyPattern B) : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) := by
  ext v
  rw [Finset.mem_coe, mem_periodicPatternSupport_iff, mem_interfaceQuotientPatternTriangles_iff]
  constructor
  · rintro ⟨t, ht, hvt⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, hqs⟩ := s.2
    refine ⟨s.1, (Finset.mem_filter.mp hs).2, ?_⟩
    rw [tileMap_eq_faceTile (hφ := hφ) s hq hqs] at hvt
    have := (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mpr hvt
    rw [hqs] at this
    exact this
  · rintro ⟨f, hf, hvf⟩
    have hfref := familyPattern_subset B hf
    let s : SosStackCoverTile n Θ₁ Θ₂ φ := ⟨f, hfref⟩
    refine ⟨sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) s,
      Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩, ?_⟩
    obtain ⟨q, hq, hqs⟩ := s.2
    rw [tileMap_eq_faceTile (hφ := hφ) s hq hqs]
    have hvf' : v ∈ interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q).1 := by
      rw [hqs]; exact hvf
    exact (faceTriangles_iff_tileEdge (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q v).mp hvf'

end Dictionary

/-- **Existence of the periodic stack witness of an expanded component** (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; the enlargement of §4 [`sec:model-grassmann`]). For `β` above an absolute threshold, `β > 0` and
every low-cost expanded component `B` of compatible base components with connected footprint on a
torus with `historyRadius β ≤ c · systole`, there is a periodic witness `W ⊇ T_B` for the
three-stage cover of `B`, of size at least `interfaceHistoryBudget β`. -/
theorem interface_periodicWitness_exists :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → 0 < β ∧ ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (B : Finset (InterfaceAtomOf M)), InterfaceAtomsCompatible B →
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        (↑(interfaceExpandedComponentPattern M B) :
          Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      InterfaceExpandedComponentLowCost β M B →
      ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
        PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC interfaceCoverc
          (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
          (surfacePlaquetteImage (interfaceReferenceSurface M).1) (familyTiles B) W
          (fun i : ↥(familyPieces B) => i.1) ∧
        interfaceHistoryBudget β ≤ W.card := by
  obtain ⟨hC, hc, hcover⟩ := interfaceCover_spec
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp (historyScales interfaceCoverC hC)
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨hβpos, -, -, -, -, hR, hL, hBd⟩ := hβ₀ β hβ
  refine ⟨hβpos, fun {n Θ₁ Θ₂} M B hcompat hconn hsys hlow => ?_⟩
  let φ := interfaceReferenceSurface M
  have hφ : IsMonotoneSurface φ.1 := sosPhysicalImageReference_monotone M
  let F := physicalFootprintReference φ hφ
  have hmatch := monotoneSurface_isPerfectMatching F.spin F.monotone F.ends
  have hMa : ∀ e ∈ surfacePlaquetteImage φ.1, F.matching.val e.1 = edgeOrientation e.1 e.2 := by
    simpa [F, physicalFootprintReference] using F.matching_agreement
  -- the excess of the component is at least two
  have hlow' : interfaceHistoryBudget β * ∑ a ∈ B, interfaceProposedGroupEnergy a <
      ((familyPattern B).card : ℝ) := hlow
  have hBne : B.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [familyPattern, Sos.EnlargedGas.mixedFamilyPattern] at hlow'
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
    rw [familyTiles_card]; exact hlow'.le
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
    rw [familyTiles_card]; exact hlow'
  linarith

end
end TiltedIsing.Impl.Interface
end

/-!
## Statement — `interface_periodicWitness_exists`

Source: the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`] ("`prop:stack-witness,prop:periodic-witness` give the witness bounds") and §4 [`sec:model-grassmann`] ("Use the resulting three-class witness to enlarge `Q`").

```lean
theorem interface_periodicWitness_exists :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → 0 < β ∧ ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (B : Finset (InterfaceAtomOf M)), InterfaceAtomsCompatible B →
      (triangle footprint of the expanded pattern is connected) →
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      InterfaceExpandedComponentLowCost β M B →
      ∃ W, PeriodicStackWitnessConclusion n Θ₁ Θ₂ interfaceCoverC interfaceCoverc
        (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
        (surfacePlaquetteImage (interfaceReferenceSurface M).1) (familyTiles B) W
        (fun i : ↥(familyPieces B) => i.1) ∧ interfaceHistoryBudget β ≤ W.card
```

Quantifier order: the threshold `β₀` is absolute (independent of the perturbation, the torus and the
component); then `β`, the torus, the physical tiling `M`, the expanded component `B`. The witness is the
output of `PeriodicWitnessCover interfaceCoverC interfaceCoverc 78` for the cover `familyPieces B` with
`m = E_B` (the canonical cover, indexed by `↥(familyPieces B)`, so `W` is the deterministic periodic stack
enlargement `periodicStackEnlargement` of the cover: `PeriodicStackWitnessConclusion.construction`): it contains the tiles `T_B` of the expanded pattern, lies in the reference tiling, has a
connected triangle support, size at most `C R |T_B|`, six-class presentation, etc. Constants:
`interfaceCoverC`, `interfaceCoverc` are the absolute constants of `periodicWitness_of_cover 78`
(`InterfaceCoverConstants`). Premises: low cost (`|Q_B| > B E_B`, §4 [`sec:model-grassmann`]), compatibility of the base
components (`InterfaceAtomsCompatible`: holds for base components of one complete history), connected
footprint of the expanded pattern (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`], proved elsewhere for expanded components), and the
systole condition `R ≤ c · systole` of `prop:periodic-witness`. Axioms `[propext, Classical.choice,
Quot.sound]`.
-/

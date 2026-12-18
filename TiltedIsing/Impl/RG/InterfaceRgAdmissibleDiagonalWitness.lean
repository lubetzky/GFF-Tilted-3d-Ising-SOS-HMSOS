-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSmallTorus
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualComponent
import TiltedIsing.Impl.Interface.InterfaceMarkedGasCoverRows
import TiltedIsing.Impl.Interface.InterfaceMarkedGasRowTubeTransport

/-! # Witness enlargements in diagonally aligned reference windows -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical

noncomputable section

/-- The same diagonal translation aligns the windows of every subpattern. -/
theorem interfaceRgActualReference_faceWindow_alignment_subset
    {n Θ₁ Θ₂ : ℕ+} (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
    {P Q : Finset (PeriodicTile n Θ₁ Θ₂)} (hQP : Q ⊆ P) (K : ℤ)
    (hK : sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) P) :
    sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) Q =
      sosSmallLocality_faceWindow (interfaceReferenceSurface N) Q := by
  ext r
  constructor
  · rintro ⟨q, ⟨hq, ht⟩, rfl⟩
    have hw : sosLocalityFaceShift (K,K,K) q ∈
        sosSmallLocality_faceWindow (interfaceReferenceSurface N) P := by
      rw [← hK]
      exact ⟨q, ⟨hq, hQP ht⟩, rfl⟩
    exact ⟨hw.1, (sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K q).symm ▸ ht⟩
  · intro hr
    have hw : r ∈ sosSmallLocality_faceWindow (interfaceReferenceSurface N) P :=
      ⟨hr.1, hQP hr.2⟩
    rw [← hK] at hw
    obtain ⟨q, hq, rfl⟩ := hw
    exact ⟨q, ⟨hq.1, sosLocalityFacePeriodicTile_diagonalShift n Θ₁ Θ₂ K q ▸ hr.2⟩, rfl⟩

private theorem interfaceRgPatternTiles_subset_tiling
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (hM : P ∈ canonicalCompletionPatterns
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend) :
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage (interfaceReferenceSurface M).1 := by
  intro q hq
  exact canonicalMatchingTiles_subset_reference _
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1 (Finset.mem_coe.mp hq))

/-- At the witness scales the component transported in the actual gas has
the same enlargement, after shifting the reference faces by the window alignment. -/
theorem interfaceRgActualReference_componentEnlargement_of_alignment :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (t : ℝ)
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P ∈ canonicalCompletionPatterns
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (K : ℤ),
          sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow (interfaceReferenceSurface M) P =
            sosSmallLocality_faceWindow (interfaceReferenceSurface N) P →
        ∀ (g : (interfaceMarkedGasData U hn M β t).Config),
          (interfaceMarkedGasData U hn M β t).pattern g ⊆ interfaceRgPatternFaces M P →
        ∀ (B : InterfaceGasComp M), Sum.inl B ∈ g.support →
        ∃ (D : InterfaceGasComp N) (e : ↥B.1 ↪ InterfaceAtomOf N),
          D.1 = B.1.attach.map e ∧
          interfaceExpandedComponentPattern N D.1 =
            (interfaceExpandedComponentPattern M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
              ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)) ∧
          (∀ a : ↥B.1, interfaceProposedGroupFootprint (e a) =
              sosLocalityFaceShift (K,K,K) '' interfaceProposedGroupFootprint a.1 ∧
            interfaceProposedGroupEnergy (e a) = interfaceProposedGroupEnergy a.1 ∧
            InterfaceRgDiagonalAtomMatch K a.1 (e a)) ∧
          (∀ c : Cube,
            (interfaceGroupSurface ({D.1} : Finset (Finset (InterfaceAtomOf N)))).1 (c + (K,K,K)) ≠
                (interfaceReferenceSurface N).1 (c + (K,K,K)) ↔
              (interfaceGroupSurface ({B.1} : Finset (Finset (InterfaceAtomOf M)))).1 c ≠
                (interfaceReferenceSurface M).1 c) ∧
          interfaceWitnessEnlargement U β N D.1 =
            (interfaceWitnessEnlargement U β M B.1).image (fun q : InterfaceFaceOf n Θ₁ Θ₂ =>
              ((q.1.1 + QuotientAddGroup.mk (K,K,K), q.1.2), q.2)) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceWitnessAt_exists_iff_lowCost
  refine ⟨max β₀ 2, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t P hM hN hsys K hK g hg B hB
  obtain ⟨_, D, e, he, hDP, hcost, ha⟩ :=
    interfaceRgActualReference_shiftedAtom_of_alignment U hn M N β t P K hK g hg B hB
  refine ⟨D, e, he, hDP, fun a => ⟨(ha a).1, (ha a).2.1, (ha a).2.2.2.2.1⟩, ?_, ?_⟩
  · intro c
    rw [interfaceMarkedGas_componentSurface_disagreement N,
      interfaceMarkedGas_componentSurface_disagreement M]
    constructor
    · rintro ⟨d, hd, hc⟩
      rw [he] at hd
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hd
      exact ⟨a.val, a.property, (((ha a).2.2.2.2.1 c).2.2).mp hc⟩
    · rintro ⟨a, haB, hc⟩
      let i : ↥B.1 := ⟨a, haB⟩
      exact ⟨e i, he ▸ Finset.mem_map.mpr ⟨i, Finset.mem_attach _ _, rfl⟩,
        (((ha i).2.2.2.2.1 c).2.2).mpr hc⟩
  rcases hsys with hsys | hsmall
  swap
  · have noWitness (A : RootingVolumeTorusTiling n Θ₁ Θ₂) (C : InterfaceGasComp A) :
        ¬ ∃ W, InterfaceWitnessAt U β A C.1 W := by
      rintro ⟨W, hW⟩
      letI : Finite (DiagonalTorus n Θ₁ Θ₂) := diagonalTorusFinite n Θ₁ Θ₂
      letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
      have hcard : W.card ≤ Nat.card (PeriodicTile n Θ₁ Θ₂) := by
        simpa only [Nat.card_eq_fintype_card] using Finset.card_le_univ W
      have hcast : (W.card : ℝ) ≤ Nat.card (PeriodicTile n Θ₁ Θ₂) := by exact_mod_cast hcard
      exact (not_lt_of_ge (hW.2.2.2.trans hcast)) hsmall
    unfold interfaceWitnessEnlargement
    rw [dif_neg (noWitness N D), dif_neg (noWitness M B)]
    exact hDP
  have hconn (A : RootingVolumeTorusTiling n Θ₁ Θ₂) (C : InterfaceGasComp A) :
      ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
        (↑(interfaceExpandedComponentPattern A C.1) : Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected := by
    have hmem : C.1 ∈ interfacePerturbedExpandedComponents C.1 := by
      rw [C.2.2.2]
      exact Finset.mem_singleton_self _
    have h := interfaceExpandedComponentPattern_footprint_connected C.1 hmem
    rw [interfaceFaceFootprint_coe] at h
    exact h
  have hb := (le_max_left β₀ 2).trans hβ
  have hex := (hβ₀ U β hb M B.1 B.2.2.1 (hconn M B) hsys).trans
    (hcost.symm.trans (hβ₀ U β hb N D.1 D.2.2.1 (hconn N D) hsys).symm)
  by_cases hw : ∃ W, InterfaceWitnessAt U β M B.1 W
  swap
  · unfold interfaceWitnessEnlargement
    rw [dif_neg hw, dif_neg (fun h => hw (hex.mpr h))]
    exact hDP
  obtain ⟨W, hW⟩ := hw
  obtain ⟨V, hV⟩ := hex.mp ⟨W, hW⟩
  let φ := physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
  let ψ := physicalFootprintReference (interfaceReferenceSurface N) (sosPhysicalImageReference_monotone N)
  have hPφ := interfaceRgPatternTiles_subset_tiling M hM
  have hPψ := interfaceRgPatternTiles_subset_tiling N hN
  have hgp : faceSetTiles (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
      ((interfaceMarkedGasData U hn M β t).pattern g) ⊆ P := by
    have h := faceSetTiles_mono (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hg
    rwa [faceSetTiles_interfaceRgPatternFaces M P hPφ] at h
  have hBP := (interfaceMarkedGas_actualCover_subset_pattern U hn M β t g B hB).trans hgp
  have hWP : W ⊆ P := by
    rw [← faceSetTiles_enlargement_of_witness M U β B.1 hW]
    apply Finset.Subset.trans (faceSetTiles_mono _) hgp
    intro q hq
    simp only [GasData.pattern, Finset.mem_biUnion]
    exact ⟨Sum.inl B, hB, hq⟩
  have hQ : interfaceRgPatternFaces M (familyTiles B.1) = interfaceExpandedComponentPattern M B.1 := by
    rw [← faceSetTiles_familyPattern M]
    exact interfaceRgPatternFaces_faceSetTiles M _ (familyPattern_subset B.1)
  have hDN : interfaceRgPatternFaces N (familyTiles B.1) = interfaceExpandedComponentPattern N D.1 := by
    apply Finset.coe_injective
    rw [interfaceRgActualReference_decodedFaces_of_alignment M N _ K
      (interfaceRgActualReference_faceWindow_alignment_subset M N hBP K hK), hQ, hDP, Finset.coe_image]
  have htiles : familyTiles D.1 = familyTiles B.1 := by
    rw [← faceSetTiles_familyPattern N, ← hDN]
    exact faceSetTiles_interfaceRgPatternFaces N _ (fun _ ht => hPψ (hBP ht))
  have hL : 1 < historyLength β := by
    have hb' : 1 < β := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hβ)
    have hp : 1 < β ^ (1 / 10 : ℝ) := Real.one_lt_rpow hb' (by norm_num)
    have hc : (1 : ℕ) < ⌈β ^ (1 / 10 : ℝ)⌉₊ := Nat.lt_ceil.mpr (by simpa using hp)
    unfold historyLength
    exact_mod_cast hc
  have matchForward (J : StraightRow) (hJ : Sum.inr J ∈ familyPieces B.1)
      (hJlen : historyLength β ≤ (J.length : ℝ)) :
      ∃ R, Sum.inr R ∈ familyPieces D.1 ∧ historyLength β ≤ (R.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
    obtain ⟨a, haB, hJa⟩ := (familyPieces_row_mem_iff B.1 J).mp hJ
    let a' : ↥B.1 := ⟨a, haB⟩
    obtain ⟨R, hR, hRlen, hJR⟩ := ((ha a').2.2.2.2.2 _ hL).1 J hJa hJlen
    exact ⟨R, (familyPieces_row_mem_iff D.1 R).mpr
      ⟨e a', he ▸ Finset.mem_map.mpr ⟨a', Finset.mem_attach _ _, rfl⟩, hR⟩, hRlen, hJR⟩
  have matchReverse (R : StraightRow) (hR : Sum.inr R ∈ familyPieces D.1)
      (hRlen : historyLength β ≤ (R.length : ℝ)) :
      ∃ J, Sum.inr J ∈ familyPieces B.1 ∧ historyLength β ≤ (J.length : ℝ) ∧
        projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R) := by
    obtain ⟨d, hd, hRd⟩ := (familyPieces_row_mem_iff D.1 R).mp hR
    rw [he] at hd
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨J, hJ, hJlen, hJR⟩ := ((ha a).2.2.2.2.2 _ hL).2 R hRd hRlen
    exact ⟨J, (familyPieces_row_mem_iff B.1 J).mpr ⟨a.1, a.2, hJ⟩, hJlen, hJR⟩
  have tubeEq (J R : StraightRow) (hJ : Sum.inr J ∈ familyPieces B.1)
      (hR : Sum.inr R ∈ familyPieces D.1) (hJlen : historyLength β ≤ (J.length : ℝ))
      (hJR : projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J) = projectedPieceTiles n Θ₁ Θ₂ (Sum.inr R)) :
      projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) J (historyRadius β) =
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin) R (historyRadius β) := by
    have hJφ := (familyPieces_rows B.1 hJ rfl).1
    have hRψ := (familyPieces_rows D.1 hR rfl).1
    have hJP := (interfaceMarkedGas_actualCover_piece U hn M β t g B hB ⟨_, hJ⟩).1.trans hBP
    have hJψ := interfaceRow_tiles_subset_other_of_commonPattern φ ψ P hPψ J hJφ hJP
    have hTube := interfaceMarkedGas_actualRetainedRow_tube_subset_pattern U hn M β t g B hB W hW
      ⟨_, hJ⟩ J rfl hJlen
    exact interfaceProjectedTube_eq_of_commonPattern_and_rowTiles φ ψ P hPφ hPψ J R
      (historyRadius β) hJψ hRψ hJR (hTube.trans (fun _ ht => hgp ht))
  have hconstruction :
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (familyTiles B.1) (fun i : ↥(familyPieces B.1) => i.1) (historyLength β) (historyRadius β) =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin)
        (familyTiles D.1) (fun i : ↥(familyPieces D.1) => i.1) (historyLength β) (historyRadius β) := by
    rw [htiles]
    apply interfacePeriodicEnlargement_eq_of_rowObservables
    · rintro J ⟨i, hi⟩ hJlen
      have hJ : Sum.inr J ∈ familyPieces B.1 := hi ▸ i.property
      obtain ⟨R, hR, hRlen, hJR⟩ := matchForward J hJ hJlen
      exact ⟨R, ⟨⟨_, hR⟩, rfl⟩, hRlen, hJR, tubeEq J R hJ hR hJlen hJR⟩
    · rintro R ⟨i, hi⟩ hRlen
      have hR : Sum.inr R ∈ familyPieces D.1 := hi ▸ i.property
      obtain ⟨J, hJ, hJlen, hJR⟩ := matchReverse R hR hRlen
      exact ⟨J, ⟨⟨_, hJ⟩, rfl⟩, hJlen, hJR, tubeEq J R hJ hR hJlen hJR⟩
  have hWV : W = V := Finset.coe_injective
    (hW.2.1.construction.trans (hconstruction.trans hV.2.1.construction.symm))
  subst V
  have hdecode (A : RootingVolumeTorusTiling n Θ₁ Θ₂) (C : InterfaceGasComp A)
      (hh : InterfaceWitnessAt U β A C.1 W) :
      interfaceRgPatternFaces A W = interfaceWitnessEnlargement U β A C.1 := by
    rw [← faceSetTiles_enlargement_of_witness A U β C.1 hh]
    exact interfaceRgPatternFaces_faceSetTiles A _ (interfaceWitnessEnlargement_subset_reference U β A C.1)
  rw [← hdecode N D hV, ← hdecode M B hW]
  apply Finset.coe_injective
  rw [Finset.coe_image, interfaceRgActualReference_decodedFaces_of_alignment M N _ K
    (interfaceRgActualReference_faceWindow_alignment_subset M N hWP K hK)]

end
end TiltedIsing.Impl.RG

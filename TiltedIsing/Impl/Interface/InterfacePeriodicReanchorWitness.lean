-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicReanchorStack
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryCarriers

/-! # Full stack witness under diagonal reanchoring

The lifted face positions change, while the ambient tiling, projected stack,
six classes, and remainder stay the same on the diagonal torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Every clause of the periodic stack witness is invariant under
reanchoring. The witness tile set itself is the same on both sides. -/
theorem familyPeriodicStackWitness_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ)
    (C c L R D : ℝ) (W : Finset (PeriodicTile n a b)) :
    let ψ := sosMixedLiftTranslateReference K φ
    let B' := B.image (fun z => z.diagonalTranslate K)
    PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage ψ.1)
      (familyTiles B') W (fun p : ↥(familyPieces B') => p.1) ↔
    PeriodicStackWitnessConclusion n a b C c R L D (surfacePlaquetteImage φ.1)
      (familyTiles B) W (fun p : ↥(familyPieces B) => p.1) := by
  intro ψ B'
  have hφψ : surfacePlaquetteImage ψ.1 = surfacePlaquetteImage φ.1 :=
    sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
  have hT : familyTiles B' = familyTiles B := familyTiles_diagonalTranslate B K
  obtain ⟨hrem, hclass, hstack⟩ := familyPeriodicStackParts_diagonalTranslate B K L R
  change periodicRowRemainder n a b (familyTiles B') (fun p : ↥(familyPieces B') => p.1) L =
    periodicRowRemainder n a b (familyTiles B) (fun p : ↥(familyPieces B) => p.1) L at hrem
  change ∀ r, projectedTubeClassTiles n a b (surfacePlaquetteImage ψ.1)
        (retainedRow (fun p : ↥(familyPieces B') => p.1) L) r R =
      projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1)
        (retainedRow (fun p : ↥(familyPieces B) => p.1) L) r R at hclass
  constructor
  · intro h
    refine ⟨h.construction.trans hstack, ?_, ?_, h.connected, ?_, ?_, ?_, ?_,
      h.fatness, ?_, ?_⟩
    · simpa only [hT] using h.contains
    · simpa only [hφψ] using h.in_tiling
    · simpa only [hT] using h.diameter
    · simpa only [hT] using h.size
    · have hr := h.remainder_size
      rw [hrem, hT] at hr
      exact hr
    · simpa only [hclass, hT] using h.exceptional_counts
    · intro root hroot
      obtain ⟨p, hp, htil, hrest, hcls⟩ := h.classes root hroot
      refine ⟨p, hp, htil.trans hφψ, hrest.trans (congrArg (periodicTilePattern n a b) hrem), ?_⟩
      intro i
      exact (hcls i).trans (congrArg (periodicTilePattern n a b) (hclass _))
    · simpa only [hT] using h.area_diameter
  · intro h
    refine ⟨h.construction.trans hstack.symm, ?_, ?_, h.connected, ?_, ?_, ?_, ?_,
      h.fatness, ?_, ?_⟩
    · simpa only [hT] using h.contains
    · simpa only [hφψ] using h.in_tiling
    · simpa only [hT] using h.diameter
    · simpa only [hT] using h.size
    · rw [hrem, hT]
      exact h.remainder_size
    · simpa only [hclass, hT] using h.exceptional_counts
    · intro root hroot
      obtain ⟨p, hp, htil, hrest, hcls⟩ := h.classes root hroot
      refine ⟨p, hp, htil.trans hφψ.symm,
        hrest.trans (congrArg (periodicTilePattern n a b) hrem.symm), ?_⟩
      intro i
      exact (hcls i).trans (congrArg (periodicTilePattern n a b) (hclass _).symm)
    · simpa only [hT] using h.area_diameter

/-- The physical face-orbit equivalence induced by diagonal reanchoring
keeps the oriented normal and translates the base cube orbit. -/
def interfaceDiagonalFaceEquiv (n a b : ℕ+) (K : ℤ) :
    InterfaceFaceOf n a b ≃ InterfaceFaceOf n a b :=
  Equiv.prodCongr
    (Equiv.prodCongr (Equiv.addRight (QuotientAddGroup.mk (sosMixedLiftTranslation K)))
      (Equiv.refl _)) (Equiv.refl _)

/-- Reanchoring commutes with taking the physical face orbit. -/
theorem interfaceDiagonalFaceEquiv_quotient (n a b : ℕ+) (K : ℤ) (q : OrientedReferenceFace) :
    interfaceDiagonalFaceEquiv n a b K
      (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) (sosMixedTranslateOrientedFace K q) := by
  let π := QuotientAddGroup.mk' (quotientPhysicalPeriods (tiltedTorusQuotientCarrier n a b))
  apply Prod.ext
  · apply Prod.ext
    · change π q.1.1 + π (sosMixedLiftTranslation K) = π (q.1.1 + sosMixedLiftTranslation K)
      exact (map_add π _ _).symm
    · rfl
  · rfl

/-- Reanchoring leaves both projected triangles of a face orbit fixed. -/
theorem interfaceDiagonalFaceEquiv_triangles (n a b : ℕ+) (K : ℤ) (q : InterfaceFaceOf n a b) :
    interfaceQuotientPlaquetteTriangles (interfaceDiagonalFaceEquiv n a b K q).1 =
      interfaceQuotientPlaquetteTriangles q.1 := by
  rcases q with ⟨⟨x, j⟩, side⟩
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  change interfaceQuotientPlaquetteTriangles
      (interfaceDiagonalFaceEquiv n a b K
        (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ((c, j), side))).1 = _
  rw [interfaceDiagonalFaceEquiv_quotient]
  change interfaceQuotientPlaquetteTriangles
    (QuotientAddGroup.mk (c + sosMixedLiftTranslation K), j) =
    interfaceQuotientPlaquetteTriangles (QuotientAddGroup.mk c, j)
  rw [interfaceQuotientPlaquetteTriangles_mk (c + sosMixedLiftTranslation K, j),
    interfaceQuotientPlaquetteTriangles_mk (c, j)]
  unfold quotientPlaquetteTriangles
  rw [sosMixedLiftTranslate_plaquetteEdge K c j]

/-- The actual reference faces carried by a witness tile set translate
in the physical quotient along with the reference. -/
theorem interfaceWitnessCarriedFaces_diagonalTranslate
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (K : ℤ)
    (W : Finset (PeriodicTile n a b)) :
    ((interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ)).filter
      (InterfaceFaceCarriedBy (periodicTilePattern n a b W))) =
    ((interfacePositiveBudgetReferencePatch n a b φ).filter
      (InterfaceFaceCarriedBy (periodicTilePattern n a b W))).map
        (interfaceDiagonalFaceEquiv n a b K).toEmbedding := by
  let e := interfaceDiagonalFaceEquiv n a b K
  let carry := InterfaceFaceCarriedBy (periodicTilePattern n a b W)
  have hcarry (q : InterfaceFaceOf n a b) : carry (e q) ↔ carry q := by
    change (∃ t ∈ periodicTilePattern n a b W, ∀ v ∈ t,
      v ∈ interfaceQuotientPlaquetteTriangles (e q).1) ↔ _
    rw [interfaceDiagonalFaceEquiv_triangles]
    rfl
  have hreference :
      (interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ) : Set _) =
        e '' (interfacePositiveBudgetReferencePatch n a b φ : Set _) := by
    simp only [interfacePositiveBudgetReferencePatch_coe, interfaceQuotientFaces]
    change _ '' orientedReferenceFaces (sosMixedLiftTranslateConfiguration K φ.1) = _
    rw [← sosMixedLiftTranslate_orientedReferenceFaces, Set.image_image, Set.image_image]
    apply congrArg (fun f => f '' orientedReferenceFaces φ.1)
    funext q
    exact (interfaceDiagonalFaceEquiv_quotient n a b K q).symm
  ext q
  simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro ⟨hq, hc⟩
    obtain ⟨p, hp, rfl⟩ := hreference ▸ (show q ∈
      (interfacePositiveBudgetReferencePatch n a b (sosMixedLiftTranslateReference K φ) : Set _)
      from hq)
    exact ⟨p, ⟨hp, (hcarry p).mp hc⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
    refine ⟨?_, (hcarry p).mpr hc⟩
    change e p ∈ (interfacePositiveBudgetReferencePatch n a b
      (sosMixedLiftTranslateReference K φ) : Set _)
    rw [hreference]
    exact ⟨p, hp, rfl⟩

/-- Reanchoring maps every face orbit of the expanded atom pattern. -/
theorem interfacePerturbedExpandedPattern_diagonalTranslate
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    interfacePerturbedExpandedPattern (z.diagonalTranslate K) =
      (interfacePerturbedExpandedPattern z).map (interfaceDiagonalFaceEquiv n a b K).toEmbedding := by
  apply Finset.coe_injective
  rw [Finset.coe_map, interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset,
    interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset,
    interfaceExpandedFootprint_diagonalTranslate, Set.image_image, Set.image_image]
  apply congrArg (fun f => f '' interfaceExpandedFootprint z.history z.component)
  funext q
  exact (interfaceDiagonalFaceEquiv_quotient n a b K q).symm

private theorem reanchorFamilyPattern
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) :
    familyPattern (B.image (fun z => z.diagonalTranslate K)) =
      (familyPattern B).map (interfaceDiagonalFaceEquiv n a b K).toEmbedding := by
  ext q
  change q ∈ (B.image (fun z => z.diagonalTranslate K)).biUnion interfacePerturbedExpandedPattern ↔
    q ∈ (B.biUnion interfacePerturbedExpandedPattern).map (interfaceDiagonalFaceEquiv n a b K).toEmbedding
  simp only [Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨z', hz', hq⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    rw [interfacePerturbedExpandedPattern_diagonalTranslate] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨p, ⟨z, hz, hp⟩, rfl⟩
  · rintro ⟨p, ⟨z, hz, hp⟩, rfl⟩
    refine ⟨z.diagonalTranslate K, Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩
    rw [interfacePerturbedExpandedPattern_diagonalTranslate]
    exact Finset.mem_map.mpr ⟨p, hp, rfl⟩

private theorem reanchorAtomEnergy
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (z : @InterfaceProposedGroupHistory n a b φ hφ) (K : ℤ) :
    interfaceProposedGroupEnergy (z.diagonalTranslate K) = interfaceProposedGroupEnergy z := by
  rw [interfaceBudgetGroupEnergy_eq_historyExcess, interfaceBudgetGroupEnergy_eq_historyExcess]
  obtain ⟨M, hM, _⟩ := z.history.interfaceAdmissible
  obtain ⟨N, hN⟩ := φ.2
  change (TiltedIsing.isingEnergy n (sosMixedLiftTranslateConfiguration K z.history.interface) : ℝ) -
      TiltedIsing.isingEnergy n (sosMixedLiftTranslateConfiguration K φ.1) = z.history.excess
  rw [sosMixedLiftTranslate_isingEnergy M _ hM K, sosMixedLiftTranslate_isingEnergy N _ hN K]
  rfl

/-- The physical witness test written over an arbitrary monotone periodic
lift. The volume-selected case gives the existing witness predicate. -/
def InterfaceWitnessAtReference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (W : Finset (PeriodicTile n a b)) : Prop :=
  interfaceHistoryBudget β * (∑ z ∈ B, interfaceProposedGroupEnergy z) < (familyPattern B).card ∧
    PeriodicStackWitnessConclusion n a b interfaceCoverC interfaceCoverc
      (historyRadius β) (historyLength β) (interfaceHistoryBudget β)
      (surfacePlaquetteImage φ.1) (familyTiles B) W (fun i : ↥(familyPieces B) => i.1) ∧
    periodicTilePattern n a b W ∈ interfaceSixClassFamily U β n a b ∧ interfaceHistoryBudget β ≤ W.card

/-- The witness enlargement over a reanchored periodic reference uses the
same deterministic construction as the volume-selected reference. -/
def interfaceWitnessEnlargementAtReference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) : Finset (InterfaceFaceOf n a b) :=
  if h : ∃ W, InterfaceWitnessAtReference U β B W then
    familyPattern B ∪ (interfacePositiveBudgetReferencePatch n a b φ).filter
      (InterfaceFaceCarriedBy (periodicTilePattern n a b (Classical.choose h)))
  else familyPattern B

/-- At the volume-selected lift this is the actual enlargement. -/
theorem interfaceWitnessEnlargementAtReference_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) (B : Finset (InterfaceAtomOf M)) :
    interfaceWitnessEnlargementAtReference U β B = interfaceWitnessEnlargement U β M B :=
  rfl

/-- The same actual witness tiles satisfy the witness test in either lift. -/
theorem interfaceWitnessAtReference_diagonalTranslate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) (W : Finset (PeriodicTile n a b)) :
    InterfaceWitnessAtReference U β (B.image (fun z => z.diagonalTranslate K)) W ↔
      InterfaceWitnessAtReference U β B W := by
  have hE : (∑ z ∈ B.image (fun z => z.diagonalTranslate K), interfaceProposedGroupEnergy z) =
      ∑ z ∈ B, interfaceProposedGroupEnergy z := by
    rw [Finset.sum_image (fun x _ y _ h => InterfaceProposedGroupHistory.diagonalTranslate_injective K h)]
    exact Finset.sum_congr rfl (fun z _ => reanchorAtomEnergy z K)
  have hC := congrArg Finset.card (reanchorFamilyPattern B K)
  rw [Finset.card_map] at hC
  unfold InterfaceWitnessAtReference
  rw [hE, hC]
  exact and_congr_right (fun _ => and_congr
    (familyPeriodicStackWitness_diagonalTranslate B K interfaceCoverC interfaceCoverc
      (historyLength β) (historyRadius β) (interfaceHistoryBudget β) W) Iff.rfl)

/-- Reanchoring transports the actual witness enlargement, including its
low-cost decision and the carried quotient faces. -/
theorem interfaceWitnessEnlargementAtReference_diagonalTranslate
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)) (K : ℤ) :
    interfaceWitnessEnlargementAtReference U β (B.image (fun z => z.diagonalTranslate K)) =
      (interfaceWitnessEnlargementAtReference U β B).map (interfaceDiagonalFaceEquiv n a b K).toEmbedding := by
  let B' := B.image (fun z => z.diagonalTranslate K)
  have hiff (W : Finset (PeriodicTile n a b)) :
      InterfaceWitnessAtReference U β B' W ↔ InterfaceWitnessAtReference U β B W :=
    interfaceWitnessAtReference_diagonalTranslate U β B K W
  have he : (∃ W, InterfaceWitnessAtReference U β B' W) ↔
      ∃ W, InterfaceWitnessAtReference U β B W := exists_congr hiff
  change interfaceWitnessEnlargementAtReference U β B' = _
  unfold interfaceWitnessEnlargementAtReference
  by_cases h : ∃ W, InterfaceWitnessAtReference U β B W
  · have h' := he.mpr h
    rw [dite_eq_left h', dite_eq_left h]
    have hw : Classical.choose h' = Classical.choose h := by
      apply Finset.coe_injective
      exact ((hiff _).mp (Classical.choose_spec h')).2.1.construction.trans
        (Classical.choose_spec h).2.1.construction.symm
    rw [hw, reanchorFamilyPattern, interfaceWitnessCarriedFaces_diagonalTranslate, Finset.map_union]
  · rw [dite_eq_right (fun ht => h (he.mp ht)), dite_eq_right h]
    exact reanchorFamilyPattern B K

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusEnlargedAtomTranslation
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceAgreement

/-! # Translation of the reference-only coefficient in a frozen sector -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ))

local notation "Λ" => diagonalLattice n a b

private theorem isGroup_embDomain_iff {A B : Type*} (j : A ↪ B)
    (relA : A → A → Prop) (relB : B → B → Prop)
    (hrel : ∀ a b, relB (j a) (j b) ↔ relA a b) (g : A →₀ ℕ) :
    IsGroup relB (g.embDomain j) ↔ IsGroup relA g := by
  have hsup (a : A) : j a ∈ (g.embDomain j).support ↔ a ∈ g.support := by
    simp only [Finsupp.mem_support_iff, Finsupp.embDomain_apply_self]
  have hmem (b : B) (hb : b ∈ (g.embDomain j).support) : ∃ a ∈ g.support, j a = b := by
    rw [Finsupp.support_embDomain] at hb
    exact Finset.mem_map.mp hb
  have hzero : g.embDomain j ≠ 0 ↔ g ≠ 0 := not_congr Finsupp.embDomain_eq_zero
  constructor
  · intro h
    refine ⟨hzero.mp h.1, ?_⟩
    intro a ha b hb
    letI : Nonempty A := ⟨a⟩
    let p := Function.invFun j
    have hp : Function.LeftInverse p j := Function.leftInverse_invFun j.injective
    have hstep (r s : B) (hrs : SuppRel relB (g.embDomain j) r s) :
        SuppRel relA g (p r) (p s) := by
      obtain ⟨x, hx, rfl⟩ := hmem r hrs.1
      obtain ⟨y, hy, rfl⟩ := hmem s hrs.2.1
      rw [hp x, hp y]
      exact ⟨hx, hy, (hrel x y).mp hrs.2.2⟩
    have hr := (h.2 (j a) ((hsup a).mpr ha) (j b) ((hsup b).mpr hb)).lift p hstep
    change Relation.ReflTransGen (SuppRel relA g) (p (j a)) (p (j b)) at hr
    rwa [hp a, hp b] at hr
  · intro h
    refine ⟨hzero.mpr h.1, ?_⟩
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := hmem a ha
    obtain ⟨s, hs, rfl⟩ := hmem b hb
    have hstep (x y : A) (hxy : SuppRel relA g x y) :
        SuppRel relB (g.embDomain j) (j x) (j y) := by
      obtain ⟨hx, hy, hxy⟩ := hxy
      exact ⟨(hsup x).mpr hx, (hsup y).mpr hy, (hrel x y).mpr hxy⟩
    exact (h.2 r hr s hs).lift j hstep

private theorem markTiles_subtype_image {α β : Type*} [DecidableEq α]
    (I : Finset α) (A : Finset ↥I) (p : ↥I ↪ β) :
    ((A.image Subtype.val).subtype (· ∈ I)).map p = A.map p := by
  congr 1
  ext x
  simp only [Finset.mem_subtype, Finset.mem_image, Subtype.val_inj]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

private theorem referenceWindowCoordinates_map
    (M : HoneycombTorusMatching Λ) (P : Finset (PeriodicTile n a b)) :
    let X := interfaceMatchingSectorOf n a b hn M
    (referenceWindowCoordinates U hn M).symm P =
      P.map (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply X).symm).toEmbedding := by
  intro X
  let F (S : InterfaceMatchingSector) := Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)
  have map (Y : InterfaceMatchingSector) (h : X = Y) :
      cast (congrArg F h) P = P.map (auxiliaryLiftFirstReferenceTileRebase h).toEmbedding := by
    subst Y
    exact Finset.map_refl.symm
  exact map _ (U.sectorEquiv.apply_symm_apply X).symm

/-- The frozen reference coefficient is translation covariant. The reindexing
preserves each mark incidence, its multiplicity, and its activity share. -/
theorem auxiliaryLiftFirst_referenceCoefficientOnTorus_translate
    (v : HexCoord) (M : HoneycombTorusMatching Λ) (t : ℝ) (W : Finset (PeriodicTile n a b)) :
    auxiliaryReferenceCoefficientOnTorus U hn (auxiliaryLiftFirstTranslateTorusMatching v M) t
        (canonicalPatternTranslation v W) = auxiliaryReferenceCoefficientOnTorus U hn M t W := by
  let N := auxiliaryLiftFirstTranslateTorusMatching v M
  let X := interfaceMatchingSectorOf n a b hn M
  let Y := interfaceMatchingSectorOf n a b hn N
  let s := U.sectorEquiv.symm X
  let s' := U.sectorEquiv.symm Y
  let px := auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply X)
  let py := auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply Y)
  let e := canonicalTileTranslation n a b v
  obtain ⟨u, hu, href, hp, E, hE⟩ := auxiliaryLiftFirst_torusAmbientMarks_translate U hn v M
  have hmark (m : AuxiliaryReferenceMark U s) :
      (auxiliaryReferenceMarkTiles U s' (E m)).map py.toEmbedding =
        ((auxiliaryReferenceMarkTiles U s m).map px.toEmbedding).map e.toEmbedding := by
    have h := auxiliaryLiftFirst_referenceTiles_translate_of_contactImage U hn v M u hu href hp
      (auxiliaryReferenceMarkFootprint U s m) (auxiliaryReferenceMarkFootprint U s' (E m)) (hE m).1
    let I := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
    let J := interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s'))
    let I₀ := interfaceContactClosurePattern U (some s) I m.1
    let J₀ := interfaceContactClosurePattern U (some s') J (E m).1
    change ((J₀.image Subtype.val).subtype (· ∈ J)).map
      ((auxiliaryContactReferenceTile U s').trans py.toEmbedding) =
        (((I₀.image Subtype.val).subtype (· ∈ I)).map
          ((auxiliaryContactReferenceTile U s).trans px.toEmbedding)).map e.toEmbedding at h
    rw [markTiles_subtype_image, markTiles_subtype_image] at h
    change (J₀.map (auxiliaryContactReferenceTile U s')).map py.toEmbedding =
      ((I₀.map (auxiliaryContactReferenceTile U s)).map px.toEmbedding).map e.toEmbedding
    simpa only [Finset.map_map] using h
  have hov (m k : AuxiliaryReferenceMark U s) :
      AuxiliaryReferenceMarkOverlap U s' (E m) (E k) ↔ AuxiliaryReferenceMarkOverlap U s m k := by
    unfold AuxiliaryReferenceMarkOverlap
    rw [(hE m).1, (hE k).1, Finset.disjoint_map]
  let B := (Finsupp.domCongr (M := ℕ) E).toEquiv
  have hB (g : AuxiliaryReferenceMark U s →₀ ℕ) : B g = g.embDomain E.toEmbedding := by
    change g.equivMapDomain E = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
    rfl
  have hgroup (g : AuxiliaryReferenceMark U s →₀ ℕ) :
      IsGroup (AuxiliaryReferenceMarkOverlap U s') (B g) ↔ IsGroup (AuxiliaryReferenceMarkOverlap U s) g := by
    rw [hB]
    exact isGroup_embDomain_iff E.toEmbedding _ _ hov g
  have htiles (g : AuxiliaryReferenceMark U s →₀ ℕ) :
      (auxiliaryReferenceGasTiles U s' (B g)).map py.toEmbedding =
        ((auxiliaryReferenceGasTiles U s g).map px.toEmbedding).map e.toEmbedding := by
    rw [hB]
    simp only [auxiliaryReferenceGasTiles, Finsupp.support_embDomain]
    apply Finset.ext
    intro z
    constructor
    · intro hz
      obtain ⟨b, hb₀, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨m', hm', hb⟩ := Finset.mem_biUnion.mp hb₀
      obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hm'
      have hz : py b ∈ ((auxiliaryReferenceMarkTiles U s m).map px.toEmbedding).map e.toEmbedding :=
        hmark m ▸ Finset.mem_map_of_mem _ hb
      obtain ⟨c, hc, he⟩ := Finset.mem_map.mp hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
      exact Finset.mem_map.mpr ⟨px d, Finset.mem_map.mpr
        ⟨d, Finset.mem_biUnion.mpr ⟨m, hm, hd⟩, rfl⟩, he⟩
    · intro hz
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨d, hd₀, rfl⟩ := Finset.mem_map.mp hc
      obtain ⟨m, hm, hd⟩ := Finset.mem_biUnion.mp hd₀
      have hz : e (px d) ∈ (auxiliaryReferenceMarkTiles U s' (E m)).map py.toEmbedding :=
        (hmark m).symm ▸ Finset.mem_map_of_mem _ (Finset.mem_map_of_mem _ hd)
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hz
      exact Finset.mem_map.mpr ⟨b, Finset.mem_biUnion.mpr
        ⟨E m, Finset.mem_map_of_mem _ hm, hb⟩, he⟩
  have mapInv {S T : InterfaceMatchingSector} (h : S = T)
      (V : Finset (PeriodicTile T.n T.Θ₁ T.Θ₂)) :
      (V.map (auxiliaryLiftFirstReferenceTileRebase h.symm).toEmbedding).map
        (auxiliaryLiftFirstReferenceTileRebase h).toEmbedding = V := by
    subst T
    change (V.map (Function.Embedding.refl _)).map (Function.Embedding.refl _) = V
    rw [Finset.map_refl, Finset.map_refl]
  let W' := canonicalPatternTranslation v W
  have hx : ((referenceWindowCoordinates U hn M).symm W).map px.toEmbedding = W := by
    rw [referenceWindowCoordinates_map]
    exact mapInv (U.sectorEquiv.apply_symm_apply _) _
  have hy : ((referenceWindowCoordinates U hn N).symm W').map py.toEmbedding = W' := by
    rw [referenceWindowCoordinates_map]
    exact mapInv (U.sectorEquiv.apply_symm_apply _) _
  let Q (g : AuxiliaryReferenceMark U s →₀ ℕ) :=
    IsGroup (AuxiliaryReferenceMarkOverlap U s) g ∧
      auxiliaryReferenceGasTiles U s g = (referenceWindowCoordinates U hn M).symm W
  let Q' (g : AuxiliaryReferenceMark U s' →₀ ℕ) :=
    IsGroup (AuxiliaryReferenceMarkOverlap U s') g ∧
      auxiliaryReferenceGasTiles U s' g = (referenceWindowCoordinates U hn N).symm W'
  let A : {g // Q g} ≃ {g // Q' g} := B.subtypeEquiv (fun g => by
    change (_ ∧ auxiliaryReferenceGasTiles U s g = _) ↔ (_ ∧ auxiliaryReferenceGasTiles U s' (B g) = _)
    refine and_congr (hgroup g).symm ?_
    rw [← (Finset.map_injective py.toEmbedding).eq_iff, htiles, hy,
      ← (Finset.map_injective px.toEmbedding).eq_iff, hx]
    exact (Finset.map_injective e.toEmbedding).eq_iff.symm)
  let Z : {g : {g : AuxiliaryReferenceMark U s →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s) g} //
        auxiliaryReferenceGasTiles U s g.val = (referenceWindowCoordinates U hn M).symm W} ≃
      {g : {g : AuxiliaryReferenceMark U s' →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s') g} //
        auxiliaryReferenceGasTiles U s' g.val = (referenceWindowCoordinates U hn N).symm W'} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
      (A.trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm)
  rw [auxiliaryReferenceCoefficientOnTorus, auxiliaryReferenceTileCoefficient_eq_groupSum,
    auxiliaryReferenceCoefficientOnTorus, auxiliaryReferenceTileCoefficient_eq_groupSum, ← Z.tsum_eq]
  apply tsum_congr
  intro g
  change auxiliaryReferenceConfigWeight U s' t (Finsupp.equivMapDomain E g.val.val) =
    auxiliaryReferenceConfigWeight U s t g.val.val
  simp only [auxiliaryReferenceConfigWeight, Finsupp.prod_equivMapDomain]
  apply Finset.prod_congr rfl
  intro m _
  dsimp only
  rw [(hE m).2 t]

end
end TiltedIsing.Impl.RG

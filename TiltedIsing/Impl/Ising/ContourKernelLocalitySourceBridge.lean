-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalityVersions
public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeLocalLimit

import Mathlib.Tactic

/-! # Source local spin laws on the full-lattice carrier

The confined chart law and the full-lattice local PMF use different ambient contour types. This
module transports their finite gas laws through the subtype of allowed contours, then applies
the chart equivalence (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
local instance sourceBridgeCubeClassDecidableEq (L : AddSubgroup Cube) :
    DecidableEq (CubeClass L) := Classical.decEq _

namespace TiltedIsing.Impl.Ising

/-- The quotient-indexed representatives of a finite planar spin window. -/
@[expose] def matchingSectorWindowImage
    {L : AddSubgroup Cube} (A : Finset Cube) : Finset (CubeClass L) :=
  A.image (fun x => (QuotientAddGroup.mk x : CubeClass L))

/-- The quotient-indexed window has no more states than its planar representative window. -/
theorem matchingSectorWindowImage_card_le
    {L : AddSubgroup Cube} (A : Finset Cube) :
    (matchingSectorWindowImage (L := L) A).card ≤ A.card := by
  unfold matchingSectorWindowImage
  exact Finset.card_image_le

/-- Read a quotient spin window on the quotient images of the original planar observations. -/
def matchingSectorWindowPullback
    {L : AddSubgroup Cube} (A : Finset Cube) :
    (matchingSectorWindowImage (L := L) A → Bool) → A → Bool :=
  fun spins x => spins ⟨QuotientAddGroup.mk x.1,
    Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩

/-- Activity on the carrier of contours admitted by a fixed gas restriction. -/
def contourGasSubtypeActivity (G : ContourGasCarrier) (z : G.Carrier → NNReal)
    (U : Set G.Carrier) : (contourGasSubtypeCarrier G U).Carrier → NNReal :=
  fun γ => z γ.1

/-- Restricting a hard-core gas to `U` is exactly the gas on the subtype carrier of `U`. -/
theorem contourGas_partition_eq_subtype
    (G : ContourGasCarrier) (z : G.Carrier → NNReal) (U : Set G.Carrier) :
    ContourGas.partition (G := G) z U =
      ContourGas.partition (G := contourGasSubtypeCarrier G U)
        (contourGasSubtypeActivity G z U) Set.univ := by
  let E := contourGasAllowedFamily_subtypeEquiv G U
  have hweight (F : ContourGas.GasAllowedFamily (G := G) U) :
      ContourGas.familyWeight G z F.val =
        ContourGas.familyWeight (contourGasSubtypeCarrier G U)
          (contourGasSubtypeActivity G z U) (E F).val := by
    let f : {γ : G.Carrier // γ ∈ F.val.val} ↪ {γ : G.Carrier // γ ∈ U} :=
      ⟨fun γ => ⟨γ.1, F.property (by simpa using γ.2)⟩,
        fun γ δ h => Subtype.ext
          (congrArg (fun x : {γ : G.Carrier // γ ∈ U} => x.1) h)⟩
    change (∏ γ ∈ F.val.val, (z γ : ENNReal)) =
      ∏ γ ∈ F.val.val.attach.map f, (z γ.1 : ENNReal)
    rw [Finset.prod_map]
    have hattach := Finset.prod_attach (s := F.val.val)
      (f := fun γ => (z γ : ENNReal))
    calc
      _ = ∏ γ ∈ F.val.val.attach, (z γ.1 : ENNReal) := hattach.symm
      _ = ∏ γ ∈ F.val.val.attach, (z (f γ).1 : ENNReal) := by
        apply Finset.prod_congr rfl
        intro γ hγ
        rfl
  unfold ContourGas.partition
  rw [← E.tsum_eq (fun F =>
    ContourGas.familyWeight (contourGasSubtypeCarrier G U)
      (contourGasSubtypeActivity G z U) F.val)]
  apply tsum_congr
  exact hweight

/-- The normalized law transports to the subtype carrier of its admitted contour set. -/
theorem contourGas_lawPMF_map_subtype
    (G : ContourGasCarrier) (z : G.Carrier → NNReal) (U : Set G.Carrier)
    (π : ContourGas.Law (G := G) z U)
    (ρ : ContourGas.Law
      (G := contourGasSubtypeCarrier G U)
      (contourGasSubtypeActivity G z U) Set.univ)
    (hpart : ContourGas.partition (G := G) z U =
      ContourGas.partition
        (G := contourGasSubtypeCarrier G U)
        (contourGasSubtypeActivity G z U) Set.univ) :
    (ContourGas.lawPMF π).map (contourGasAllowedFamily_subtypeEquiv G U) =
      ContourGas.lawPMF ρ := by
  classical
  let H := contourGasSubtypeCarrier G U
  let w := contourGasSubtypeActivity G z U
  let E := contourGasAllowedFamily_subtypeEquiv G U
  have hweight (F : ContourGas.GasAllowedFamily (G := G) U) :
      ContourGas.familyWeight G z F.val = ContourGas.familyWeight H w (E F).val := by
    let f : {γ : G.Carrier // γ ∈ F.val.val} ↪ {γ : G.Carrier // γ ∈ U} :=
      ⟨fun γ => ⟨γ.1, F.property (by simpa using γ.2)⟩,
        fun γ δ h => Subtype.ext
          (congrArg (fun x : {γ : G.Carrier // γ ∈ U} => x.1) h)⟩
    change (∏ γ ∈ F.val.val, (z γ : ENNReal)) =
      ∏ γ ∈ F.val.val.attach.map f, (z γ.1 : ENNReal)
    rw [Finset.prod_map]
    have hattach := Finset.prod_attach (s := F.val.val)
      (f := fun γ => (z γ : ENNReal))
    calc
      _ = ∏ γ ∈ F.val.val.attach, (z γ.1 : ENNReal) := hattach.symm
      _ = ∏ γ ∈ F.val.val.attach, (z (f γ).1 : ENNReal) := by
        apply Finset.prod_congr rfl
        intro γ hγ
        rfl
  ext F
  rw [PMF.map_apply]
  calc
    _ = ∑' a : ContourGas.GasAllowedFamily (G := G) U,
        (if F = E a then ContourGas.lawPMF π a else 0) := by
      apply tsum_congr
      intro a
      simp [E]
    _ = ∑' a : ContourGas.GasAllowedFamily (G := G) U,
        (if F = E a then ContourGas.lawPMF π (E.symm (E a)) else 0) := by
      apply tsum_congr
      intro a
      simp [E]
    _ = ∑' b : ContourGas.GasAllowedFamily
          (G := H) (Set.univ : Set H.Carrier),
        (if F = b then ContourGas.lawPMF π (E.symm b) else 0) := by
      exact E.tsum_eq (fun b => if F = b then ContourGas.lawPMF π (E.symm b) else 0)
    _ = ContourGas.lawPMF π (E.symm F) := by simp
    _ = ContourGas.lawPMF ρ F := by
      rw [ContourGas.lawPMF_apply, ContourGas.lawPMF_apply]
      have hw := hweight (E.symm F)
      rw [E.apply_symm_apply] at hw
      rw [hw, hpart]

/-- Observable laws can be compared after passing both restrictions to their admitted-contour
subtype carriers. -/
theorem finiteGasObservablePMF_eq_subtype
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {U : Set G.Carrier}
    (π : ContourGas.Law (G := G) z U)
    (ρ : ContourGas.Law
      (G := contourGasSubtypeCarrier G U)
      (contourGasSubtypeActivity G z U) Set.univ)
    (hpart : ContourGas.partition (G := G) z U =
      ContourGas.partition
        (G := contourGasSubtypeCarrier G U)
        (contourGasSubtypeActivity G z U) Set.univ)
    {Ω : Type*} (f : Finset G.Carrier → Ω)
    (g : Finset (contourGasSubtypeCarrier G U).Carrier → Ω)
    (hobserve : ∀ F : ContourGas.GasAllowedFamily (G := G) U,
      f F.val.val = g
        (contourGasAllowedFamily_subtypeEquiv G U F).val.val) :
    finiteGasObservablePMF π f = finiteGasObservablePMF ρ g := by
  change (ContourGas.lawPMF π).map (fun F => f F.val.val) =
    (ContourGas.lawPMF ρ).map (fun F => g F.val.val)
  calc
    _ = ((ContourGas.lawPMF π).map (contourGasAllowedFamily_subtypeEquiv G U)).map
        (fun F => g F.val.val) := by
      rw [PMF.map_comp]
      congr 1
      funext F
      exact hobserve F
    _ = _ := by
      rw [contourGas_lawPMF_map_subtype G z U π ρ hpart]

/-- Source-near contours in the retained fixed-reference carrier, with the filter written as a
subtype predicate. -/
abbrev PlanarLocalSourceNearCarrier
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :=
  {γ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ //
    planarContourAllowedNear A r γ.1.1}

/-- The source-near subtype of the retained gas is exactly the retained carrier used in the local
reference-filter equivalence. -/
noncomputable def planarLocalSourceNearCarrierEquivRetained
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    PlanarLocalSourceNearCarrier P D A r hGraph reference referenceQ ≃
      PlanarRetainedFixedReferenceLocalContourCarrier D reference A r := by
  refine
    { toFun := fun γ => ⟨γ.1.1, ⟨γ.2, γ.1.2⟩⟩
      invFun := fun γ => ⟨⟨γ.1, γ.2.2⟩, γ.2.1⟩
      left_inv := by intro γ; cases γ; rfl
      right_inv := by intro γ; cases γ; rfl }

/-- The chart identifies the source-near retained local carrier with the full planar source
carrier. -/
noncomputable def planarLocalSourceNearCarrierEquivFull
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    PlanarLocalSourceNearCarrier P D A r hGraph reference referenceQ ≃
      PlanarSourceFixedReferenceLocalContourCarrier reference A r := by
  exact (planarLocalSourceNearCarrierEquivRetained P D A r hGraph reference referenceQ).trans
    (planarSourceFixedReferenceLocalContourCarrierEquiv D reference A r hretained).symm

/-- The full source carrier and the finite set used by the full-lattice PMF have the same
contours; the only difference is the order of the two source filters. -/
noncomputable def planarFullSourceToLocalFinsetEquiv
    (reference : Cube → Bool) (A : Finset Cube) (r : ℕ) :
    PlanarSourceFixedReferenceLocalContourCarrier reference A r ≃
      {γ : PlanarContour // γ ∈ fullLatticeReferenceLocalContours reference A r} := by
  refine
    { toFun := fun γ => ⟨γ.1, (mem_fullLatticeReferenceLocalContours
        reference A r γ.1).2 ⟨γ.2.2, γ.2.1⟩⟩
      invFun := fun γ => ⟨γ.1, by
        have h := (mem_fullLatticeReferenceLocalContours reference A r γ.1).1 γ.2
        exact ⟨h.2, h.1⟩⟩
      left_inv := by intro γ; cases γ; rfl
      right_inv := by intro γ; cases γ; rfl }

/-- The finite chart support subtype is equivalent to the full-lattice restricted-contour support
subtype. -/
noncomputable def planarSourceLocalFinsetEquivFullFinset
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    {γ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ //
      γ ∈ planarSourceFixedReferenceLocalContourCarrierFinset
        P D A r hGraph reference referenceQ} ≃
      {γ : PlanarContour // γ ∈ fullLatticeReferenceLocalContours reference A r} := by
  let T := planarSourceFixedReferenceLocalContourCarrierFinset
    P D A r hGraph reference referenceQ
  have hmem (γ : PlanarFixedReferenceLocalContourCarrier
      P D hGraph reference referenceQ) :
      γ ∈ T ↔ planarContourAllowedNear A r γ.1.1 := by
    simp [T, planarSourceFixedReferenceLocalContourCarrierFinset]
  let e₁ :
      {γ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ //
        γ ∈ T} ≃ PlanarLocalSourceNearCarrier P D A r hGraph reference referenceQ :=
    { toFun := fun γ => ⟨γ.1, (hmem γ.1).mp γ.2⟩
      invFun := fun γ => ⟨γ.1, (hmem γ.1).mpr γ.2⟩
      left_inv := by intro γ; cases γ; rfl
      right_inv := by intro γ; cases γ; rfl }
  exact e₁.trans
    ((planarLocalSourceNearCarrierEquivFull
      P D A r hGraph reference referenceQ hretained).trans
      (planarFullSourceToLocalFinsetEquiv reference A r))

/-- Mapping a family from a restricted gas to its admitted-contour subtype and back recovers its
original contour finset. -/
private theorem contourGasAllowedFamily_subtype_map_val
    {G : ContourGasCarrier} (U : Set G.Carrier)
    (F : ContourGas.GasAllowedFamily (G := G) U) :
    ((contourGasAllowedFamily_subtypeEquiv G U F).val.val).map
      (Function.Embedding.subtype _) = F.val.val := by
  classical
  let f : {γ : G.Carrier // γ ∈ F.val.val} ↪ {γ : G.Carrier // γ ∈ U} :=
    ⟨fun γ => ⟨γ.1, F.property (by simpa using γ.2)⟩,
      fun γ δ h => Subtype.ext
        (congrArg (fun x : {γ : G.Carrier // γ ∈ U} => x.1) h)⟩
  have hf : f.trans (Function.Embedding.subtype _) = Function.Embedding.subtype _ := by
    ext γ
    rfl
  change ((F.val.val.attach.map f).map (Function.Embedding.subtype _)) = F.val.val
  rw [Finset.map_map, hf, Finset.attach_map_val]

/-- Inclusion of a fixed-reference local contour into its underlying planar contour. -/
private def planarFixedReferenceLocalContourCarrierEmbedding
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool) :
    PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ ↪ PlanarContour :=
  ⟨fun γ => γ.1.1, by
    intro γ δ h
    apply Subtype.ext
    apply Subtype.ext
    exact h⟩

/-- Reconstructing from a local-contour finset agrees with reconstructing from its planar
contours. -/
private theorem planarFixedReferenceCarrierWindowSpins_eq_planarWindowSpins_map
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (X : Finset (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ)) :
    planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A X =
      planarContourWindowSpins reference A
        (X.map (planarFixedReferenceLocalContourCarrierEmbedding
          P D r hGraph reference referenceQ)) := by
  classical
  let e := planarFixedReferenceLocalContourCarrierEmbedding
    P D r hGraph reference referenceQ
  funext v
  have hfilter :
      ((X.map e).filter (fun γ => γ.filling v.1 = true)) =
        (X.filter (fun γ => γ.1.1.filling v.1 = true)).map e := by
    rw [Finset.filter_map]
    apply congrArg (fun s : Finset _ => s.map e)
    apply Finset.filter_congr
    intro γ hγ
    rfl
  have hcard := congrArg Finset.card hfilter
  simp only [Finset.card_map] at hcard
  simp only [planarFixedReferenceCarrierWindowSpins, planarContourWindowSpins]
  rw [hcard]

/-- The two graph descriptions of planar plaquette adjacency coincide. -/
private theorem planarPlaquetteGraph_adj_iff_PlaquetteAdj (p q : Bond) :
    p = q ∨ planarPlaquetteGraph.Adj p q ↔ p = q ∨ TiltedIsing.PlaquetteAdj p q := by
  constructor
  · rintro (rfl | hadj)
    · exact Or.inl rfl
    · change p ≠ q ∧
        (TiltedIsing.PlaquetteAdj p q ∨ TiltedIsing.PlaquetteAdj q p) at hadj
      rcases hadj.2 with hadj | hadj
      · exact Or.inr hadj
      · rcases hadj with ⟨hne, c, i, j, hij, hp, hq⟩
        exact Or.inr ⟨hne.symm, c, i, j, hij, hq, hp⟩
  · rintro (rfl | hadj)
    · exact Or.inl rfl
    · exact Or.inr ⟨hadj.1, Or.inl hadj⟩

/-! The next two helpers turn a sector-local contour into the retained chart carrier. -/

/-- A sector contour confined to the quotient window has a cylinder filling whose representatives
and one-cell buffer lie in the retained chart. (the proof of Proposition 6.25 [`prop:ising-contour-kernel`].) -/
theorem matchingSectorLocalContourBuffer_of_chart
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A D : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r) :
    matchingCylinderContour_localBuffer
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) D
      (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let δ := matchingCylinderContourEquiv n Θ₁ Θ₂ M γ
  letI : DecidableEq (MatchingCylinderPlaquette P) :=
    matchingCylinderPlaquetteDecidableEq P
  have hnear : matchingCylinderLocalContourHat P δ ⊆
      matchingCylinderPlanarWindowNeighborhood P A r := by
    intro q hq
    rcases hq with ⟨y, hy, hyq⟩
    have hyRegion : y ∈ matchingCylinderContourRegion
        (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := by
      change y ∈ matchingCylinderContourRegion δ
      exact hy
    have hqSector : q ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ :=
      ⟨y, hyRegion, hyq⟩
    obtain ⟨aQ, haQ, hdist⟩ := hγ hqSector
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp haQ
    exact ⟨a, ha, hdist⟩
  have hbuffer : ∀ x ∈ D, δ.filling (QuotientAddGroup.mk x) = true →
      ∀ i : Fin 3, x + TiltedIsing.unitVec i ∈ D ∧
        x - TiltedIsing.unitVec i ∈ D := by
    intro x hx hfill i
    have hreg : QuotientAddGroup.mk x ∈ matchingCylinderContourRegion δ := Or.inl hfill
    have hhat : (QuotientAddGroup.mk x : MatchingCylinderCube P) ∈
        matchingCylinderLocalContourHat P δ :=
      ⟨QuotientAddGroup.mk x, hreg, by
        refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    obtain ⟨a, ha, hd⟩ := hnear hhat
    rcases hd with ⟨d, hd, hd₁, hd₂, hd₃⟩
    let y : Cube := a + d
    have hyQ : (QuotientAddGroup.mk y : MatchingCylinderCube P) =
        QuotientAddGroup.mk x := by
      dsimp [y]
      rw [hd]
      abel
    have hya : planarDistanceWithin a y r := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [y, abs_sub_comm] using hd₁
      · simpa [y, abs_sub_comm] using hd₂
      · simpa [y, abs_sub_comm] using hd₃
    have hyNear : y ∈ planarCubeNeighborhood A r := ⟨a, ha, hya⟩
    have hyD : y ∈ D := hretained y (by
      exact ⟨a, ha, planarDistanceWithin_mono hya (by omega)⟩)
    have hyx : y = x :=
      (matchingCylinderCube_inj_of_localGraphEmbedding D hGraph) y hyD x hx hyQ
    have hplus : planarDistanceWithin y (y + TiltedIsing.unitVec i) 1 := by
      fin_cases i <;> norm_num [planarDistanceWithin, TiltedIsing.unitVec]
    have hminus : planarDistanceWithin y (y - TiltedIsing.unitVec i) 1 := by
      fin_cases i <;> norm_num [planarDistanceWithin, TiltedIsing.unitVec]
    constructor
    · rw [← hyx]
      exact hretained _ ⟨a, ha, localityDistance_triangle hya hplus⟩
    · rw [← hyx]
      exact hretained _ ⟨a, ha, localityDistance_triangle hya hminus⟩
  have hcover : ∀ q, δ.filling q = true →
      ∃ x ∈ D, (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
    intro q hfill
    have hreg : q ∈ matchingCylinderContourRegion δ := Or.inl hfill
    have hhat : q ∈ matchingCylinderLocalContourHat P δ :=
      ⟨q, hreg, by
        refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp⟩
    obtain ⟨a, ha, hd⟩ := hnear hhat
    rcases hd with ⟨d, hd, hd₁, hd₂, hd₃⟩
    let x : Cube := a + d
    have hxQ : (QuotientAddGroup.mk x : MatchingCylinderCube P) = q := by
      dsimp [x]
      rw [hd]
      abel
    have hxa : planarDistanceWithin a x r := by
      refine ⟨?_, ?_, ?_⟩
      · simpa [x, abs_sub_comm] using hd₁
      · simpa [x, abs_sub_comm] using hd₂
      · simpa [x, abs_sub_comm] using hd₃
    have hxD : x ∈ D := hretained x ⟨a, ha,
      planarDistanceWithin_mono hxa (by omega)⟩
    exact ⟨x, hxD, hxQ⟩
  intro q hq
  obtain ⟨x, hxD, hxQ⟩ := hcover q hq
  refine ⟨x, hxD, hxQ, ?_⟩
  apply hbuffer x hxD
  rw [hxQ]
  exact hq

/-- Global fixed-reference compatibility of a sector contour implies the quotient-local filter
used by the chart. The local filter tests a subset of the source's possible disagreements. -/
theorem matchingSectorContourCompatibleWithReference_implies_cylinderLocalReference
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (D : Finset Cube)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourCompatibleWithReference reference γ →
      matchingCylinderContourCompatibleWithLocalReference
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        D reference (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ) := by
  intro hcompatible hbad
  apply hcompatible
  rcases hbad with ⟨p, hp, b, hb, hdis, hrel⟩
  have hpSector : p ∈ γ.val := by
    exact (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mp hp
  refine ⟨p, hpSector, matchingCylinderPlaquetteMk
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b,
    ?_, ?_⟩
  · change matchingCylinderPlaquetteMk
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) b ∈
        matchingSectorReferenceDisagreementPlaquettes reference at hdis
    exact hdis
  · exact hrel

private theorem sourceBridge_plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem sourceBridge_plaquetteAdj_translate (δ : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond δ b) (translateBond δ b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  refine ⟨?_, c + δ, i, j, hij, ?_, ?_⟩
  · intro he
    apply hne
    have hbase : b.1 = b'.1 := by
      have hbase' := congrArg Prod.fst he
      change b.1 + δ = b'.1 + δ at hbase'
      exact add_right_cancel hbase'
    have hdir : b.2 = b'.2 := by
      simpa [translateBond] using congrArg Prod.snd he
    exact Prod.ext hbase hdir
  · rcases hb with hb | hb | hb | hb <;>
      subst b <;> simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with hb' | hb' | hb' | hb' <;>
      subst b' <;> simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem sourceBridge_adjacent_bond_endpoints_near {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    planarDistanceWithin b.1 b'.1 1 ∧
      planarDistanceWithin b.1 (b'.1 + TiltedIsing.unitVec b'.2) 1 := by
  obtain ⟨hne, c, i, j, hij, hb, hb'⟩ := h
  rcases hb with hb | hb | hb | hb <;> rcases hb' with hb' | hb' | hb' | hb'
  all_goals subst b b'
  all_goals fin_cases i <;> fin_cases j <;>
    simp_all [planarDistanceWithin, TiltedIsing.unitVec] <;> omega

/-- On the retained chart, the global sector filter and the local quotient reference filter
coincide for contours confined to the source window. The reverse direction uses the shared-edge
witness to choose the translated bond representative in the retained radius-`r+1` chart
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorContourCompatibleWithReference_iff_cylinderLocalReference_of_chart
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r) :
    matchingSectorContourCompatibleWithReference reference γ ↔
      matchingCylinderContourCompatibleWithLocalReference
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        D reference (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let δ := matchingCylinderContourEquiv n Θ₁ Θ₂ M γ
  letI : DecidableEq (MatchingCylinderPlaquette P) :=
    matchingCylinderPlaquetteDecidableEq P
  constructor
  · exact matchingSectorContourCompatibleWithReference_implies_cylinderLocalReference
      n Θ₁ Θ₂ M D reference γ
  · intro hlocal hbad
    rcases hbad with ⟨p, hp, q, hq, hrel⟩
    have hpSector : p ∈ γ.val := hp
    have hpBoundary : p ∈ matchingCylinderBoundary P δ.filling := by
      exact (Set.ext_iff.mp (matchingSector_boundary_eq n Θ₁ Θ₂ M γ) p).mpr hpSector
    have hbuffer := matchingSectorLocalContourBuffer_of_chart
      n Θ₁ Θ₂ M A D r hGraph hretained γ hγ
    have hdata := matchingCylinderContour_localBuffer_data P D δ hGraph hbuffer
    have hnear : matchingCylinderLocalContourHat P δ ⊆
        matchingCylinderPlanarWindowNeighborhood P A r := by
      intro x hx
      rcases hx with ⟨y, hy, hxy⟩
      have hySector : y ∈ matchingCylinderContourRegion
          (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := by
        change y ∈ matchingCylinderContourRegion δ
        exact hy
      have hxSector : x ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ :=
        ⟨y, hySector, hxy⟩
      obtain ⟨aQ, haQ, hdist⟩ := hγ hxSector
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp haQ
      exact ⟨a, ha, hdist⟩
    have hplanarNear := (matchingCylinderLocalPlanarLift_near_iff
      P D A r δ hGraph hdata.1 hdata.2 hretained).mp hnear
    let γp := matchingCylinderContour_localPlanarLift P D δ hGraph hdata.1 hdata.2
    obtain ⟨b, hbD, hbp⟩ := matchingCylinderBoundary_localCover
      P D δ.filling hdata.1 hdata.2 p hpBoundary
    have hpFinset : p ∈ δ.boundary_finite.toFinset :=
      δ.boundary_finite.mem_toFinset.mpr hpBoundary
    have hboundarySet := matchingCylinderContour_localPlanarLift_boundarySet_eq
      P D δ hGraph hdata.1 hdata.2
    have hbPlanar : b ∈ planarFillingBoundary γp.filling := by
      rw [hboundarySet]
      exact Finset.mem_filter.mpr ⟨hbD, by rw [hbp]; exact hpFinset⟩
    have hbRegion : b.1 ∈ planarContourRegion γp := Or.inr ⟨b, hbPlanar, rfl⟩
    have hbHat : b.1 ∈ planarContourHat γp := by
      exact ⟨b.1, hbRegion, by simp [planarDistanceWithin]⟩
    change planarContourHat γp ⊆ planarCubeNeighborhood A r at hplanarNear
    obtain ⟨a, haA, hdist⟩ := hplanarNear hbHat
    have hqDisagreement :
        reference q.1 ≠ reference
          (q.1 + QuotientAddGroup.mk (TiltedIsing.unitVec q.2)) := by
      change reference q.1 ≠ reference
        (q.1 + QuotientAddGroup.mk (TiltedIsing.unitVec q.2)) at hq
      exact hq
    have hlocBad : ∃ p ∈ matchingCylinderBoundary P δ.filling,
        ∃ b' ∈ matchingCylinderLocalBondSet D,
          matchingCylinderPlaquetteMk P b' ∈
              matchingCylinderReferenceDisagreement P reference ∧
            (p = matchingCylinderPlaquetteMk P b' ∨
              (matchingCylinderPlaquetteGraph P).Adj
                p (matchingCylinderPlaquetteMk P b')) := by
      rcases hrel with heq | hadj
      · refine ⟨p, hpBoundary, b, hbD, ?_, ?_⟩
        · change reference (matchingCylinderPlaquetteMk P b).1 ≠
            reference ((matchingCylinderPlaquetteMk P b).1 +
              QuotientAddGroup.mk (TiltedIsing.unitVec (matchingCylinderPlaquetteMk P b).2))
          rw [hbp, heq]
          exact hqDisagreement
        · exact Or.inl hbp.symm
      · have hadj' :
          (matchingCylinderPlaquetteGraph P).Adj p q := by
            change p ≠ q ∧
              (MatchingCylinder.Adjacent (contourSectorLattice n Θ₁ Θ₂ M) p q ∨
                MatchingCylinder.Adjacent (contourSectorLattice n Θ₁ Θ₂ M) q p) at hadj
            change p ≠ q ∧
              (matchingCylinderPlaquetteAdj P p q ∨
                matchingCylinderPlaquetteAdj P q p)
            rcases hadj with ⟨hne, hpq | hqp⟩
            · exact ⟨hne, Or.inl hpq⟩
            · exact ⟨hne, Or.inr hqp⟩
        have hadjCyl : MatchingCylinder.Adjacent
            (contourSectorLattice n Θ₁ Θ₂ M) p q := by
          change p ≠ q ∧
            (MatchingCylinder.Adjacent (contourSectorLattice n Θ₁ Θ₂ M) p q ∨
              MatchingCylinder.Adjacent (contourSectorLattice n Θ₁ Θ₂ M) q p) at hadj'
          rcases hadj' with ⟨_, hpq | hqp⟩
          · exact hpq
          · rcases hqp with ⟨b₀, b₁, hb₀, hb₁, hadjBond⟩
            exact ⟨b₁, b₀, hb₁, hb₀, sourceBridge_plaquetteAdj_symm hadjBond⟩
        rcases hadjCyl with ⟨b₀, b₁, hb₀, hb₁, hadjBond⟩
        have hbproj : MatchingCylinder.project
            (contourSectorLattice n Θ₁ Θ₂ M) b = p := by
          simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project, P,
            contourSectorLattice] using hbp
        have hbaseClass :
            (QuotientAddGroup.mk b₀.1 : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) =
              QuotientAddGroup.mk b.1 := by
          calc
            _ = p.1 := congrArg Prod.fst hb₀
            _ = _ := (congrArg Prod.fst hbproj).symm
        let shift : Cube := b₀.1 - b.1
        have hshift : shift ∈ contourSectorLattice n Θ₁ Θ₂ M := by
          exact QuotientAddGroup.eq_iff_sub_mem.mp (by simpa [shift] using hbaseClass)
        have hshiftNeg : -shift ∈ contourSectorLattice n Θ₁ Θ₂ M :=
          (contourSectorLattice n Θ₁ Θ₂ M).neg_mem hshift
        have halign : translateBond (-shift) b₀ = b := by
          apply Prod.ext
          · change b₀.1 + -shift = b.1
            dsimp [shift]
            abel
          · have hdir : b₀.2 = b.2 := by
              have hdir₀ := congrArg Prod.snd hb₀
              have hdir₁ := congrArg Prod.snd hbproj
              exact hdir₀.trans hdir₁.symm
            simpa [translateBond] using hdir
        have hprojShift (c : Bond) :
            MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
                (translateBond (-shift) c) = MatchingCylinder.project
                  (contourSectorLattice n Θ₁ Θ₂ M) c := by
          apply Prod.ext
          · apply QuotientAddGroup.eq_iff_sub_mem.mpr
            simpa [MatchingCylinder.project, translateBond, sub_eq_add_neg,
              add_assoc, add_comm, add_left_comm] using hshiftNeg
          · rfl
        let bq := translateBond (-shift) b₁
        have hqproj : MatchingCylinder.project
            (contourSectorLattice n Θ₁ Θ₂ M) bq = q := by
          dsimp [bq]
          exact (hprojShift b₁).trans hb₁
        have hadjShift := sourceBridge_plaquetteAdj_translate (-shift) hadjBond
        rw [halign] at hadjShift
        have hbaseAdj := sourceBridge_adjacent_bond_endpoints_near hadjShift |>.1
        have hheadAdj := sourceBridge_adjacent_bond_endpoints_near hadjShift |>.2
        have hbaseD := hretained bq.1
          ⟨a, haA, localityDistance_triangle hdist hbaseAdj⟩
        have hheadD := hretained (bq.1 + TiltedIsing.unitVec bq.2)
          ⟨a, haA, localityDistance_triangle hdist hheadAdj⟩
        have hbqD : bq ∈ matchingCylinderLocalBondSet D :=
          (mem_matchingCylinderLocalBondSet_iff D bq).2 ⟨hbaseD, hheadD⟩
        have hqproj' : matchingCylinderPlaquetteMk P bq = q := by
          simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project, P,
            contourSectorLattice] using hqproj
        have hdisB : matchingCylinderPlaquetteMk P bq ∈
            matchingCylinderReferenceDisagreement P reference := by
          change reference (matchingCylinderPlaquetteMk P bq).1 ≠
            reference ((matchingCylinderPlaquetteMk P bq).1 +
              QuotientAddGroup.mk
                (TiltedIsing.unitVec (matchingCylinderPlaquetteMk P bq).2))
          rw [hqproj']
          exact hqDisagreement
        have hne : matchingCylinderPlaquetteMk P b ≠
            matchingCylinderPlaquetteMk P bq := by
          intro heq
          have heqProj : MatchingCylinder.project
              (contourSectorLattice n Θ₁ Θ₂ M) b =
                MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) bq := by
            simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project, P,
              contourSectorLattice] using heq
          have hbpProj : p = MatchingCylinder.project
              (contourSectorLattice n Θ₁ Θ₂ M) b := by
            simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project, P,
              contourSectorLattice] using hbp.symm
          have hqProj' : MatchingCylinder.project
              (contourSectorLattice n Θ₁ Θ₂ M) bq = q := by
            simpa [matchingCylinderPlaquetteMk, MatchingCylinder.project, P,
              contourSectorLattice] using hqproj'
          have hpq := hbpProj.trans (heqProj.trans hqProj')
          exact hadj.1 hpq
        have hgraphLocal : (matchingCylinderPlaquetteGraph P).Adj
            p (matchingCylinderPlaquetteMk P bq) := by
          rw [← hbp]
          change matchingCylinderPlaquetteMk P b ≠
              matchingCylinderPlaquetteMk P bq ∧
            (matchingCylinderPlaquetteAdj P (matchingCylinderPlaquetteMk P b)
                (matchingCylinderPlaquetteMk P bq) ∨
              matchingCylinderPlaquetteAdj P (matchingCylinderPlaquetteMk P bq)
                (matchingCylinderPlaquetteMk P b))
          refine ⟨hne, Or.inl ?_⟩
          exact ⟨b, bq, by simp [matchingCylinderPlaquetteMk, MatchingCylinder.project,
            P, contourSectorLattice], by simp [matchingCylinderPlaquetteMk,
            MatchingCylinder.project, P, contourSectorLattice], hadjShift⟩
        exact ⟨p, hpBoundary, bq, hbqD, hdisB, Or.inr hgraphLocal⟩
    exact hlocal hlocBad

/-- The sector and retained-cylinder source window predicates are the same after identifying
the contour carriers and mapping the planar window into the quotient. -/
theorem matchingSectorLocalContours_iff_cylinderWindow_of_chart
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A D : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M
        (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r ↔
      matchingCylinderLocalContourHat
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ) ⊆
        matchingCylinderPlanarWindowNeighborhood
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) A r := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let δ := matchingCylinderContourEquiv n Θ₁ Θ₂ M γ
  constructor
  · intro hγ
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    have hySector : y ∈ matchingCylinderContourRegion
        (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := by
      change y ∈ matchingCylinderContourRegion δ
      exact hy
    have hxSector : x ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ :=
      ⟨y, hySector, hxy⟩
    obtain ⟨aQ, haQ, hdist⟩ := hγ hxSector
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp haQ
    exact ⟨a, ha, hdist⟩
  · intro hγ
    change matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
      matchingSectorWindowNeighborhood n Θ₁ Θ₂ M
        (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    have hyCylinder : y ∈ matchingCylinderContourRegion δ := by
      change y ∈ matchingCylinderContourRegion
        (matchingSectorGeometricContour n Θ₁ Θ₂ M γ)
      exact hy
    have hxCylinder : x ∈ matchingCylinderLocalContourHat P δ :=
      ⟨y, hyCylinder, hxy⟩
    obtain ⟨a, ha, hdist⟩ := hγ hxCylinder
    exact ⟨QuotientAddGroup.mk a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, hdist⟩

/-- A sector contour satisfying the source window and fixed-interface compatibility filters. -/
def MatchingSectorFixedReferenceLocalCarrier
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset Cube) (r : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :=
  {γ : MatchingSectorContour n Θ₁ Θ₂ M //
    γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r}

/-- A retained-cylinder contour satisfying the source window filter. -/
def MatchingCylinderSourceFixedReferenceLocalCarrier
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x)) :=
  {γ : MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph reference referenceQ //
    matchingCylinderLocalContourHat P γ.1.1 ⊆
      matchingCylinderPlanarWindowNeighborhood P A r}

/-- The fixed-reference, source-local matching-sector contour carrier is equivalent to the
fixed-reference cylinder carrier filtered by the same quotient window. -/
noncomputable def matchingSectorFixedReferenceLocalCarrierEquiv
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    MatchingSectorFixedReferenceLocalCarrier n Θ₁ Θ₂ M A r reference ≃
    MatchingCylinderSourceFixedReferenceLocalCarrier
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) D A r
        hGraph (fun x => reference (QuotientAddGroup.mk x)) reference
        (by intro x hx; rfl) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let Aq := matchingSectorWindowImage
    (L := contourSectorLattice n Θ₁ Θ₂ M) A
  let rp : Cube → Bool := fun x => reference (QuotientAddGroup.mk x)
  let E := matchingCylinderContourEquiv n Θ₁ Θ₂ M
  refine
    { toFun := fun γ => by
        have hmem := γ.2
        change γ.1 ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference Aq r at hmem
        change γ.1 ∈ (matchingSectorLocalContourFinset n Θ₁ Θ₂ M Aq r).filter _ at hmem
        have hfilter := Finset.mem_filter.mp hmem
        have hnear : γ.1 ∈ matchingSectorLocalContours n Θ₁ Θ₂ M Aq r := by
          exact (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M Aq r γ.1).mp hfilter.1
        have hcompat := hfilter.2
        have hbuffer := matchingSectorLocalContourBuffer_of_chart
          n Θ₁ Θ₂ M A D r hGraph hretained γ.1 (by simpa [Aq] using hnear)
        have hcompat' :=
          (matchingSectorContourCompatibleWithReference_iff_cylinderLocalReference_of_chart
            n Θ₁ Θ₂ M D A r hGraph hretained reference γ.1 (by
              simpa [Aq] using hnear)).mp hcompat
        have hnear' :=
          (matchingSectorLocalContours_iff_cylinderWindow_of_chart
            n Θ₁ Θ₂ M A D r hGraph hretained γ.1).mp (by
              simpa [Aq] using hnear)
        let chart : MatchingCylinderFixedReferenceLocalContourCarrier P D hGraph rp reference :=
          ⟨⟨E γ.1, hbuffer⟩, hcompat'⟩
        exact ⟨chart, hnear'⟩
      invFun := fun η => by
        let γ := E.symm η.1.1.1
        have hnearCyl : matchingCylinderLocalContourHat P (E γ) ⊆
            matchingCylinderPlanarWindowNeighborhood P A r := by
          simpa [γ] using η.2
        have hE : E γ = η.1.1.1 := E.apply_symm_apply η.1.1.1
        have hcompatLocal : matchingCylinderContourCompatibleWithLocalReference
            P D reference η.1.1.1 := η.1.2
        have hnearSector :=
          (matchingSectorLocalContours_iff_cylinderWindow_of_chart
            n Θ₁ Θ₂ M A D r hGraph hretained γ).mpr hnearCyl
        have hcompatSector :=
          (matchingSectorContourCompatibleWithReference_iff_cylinderLocalReference_of_chart
            n Θ₁ Θ₂ M D A r hGraph hretained reference γ hnearSector).mpr
              (by
                change matchingCylinderContourCompatibleWithLocalReference P D reference
                  (E γ)
                rw [hE]
                exact hcompatLocal)
        refine ⟨γ, ?_⟩
        change γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference Aq r
        change γ ∈ (matchingSectorLocalContourFinset n Θ₁ Θ₂ M Aq r).filter _
        exact Finset.mem_filter.mpr
          ⟨(mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M Aq r γ).mpr hnearSector,
            hcompatSector⟩
      left_inv := by
        intro γ
        apply Subtype.ext
        change E.symm (E γ.1) = γ.1
        exact E.left_inv γ.1
      right_inv := by
        intro η
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        change E (E.symm η.1.1.1) = η.1.1.1
        exact E.apply_symm_apply η.1.1.1 }

/-- The matching-sector fixed-reference window law, read through the quotient map, is the
retained-chart fixed-reference window law. The contour equivalence transports the restricted
gas and parity reconstruction pointwise on the observed quotient classes. -/
theorem matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_chart
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r).map
      (matchingSectorWindowPullback (L := contourSectorLattice n Θ₁ Θ₂ M) A) =
    matchingCylinderSourceFixedReferenceLocalWindowPMF β
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      D A r hGraph (fun x => reference (QuotientAddGroup.mk x)) reference
      (by intro x hx; rfl) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hGraphP : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube) := by
    simpa [P, contourSectorLattice] using hGraph
  let Aq := matchingSectorWindowImage
    (L := contourSectorLattice n Θ₁ Θ₂ M) A
  let referenceQ : MatchingCylinderCube P → Bool := fun q => reference q
  let rp : Cube → Bool := fun x => reference (QuotientAddGroup.mk x)
  let Gs := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : Gs.Carrier → NNReal := contourBoltzmannActivity β
  let UsFin := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference Aq r
  let Us : Set (MatchingSectorContour n Θ₁ Θ₂ M) := UsFin
  let Hs := contourGasSubtypeCarrier Gs Us
  let πs := ContourGas.finiteLaw (G := Gs) z UsFin
  let ws := contourGasSubtypeActivity Gs z Us
  let ρs : ContourGas.Law (G := Hs) ws Set.univ := by
    refine ⟨?_⟩
    rw [← contourGas_partition_eq_subtype Gs z Us]
    exact πs.partition_ne_top
  let Gc := matchingCylinderFixedReferenceLocalContourGas P D hGraphP rp referenceQ
  let zc : Gc.Carrier → NNReal := matchingCylinderFixedReferenceLocalContourActivity
    (β := β) (P := P) (D := D) (hGraph := hGraphP) (reference := rp)
    (referenceQ := referenceQ)
  let UcFin := matchingCylinderSourceFixedReferenceLocalContourCarrierFinset
    P D A r hGraphP rp referenceQ (by intro x hx; rfl)
  let Uc : Set (MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraphP rp referenceQ) := UcFin
  let Hc := contourGasSubtypeCarrier Gc Uc
  let πc := ContourGas.finiteLaw (G := Gc) zc UcFin
  let wc := contourGasSubtypeActivity Gc zc Uc
  let ρc : ContourGas.Law (G := Hc) wc Set.univ := by
    refine ⟨?_⟩
    rw [← contourGas_partition_eq_subtype Gc zc Uc]
    exact πc.partition_ne_top
  let eSector : Hs.Carrier ≃
      MatchingSectorFixedReferenceLocalCarrier n Θ₁ Θ₂ M A r reference := by
    exact Equiv.refl _
  let eChart : MatchingCylinderSourceFixedReferenceLocalCarrier
      P D A r hGraphP rp referenceQ (by intro x hx; rfl) ≃ Hc.Carrier := by
    classical
    refine {
      toFun := fun γ => ⟨γ.1, ?_⟩
      invFun := fun γ => ⟨γ.1, ?_⟩
      left_inv := by intro γ; cases γ; rfl
      right_inv := by intro γ; cases γ; rfl }
    · change γ.1 ∈ UcFin
      change γ.1 ∈ (matchingCylinderFixedReferenceLocalContourCarrierFinset
        P D hGraphP rp referenceQ (by intro x hx; rfl)).filter _
      exact Finset.mem_filter.mpr ⟨
        mem_matchingCylinderFixedReferenceLocalContourCarrierFinset
          P D hGraphP rp referenceQ (by intro x hx; rfl) γ.1, γ.2⟩
    · have hmem := γ.2
      change γ.1 ∈ UcFin at hmem
      change γ.1 ∈ (matchingCylinderFixedReferenceLocalContourCarrierFinset
        P D hGraphP rp referenceQ (by intro x hx; rfl)).filter _ at hmem
      exact (Finset.mem_filter.mp hmem).2
  let E := matchingSectorFixedReferenceLocalCarrierEquiv
    n Θ₁ Θ₂ M D A r hGraph hretained reference
  let e : Hs.Carrier ≃ Hc.Carrier := eSector.trans (E.trans eChart)
  have heContour (γ : Hs.Carrier) :
      (e γ).1.1.1 = matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1 := by
    change matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1 =
      matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1
    rfl
  have hcompatible : ∀ γ δ : Hs.Carrier,
      ContourGas.Compatible Hs γ δ ↔ ContourGas.Compatible Hc (e γ) (e δ) := by
    intro γ δ
    change (¬ Incompatible γ.1 δ.1) ↔
      (¬ matchingCylinderContoursIncompatible (e γ).1.1.1 (e δ).1.1.1)
    rw [heContour γ, heContour δ]
    have hsupport := matchingCylinderSupportContour_incompatible n Θ₁ Θ₂ M
      (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1)
      (matchingCylinderContourEquiv n Θ₁ Θ₂ M δ.1)
    have hback₁ : matchingCylinderSupportContour n Θ₁ Θ₂ M
        (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1) = γ.1 := by
      exact (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv γ.1
    have hback₂ : matchingCylinderSupportContour n Θ₁ Θ₂ M
        (matchingCylinderContourEquiv n Θ₁ Θ₂ M δ.1) = δ.1 := by
      exact (matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv δ.1
    exact (not_congr (by simpa [hback₁, hback₂] using hsupport.symm)).symm
  have hactivity : ∀ γ : Hs.Carrier, ws γ = wc (e γ) := by
    intro γ
    change contourGasSubtypeActivity Gs z Us γ =
      contourGasSubtypeActivity Gc zc Uc (e γ)
    simp only [contourGasSubtypeActivity]
    change contourBoltzmannActivity β γ.1 =
      matchingCylinderFixedReferenceLocalContourActivity β (e γ).1
    apply Subtype.ext
    change activity β γ.1 =
      matchingCylinderContourActivity β (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1)
    calc
      activity β γ.1 =
          activity β (matchingCylinderSupportContour n Θ₁ Θ₂ M
            (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1)) := by
        exact congrArg (activity β)
          ((matchingCylinderContourEquiv n Θ₁ Θ₂ M).left_inv γ.1).symm
      _ = matchingCylinderContourActivity β
          (matchingCylinderContourEquiv n Θ₁ Θ₂ M γ.1) :=
        matchingCylinderSupportContour_activity n Θ₁ Θ₂ M β _
  let embS : Hs.Carrier ↪ MatchingSectorContour n Θ₁ Θ₂ M :=
    Function.Embedding.subtype _
  let embC : Hc.Carrier ↪ MatchingCylinderFixedReferenceLocalContourCarrier
      P D hGraphP rp referenceQ := Function.Embedding.subtype _
  let obsSector : Finset Hs.Carrier → A → Bool := fun X =>
    matchingSectorWindowPullback (L := contourSectorLattice n Θ₁ Θ₂ M) A
      (contourWindowSpins reference Aq (X.map embS))
  let obsChart : Finset Hc.Carrier → A → Bool := fun X =>
    matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A
      (X.map embC)
  have hobserve : ∀ F : ContourGas.GasAllowedFamily
      (G := Hs) (Set.univ : Set Hs.Carrier),
      obsSector F.val.val = obsChart
        (gasAllowedFamilyEquiv (G := Hs) (H := Hc)
          (L := (Set.univ : Set Hs.Carrier)) (M := Set.univ)
          e (by intro γ; simp) hcompatible F).val.val := by
    intro F
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv (G := Hs) (H := Hc)
      (L := (Set.univ : Set Hs.Carrier)) (M := Set.univ)
      e (by intro γ; simp) hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    funext x
    have hfilter :
        (Y.filter fun γ => γ.1.1.1.filling (QuotientAddGroup.mk x.1) = true) =
          (X.filter fun γ => filling γ.1 (QuotientAddGroup.mk x.1) = true).map
            e.toEmbedding := by
      rw [hfamily, Finset.filter_map]
      congr 1
    have hcard := congrArg Finset.card hfilter
    simp only [Finset.card_map] at hcard
    have hfilterSectorMap :
        (X.map embS).filter (fun γ => filling γ (QuotientAddGroup.mk x.1) = true) =
          (X.filter (fun γ => filling (embS γ) (QuotientAddGroup.mk x.1) = true)).map embS :=
      Finset.filter_map
    have hcountSector :
        ((X.map embS).filter
          (fun γ => filling γ (QuotientAddGroup.mk x.1) = true)).card =
          (X.filter (fun γ => filling γ.1 (QuotientAddGroup.mk x.1) = true)).card := by
      calc
        _ = ((X.filter (fun γ => filling (embS γ) (QuotientAddGroup.mk x.1) = true)).map embS).card := by
          exact congrArg Finset.card hfilterSectorMap
        _ = (X.filter (fun γ => filling (embS γ) (QuotientAddGroup.mk x.1) = true)).card :=
          Finset.card_map embS
        _ = _ := by
          apply congrArg Finset.card
          exact Finset.filter_congr (s := X) (fun γ _ => by rfl)
    have hfilterChartMap :
        (Y.map embC).filter (fun γ => γ.1.1.filling (QuotientAddGroup.mk x.1) = true) =
          (Y.filter (fun γ => (embC γ).1.1.filling (QuotientAddGroup.mk x.1) = true)).map embC :=
      Finset.filter_map
    have hcountChart :
        ((Y.map embC).filter
          (fun γ => γ.1.1.filling (QuotientAddGroup.mk x.1) = true)).card =
          (Y.filter (fun γ => γ.1.1.1.filling (QuotientAddGroup.mk x.1) = true)).card := by
      calc
        _ = ((Y.filter (fun γ => (embC γ).1.1.filling
              (QuotientAddGroup.mk x.1) = true)).map embC).card := by
          exact congrArg Finset.card hfilterChartMap
        _ = (Y.filter (fun γ => (embC γ).1.1.filling
              (QuotientAddGroup.mk x.1) = true)).card := Finset.card_map embC
        _ = _ := by
          apply congrArg Finset.card
          exact Finset.filter_congr (s := Y) (fun γ _ => by rfl)
    have hcount :
        ((X.map embS).filter
          (fun γ => filling γ (QuotientAddGroup.mk x.1) = true)).card =
        ((Y.map embC).filter
          (fun γ => γ.1.1.filling (QuotientAddGroup.mk x.1) = true)).card := by
      calc
        _ = (X.filter (fun γ => filling γ.1 (QuotientAddGroup.mk x.1) = true)).card := hcountSector
        _ = (Y.filter (fun γ => γ.1.1.1.filling (QuotientAddGroup.mk x.1) = true)).card := hcard.symm
        _ = _ := hcountChart.symm
    simp only [obsSector, obsChart, matchingSectorWindowPullback,
      contourWindowSpins, matchingCylinderFixedReferenceCarrierWindowSpins]
    rw [hcount]
    simp [referenceQ, Y]
    rfl
  have hcmp := finiteGasObservablePMF_eq_of_equiv
    (G := Hs) (H := Hc) (z := ws) (w := wc)
    (L := (Set.univ : Set Hs.Carrier)) (M := Set.univ)
    e (by intro γ; simp) hcompatible hactivity ρs ρc obsSector obsChart hobserve
  have hsubSector := finiteGasObservablePMF_eq_subtype
    (π := πs) (ρ := ρs)
    (hpart := contourGas_partition_eq_subtype Gs z Us)
    (f := contourWindowSpins reference Aq)
    (g := fun X : Finset Hs.Carrier =>
      contourWindowSpins reference Aq (X.map (Function.Embedding.subtype _)))
    (by
      intro F
      change contourWindowSpins reference Aq F.val.val = _
      have hmap := @contourGasAllowedFamily_subtype_map_val Gs Us F
      exact congrArg (contourWindowSpins reference Aq) hmap.symm)
  have hsubChart := finiteGasObservablePMF_eq_subtype
    (π := πc) (ρ := ρc)
    (hpart := contourGas_partition_eq_subtype Gc zc Uc)
    (f := matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A)
    (g := fun X : Finset Hc.Carrier =>
      matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A
        (X.map (Function.Embedding.subtype _)))
    (by
      intro F
      change matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A
          F.val.val = _
      have hmap := @contourGasAllowedFamily_subtype_map_val Gc Uc F
      exact congrArg
        (matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A)
        hmap.symm)
  change PMF.map (matchingSectorWindowPullback
      (L := contourSectorLattice n Θ₁ Θ₂ M) A)
      (finiteGasObservablePMF πs (contourWindowSpins reference Aq)) =
    finiteGasObservablePMF πc
      (matchingCylinderFixedReferenceCarrierWindowSpins P D hGraphP rp referenceQ A)
  calc
    _ = finiteGasObservablePMF ρs obsSector := by
      calc
        _ = PMF.map (matchingSectorWindowPullback
            (L := contourSectorLattice n Θ₁ Θ₂ M) A)
            (finiteGasObservablePMF ρs
              (fun X => contourWindowSpins reference Aq
                (X.map (Function.Embedding.subtype _)))) :=
              congrArg (PMF.map (matchingSectorWindowPullback
                (L := contourSectorLattice n Θ₁ Θ₂ M) A)) hsubSector
        _ = finiteGasObservablePMF ρs obsSector := by
          unfold finiteGasObservablePMF
          rw [PMF.map_comp]
          rfl
    _ = finiteGasObservablePMF ρc obsChart := hcmp
    _ = _ := hsubChart.symm

/-- The planar source-local spin window law is precisely the named full-lattice restricted-gas
PMF once the retained radius-`r+1` chart is available. -/
theorem planarSourceFixedReferenceLocalWindowPMF_eq_fullLattice
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    planarSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ =
      fullLatticeReferenceLocalWindowPMF β reference A r := by
  classical
  let z₁ : PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ → NNReal := fun γ =>
    planarFixedReferenceLocalContourActivity (β := β) (P := P) (D := D)
      (hGraph := hGraph) (reference := reference) (referenceQ := referenceQ) γ
  let T := planarSourceFixedReferenceLocalContourCarrierFinset
    P D A r hGraph reference referenceQ
  let U₁ : Set (PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ) :=
    (T : Set _)
  let π₁ := ContourGas.finiteLaw
    (G := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) z₁ T
  let H₁ := contourGasSubtypeCarrier
    (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) U₁
  let w₁ := contourGasSubtypeActivity
    (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) z₁ U₁
  let ρ₁ : ContourGas.Law (G := H₁) w₁ Set.univ := by
    refine ⟨?_⟩
    rw [← contourGas_partition_eq_subtype
      (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) z₁ U₁]
    exact π₁.partition_ne_top
  let z₂ : PlanarContour → NNReal := planarContourBoltzmannActivity β
  let S := fullLatticeReferenceLocalContours reference A r
  let U₂ : Set PlanarContour := (S : Set _)
  let π₂ := ContourGas.finiteLaw (G := fullLatticeContourGas) z₂ S
  let H₂ := contourGasSubtypeCarrier fullLatticeContourGas U₂
  let w₂ := contourGasSubtypeActivity fullLatticeContourGas z₂ U₂
  let ρ₂ : ContourGas.Law (G := H₂) w₂ Set.univ := by
    refine ⟨?_⟩
    rw [← contourGas_partition_eq_subtype fullLatticeContourGas z₂ U₂]
    exact π₂.partition_ne_top
  let e : H₁.Carrier ≃ H₂.Carrier := planarSourceLocalFinsetEquivFullFinset
    P D A r hGraph reference referenceQ hretained
  have hunderlying (γ : H₁.Carrier) : (e γ).1 = γ.1.1.1 := rfl
  have hcompatible : ∀ γ δ : H₁.Carrier,
      ContourGas.Compatible H₁ γ δ ↔
        ContourGas.Compatible H₂ (e γ) (e δ) := by
    intro γ δ
    simp only [ContourGas.Compatible, H₁, H₂, contourGasSubtypeCarrier,
      planarFixedReferenceLocalContourGas, fullLatticeContourGas]
    simp only [hunderlying, planarContourIncompatible]
    apply not_congr
    constructor
    · rintro ⟨p, hp, q, hq, hrel⟩
      exact ⟨p, hp, q, hq, (planarPlaquetteGraph_adj_iff_PlaquetteAdj p q).mp hrel⟩
    · rintro ⟨p, hp, q, hq, hrel⟩
      exact ⟨p, hp, q, hq, (planarPlaquetteGraph_adj_iff_PlaquetteAdj p q).mpr hrel⟩
  have hactivity : ∀ γ : H₁.Carrier, w₁ γ = w₂ (e γ) := by
    intro γ
    apply Subtype.ext
    simp [w₁, w₂, contourGasSubtypeActivity, z₁, z₂,
      planarFixedReferenceLocalContourActivity, planarLocalContourActivity,
      planarContourBoltzmannActivity, hunderlying]
  let emb₁ : H₁.Carrier ↪
      PlanarFixedReferenceLocalContourCarrier P D hGraph reference referenceQ :=
    Function.Embedding.subtype _
  let emb₂ : H₂.Carrier ↪ PlanarContour := Function.Embedding.subtype _
  let emb₁Planar := (emb₁.trans
    (planarFixedReferenceLocalContourCarrierEmbedding
      P D r hGraph reference referenceQ))
  let obs₁ : Finset H₁.Carrier → A → Bool := fun X =>
    planarContourWindowSpins reference A (X.map emb₁Planar)
  let obs₂ : Finset H₂.Carrier → A → Bool := fun X =>
    planarContourWindowSpins reference A (X.map emb₂)
  have hsourceObs : ∀ F : ContourGas.GasAllowedFamily
      (G := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) U₁,
      planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A F.val.val =
        obs₁ ((contourGasAllowedFamily_subtypeEquiv
          (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) U₁ F).val.val) := by
    intro F
    have hlocal := planarFixedReferenceCarrierWindowSpins_eq_planarWindowSpins_map
      P D A r hGraph reference referenceQ F.val.val
    have hfin := contourGasAllowedFamily_subtype_map_val
      (G := planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
      (U := U₁) F
    have hfin' :
        ((contourGasAllowedFamily_subtypeEquiv
          (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          U₁ F).val.val).map emb₁ = F.val.val := by
      exact hfin
    let embLocal := planarFixedReferenceLocalContourCarrierEmbedding
      P D r hGraph reference referenceQ
    have hmap :
        ((contourGasAllowedFamily_subtypeEquiv
          (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          U₁ F).val.val).map emb₁Planar =
          F.val.val.map embLocal := by
      calc
        _ = (((contourGasAllowedFamily_subtypeEquiv
            (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
            U₁ F).val.val).map emb₁).map embLocal := by
          change ((contourGasAllowedFamily_subtypeEquiv
            (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
            U₁ F).val.val).map (emb₁.trans embLocal) = _
          rw [← Finset.map_map]
        _ = _ := congrArg (fun X : Finset _ =>
          X.map embLocal) hfin'
    rw [hlocal]
    change planarContourWindowSpins reference A
      (F.val.val.map (planarFixedReferenceLocalContourCarrierEmbedding
        P D r hGraph reference referenceQ)) =
      planarContourWindowSpins reference A
        (((contourGasAllowedFamily_subtypeEquiv
          (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ)
          U₁ F).val.val).map emb₁Planar)
    rw [hmap]
  have hfullObs : ∀ F : ContourGas.GasAllowedFamily (G := fullLatticeContourGas) U₂,
      planarContourWindowSpins reference A F.val.val =
        obs₂ ((contourGasAllowedFamily_subtypeEquiv fullLatticeContourGas U₂ F).val.val) := by
    intro F
    have hfin := contourGasAllowedFamily_subtype_map_val
      (G := fullLatticeContourGas) (U := U₂) F
    have hfin' :
        ((contourGasAllowedFamily_subtypeEquiv fullLatticeContourGas U₂ F).val.val).map emb₂ =
          F.val.val := by
      exact hfin
    change planarContourWindowSpins reference A F.val.val =
      planarContourWindowSpins reference A
        (((contourGasAllowedFamily_subtypeEquiv fullLatticeContourGas U₂ F).val.val).map emb₂)
    rw [hfin']
  have hsubPMF₁ := finiteGasObservablePMF_eq_subtype
    (π := π₁) (ρ := ρ₁)
    (hpart := contourGas_partition_eq_subtype
      (planarFixedReferenceLocalContourGas P D hGraph reference referenceQ) z₁ U₁)
    (f := planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A)
    (g := obs₁) hsourceObs
  have hsubPMF₂ := finiteGasObservablePMF_eq_subtype
    (π := π₂) (ρ := ρ₂)
    (hpart := contourGas_partition_eq_subtype fullLatticeContourGas z₂ U₂)
    (f := planarContourWindowSpins reference A) (g := obs₂) hfullObs
  have hcrossObs : ∀ F : ContourGas.GasAllowedFamily (G := H₁) Set.univ,
      obs₁ F.val.val =
        obs₂ ((gasAllowedFamilyEquiv (G := H₁) (H := H₂)
          (L := (Set.univ : Set H₁.Carrier)) (M := Set.univ)
          e (by intro γ; simp) hcompatible F).val.val) := by
    intro F
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv (G := H₁) (H := H₂)
      (L := (Set.univ : Set H₁.Carrier)) (M := Set.univ)
      e (by intro γ; simp) hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    have hemb : e.toEmbedding.trans emb₂ = emb₁Planar := by
      ext γ
      exact hunderlying γ
    have hmap : Y.map emb₂ = X.map emb₁Planar := by
      calc
        Y.map emb₂ = (X.map e.toEmbedding).map emb₂ := by rw [hfamily]
        _ = X.map (e.toEmbedding.trans emb₂) := Finset.map_map e.toEmbedding emb₂ X
        _ = X.map emb₁Planar := by rw [hemb]
    simp [obs₁, obs₂, X, Y, hmap, planarFixedReferenceCarrierWindowSpins,
      planarContourWindowSpins]
  have hsubCompare := finiteGasObservablePMF_eq_of_equiv
    (G := H₁) (H := H₂) (z := w₁) (w := w₂)
    (L := (Set.univ : Set H₁.Carrier)) (M := (Set.univ : Set H₂.Carrier))
    e (by intro γ; simp) hcompatible hactivity ρ₁ ρ₂ obs₁ obs₂ hcrossObs
  change finiteGasObservablePMF π₁
      (planarFixedReferenceCarrierWindowSpins P D hGraph reference referenceQ A) =
    finiteGasObservablePMF π₂ (planarContourWindowSpins reference A)
  calc
    _ = finiteGasObservablePMF ρ₁ obs₁ := hsubPMF₁
    _ = finiteGasObservablePMF ρ₂ obs₂ := hsubCompare
    _ = _ := hsubPMF₂.symm

/- Statement — `matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_fullLattice`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_fullLattice
 {L: AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
 (β : ℝ) (P: PeriodicHoneycombMatching L) (D A: Finset Cube) (r: ℕ)
 (hGraph: IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D: Set Cube))
 (reference: Cube → Bool) (referenceQ: MatchingCylinderCube P → Bool)
 (href: ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
 (hA: ∀ x ∈ A, x ∈ D)
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D):
 matchingCylinderSourceFixedReferenceLocalWindowPMF
 β P D A r hGraph reference referenceQ href =
 fullLatticeReferenceLocalWindowPMF β reference A r
```

- `hGraph` is the graph embedding of the quotient map on the retained chart.
- `href` identifies the fixed reference spin values in the chart and quotient.
- `hA` identifies every observed cube with its quotient representative.
- `hretained` contains the radius-`r+1` neighborhood used by the enlarged contour filter.
- The conclusion is equality of the quotient chart spin law and the full-lattice spin law. -/
theorem matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_fullLattice
    {L : AddSubgroup TiltedIsing.Impl.Lozenge.HexCoord}
    (β : ℝ) (P : PeriodicHoneycombMatching L) (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube))
    (reference : Cube → Bool) (referenceQ : MatchingCylinderCube P → Bool)
    (href : ∀ x ∈ D, reference x = referenceQ (QuotientAddGroup.mk x))
    (hA : ∀ x ∈ A, x ∈ D)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D) :
    matchingCylinderSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ href =
      fullLatticeReferenceLocalWindowPMF β reference A r := by
  calc
    matchingCylinderSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ href =
      planarSourceFixedReferenceLocalWindowPMF
        β P D A r hGraph reference referenceQ :=
          matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_planar
            β P D A r hGraph reference referenceQ href hA hretained
    _ = fullLatticeReferenceLocalWindowPMF β reference A r :=
      planarSourceFixedReferenceLocalWindowPMF_eq_fullLattice
        β P D A r hGraph reference referenceQ hretained

/-- The periodic sector's confined spin-window law, pushed through the quotient chart, is the
same full-lattice restricted-gas law. This combines the carrier lift with parity
reconstruction on the observed window (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_fullLattice
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (D A : Finset Cube) (r : ℕ)
    (hGraph : IsContourKernelLocalGraphEmbedding
      (contourSectorLattice n Θ₁ Θ₂ M) (D : Set Cube))
    (hA : ∀ x ∈ A, x ∈ D)
    (hretained : ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference
      (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r).map
      (matchingSectorWindowPullback (L := contourSectorLattice n Θ₁ Θ₂ M) A) =
    fullLatticeReferenceLocalWindowPMF β (fun x => reference
      (QuotientAddGroup.mk x)) A r := by
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hGraphP : IsContourKernelLocalGraphEmbedding (matchingPeriodLattice P) (D : Set Cube) := by
    simpa [P, contourSectorLattice] using hGraph
  calc
    _ = matchingCylinderSourceFixedReferenceLocalWindowPMF β P D A r hGraphP
        (fun x => reference (QuotientAddGroup.mk x)) reference (by intro x hx; rfl) :=
      matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_chart
        β n Θ₁ Θ₂ M D A r hGraph hretained reference
    _ = fullLatticeReferenceLocalWindowPMF β (fun x => reference
        (QuotientAddGroup.mk x)) A r :=
      matchingCylinderSourceFixedReferenceLocalWindowPMF_eq_fullLattice
        β P D A r hGraphP (fun x => reference (QuotientAddGroup.mk x)) reference
        (by intro x hx; rfl) hA hretained

/- Statement — `matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_fullLattice`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; periodic comparison through the local restricted gas).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalWindowPMF_map_quotient_eq_fullLattice
 (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (D A: Finset Cube) (r: ℕ)
 (hGraph: IsContourKernelLocalGraphEmbedding
 (contourSectorLattice n Θ₁ Θ₂ M) (D: Set Cube))
 (hA: ∀ x ∈ A, x ∈ D)
 (hretained: ∀ x, x ∈ planarCubeNeighborhood A (r + 1) → x ∈ D)
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool):
 (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference
 (matchingSectorWindowImage (L := contourSectorLattice n Θ₁ Θ₂ M) A) r).map
 (matchingSectorWindowPullback (L := contourSectorLattice n Θ₁ Θ₂ M) A) =
 fullLatticeReferenceLocalWindowPMF β (fun x => reference
 (QuotientAddGroup.mk x)) A r
```

- `hGraph` is the graph embedding on the retained chart.
- `hA` ensures the observed representatives lie in that chart.
- `hretained` contains the enlarged radius-`r+1` contour neighborhood.
- The conclusion identifies the quotient-pulled periodic restricted spin law with the planar
 full-lattice restricted spin law. -/

end TiltedIsing.Impl.Ising
end


-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
import TiltedIsing.Impl.RG.HmsosRgGeometricLift
import TiltedIsing.Impl.RG.PeriodicLocalityClosure
import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Independence of the row lift in the auxiliary enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

private theorem auxiliaryReferenceTile_translate_mem
    {n a b : ℕ+} (m : PeriodicHoneycombMatching (diagonalLattice n a b)) (u : diagonalLattice n a b)
    (e : HexVertex × HexVertex) (he : e ∈ surfacePlaquetteImage (matchingSurface m)) :
    translatedEdge u.val e ∈ surfacePlaquetteImage (matchingSurface m) ∧ e.1.2 = true := by
  rw [matchingSurface_image] at he ⊢
  obtain ⟨p, rfl⟩ := he
  refine ⟨⟨p + u.val, ?_⟩, rfl⟩
  change (blackVertex (p + u.val), m.mate (translateHex u.val (blackVertex p))) =
    (translateHex u.val (blackVertex p), translateHex u.val (m.mate (blackVertex p)))
  rw [periodicMatching_mate_translate m u.property]
  rfl

private theorem auxiliaryReferenceTiles_sameOrbit
    {n a b : ℕ+} (m : PeriodicHoneycombMatching (diagonalLattice n a b)) (e f : HexVertex × HexVertex)
    (he : e ∈ surfacePlaquetteImage (matchingSurface m))
    (hf : f ∈ surfacePlaquetteImage (matchingSurface m))
    (h : projectPeriodicTile n a b e = projectPeriodicTile n a b f) :
    ∃ u : diagonalLattice n a b, e = translatedEdge u.val f := by
  rw [matchingSurface_image] at he hf
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := hf
  have h' : quotientHex (diagonalLattice n a b) (blackVertex p) =
      quotientHex (diagonalLattice n a b) (blackVertex q) := congrArg Prod.fst h
  have hp := ((quotientHex_eq_iff _ _ _).mp h').1
  let u : diagonalLattice n a b := ⟨p - q, hp⟩
  have he : translateHex u.val (blackVertex q) = blackVertex p := by
    refine Prod.ext ?_ rfl
    change q + (p - q) = p
    abel
  refine ⟨u, Prod.ext he.symm ?_⟩
  change m.mate (blackVertex p) = translateHex u.val (m.mate (blackVertex q))
  rw [← periodicMatching_mate_translate m u.property, he]

private theorem auxiliaryReference_projectedTube_mono_of_tileImage_subset
    {n a b : ℕ+} (m : PeriodicHoneycombMatching (diagonalLattice n a b)) (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage (matchingSurface m))
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage (matchingSurface m))
    (hJK : J.tiles.image (projectPeriodicTile n a b) ⊆ K.tiles.image (projectPeriodicTile n a b)) :
    projectedTube n a b (surfacePlaquetteImage (matchingSurface m)) J R ⊆
      projectedTube n a b (surfacePlaquetteImage (matchingSurface m)) K R := by
  rintro t ⟨e, he, rfl⟩
  obtain ⟨heφ, x, hxe, hxA⟩ :=
    (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen J R) e).mp he
  obtain ⟨_, ⟨v, hv, rfl⟩, hball⟩ := hxA
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp
    (hJK (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
  obtain ⟨u, hu⟩ := auxiliaryReferenceTiles_sameOrbit m w v (hK hw) (hJ hv) hwv
  obtain ⟨he', hb⟩ := auxiliaryReferenceTile_translate_mem m u e heφ
  refine ⟨translatedEdge u.val e, ?_, projectPeriodicTile_translate_period u.val u.property e hb⟩
  apply (mem_tilingClosure_open_iff _ (rowBallUnion_isOpen K R) _).mpr
  refine ⟨he', x + realHex u.val, (lozengeRegion_translate_mem _ _ _).mpr hxe, ?_⟩
  refine ⟨lozengeCenter w, ⟨w, hw, rfl⟩, ?_⟩
  rw [hu, lozengeCenter_translate]
  exact (triangularBall_translate_mem u.val x (lozengeCenter v) R).mpr hball

/-- The auxiliary row's projected tube depends only on its actual quotient tiles.
The matching may be in any winding sector of the diagonal torus. -/
theorem auxiliaryReference_projectedTube_eq_of_tileImage_eq
    (S : InterfaceMatchingSector) (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hJK : J.tiles.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂) =
      K.tiles.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂)) :
    projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) J R =
      projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) K R :=
  Set.Subset.antisymm
    (auxiliaryReference_projectedTube_mono_of_tileImage_subset S.planeMatching J K R hJ hK hJK.le)
    (auxiliaryReference_projectedTube_mono_of_tileImage_subset S.planeMatching K J R hK hJ hJK.ge)

/-- Two lifted rows that enumerate the same contact slot have the same
quotient tube on the actual reference matching. -/
theorem auxiliaryOriginalSlot_projectedTube_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s)) (d : AuxiliaryOldOwner X)
    (j : AuxiliaryOldOwnerSlot X d) (J K : StraightRow) (R : ℝ)
    (hJ : (J.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s)))
    (hK : (K.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s)))
    (f : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))))
    (g : Fin K.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))))
    (hf : auxiliaryOldIncidenceContact U s '' {q ∈ auxiliaryOldOwnerFaces X d |
      auxiliaryOldOwnerSlot X d q = j} = Set.range (fun i => (f i).val))
    (hg : auxiliaryOldIncidenceContact U s '' {q ∈ auxiliaryOldOwnerFaces X d |
      auxiliaryOldOwnerSlot X d q = j} = Set.range (fun i => (g i).val))
    (hfcode : ∀ i, auxiliaryContactReferenceTile U s (f i) =
      projectPeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ (J.tile i.val))
    (hgcode : ∀ i, auxiliaryContactReferenceTile U s (g i) =
      projectPeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ (K.tile i.val)) :
    let S := U.sectorEquiv s
    projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) J R =
      projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S)) K R := by
  intro S
  apply auxiliaryReference_projectedTube_eq_of_tileImage_eq S J K R hJ hK
  have hread (A : StraightRow)
      (a : Fin A.length ↪ ↥(interfacePerturbedContactFaces U s (auxiliaryReference S)))
      (ha : ∀ i, auxiliaryContactReferenceTile U s (a i) =
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ (A.tile i.val)) :
      (A.tiles.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂) : Set _) =
        Set.range (fun i => auxiliaryContactReferenceTile U s (a i)) := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_image, StraightRow.tiles, Finset.mem_range, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hq⟩
      exact ⟨⟨i, hi⟩, (ha ⟨i, hi⟩).trans hq⟩
    · rintro ⟨i, rfl⟩
      exact ⟨A.tile i.val, ⟨i.val, i.isLt, rfl⟩, (ha i).symm⟩
  apply Finset.coe_injective
  rw [hread J f hfcode, hread K g hgcode]
  have he := hf.symm.trans hg
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    have hi : (f i).val ∈ Set.range (fun k => (g k).val) :=
      he ▸ Set.mem_range_self i
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, congrArg (auxiliaryContactReferenceTile U s) (Subtype.ext hk)⟩
  · rintro ⟨i, rfl⟩
    have hi : (g i).val ∈ Set.range (fun k => (f k).val) :=
      he.symm ▸ Set.mem_range_self i
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, congrArg (auxiliaryContactReferenceTile U s) (Subtype.ext hk)⟩

/-- Every long original-owner slot in the actual low-cost enlargement is
represented by a retained row. Its contribution to the enlarged window
is independent of the particular straight lift of that slot (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasEnlargedWindow_contains_originalSlotTube
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryGasCost U s g <
      ((auxiliaryNormalizedGasData U s 0).pattern g).card)
    (B : (auxiliaryNormalizedGasData U s 0).Comp) (hB : Sum.inl B ∈ g.support)
    (d : AuxiliaryOldOwner B.val) (j : AuxiliaryOldOwnerSlot B.val d) :
    let S := U.sectorEquiv s
    let Φ := surfacePlaquetteImage (auxiliaryReference S)
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let slot := {q ∈ auxiliaryOldOwnerFaces B.val d | auxiliaryOldOwnerSlot B.val d q = j}
    L ≤ slot.ncard →
    ∀ (K : StraightRow) (_hK : (K.tiles : Set _) ⊆ Φ) (f : Fin K.length ↪ ↥ref),
      auxiliaryOldIncidenceContact U s '' slot = Set.range (fun i => (f i).val) →
      (∀ i, auxiliaryContactReferenceTile U s (f i) =
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ (K.tile i.val)) →
      let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
      projectedTube S.n S.Θ₁ S.Θ₂ Φ K R ⊆
        (((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s) : Set _) := by
  intro S Φ ref slot hslot K hK f hf hcode Q
  have hQ := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g
  obtain ⟨ι, hι, J, hrows, hW, _, _, hall⟩ := hQ.2.2.2 hlow
  let : Fintype ι := hι
  obtain ⟨i, fi, hi, hicode⟩ := hall B hB d j hslot
  have ht := auxiliaryOriginalSlot_projectedTube_eq U s B.val d j (J i) K R
    (hrows i).2.2.1 hK fi f hi hf hicode hcode
  rw [← ht, hW]
  let pieces : ι → StackCoverPiece := fun i => .inr (J i)
  have hi' : i ∈ retainedRows pieces (L : ℝ) := by
    simpa [retainedRows, pieces] using (hrows i).1
  let r : ↥(retainedRows pieces (L : ℝ)) := ⟨i, hi'⟩
  have hr : retainedRow pieces (L : ℝ) r = J i :=
    Sum.inr.inj (retainedRow_piece pieces L r).symm
  intro q hq
  exact Or.inl (Set.mem_iUnion.mpr ⟨r, hr.symm ▸ hq⟩)

/-- The chosen actual low-cost window consists exactly of its raw tiles
and the quotient tubes of its long original-owner incidences. This
characterization eliminates the chosen retained-row family from membership
in the enlarged window (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasEnlargedWindow_tiles_eq_raw_union_originalTubes
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryGasCost U s g <
      ((auxiliaryNormalizedGasData U s 0).pattern g).card) :
    let S := U.sectorEquiv s
    let Φ := surfacePlaquetteImage (auxiliaryReference S)
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    (((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s) : Set _) =
      (auxiliaryGasPatternTiles U s 0 g : Set _) ∪
        {q | ∃ J : StraightRow, L ≤ J.length ∧ AuxiliaryGasOriginalIncidenceRow U s g J ∧
          (J.tiles : Set _) ⊆ Φ ∧ q ∈ projectedTube S.n S.Θ₁ S.Θ₂ Φ J R} := by
  intro S Φ ref Q
  let D := auxiliaryNormalizedGasData U s 0
  let T := auxiliaryGasPatternTiles U s 0 g
  have hQ := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g
  obtain ⟨ι, hι, J, hrows, hW, _, _, _⟩ := hQ.2.2.2 hlow
  let : Fintype ι := hι
  let pieces : ι → StackCoverPiece := fun i => .inr (J i)
  have hW' : (((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s) : Set _) =
      periodicStackEnlargement S.n S.Θ₁ S.Θ₂ Φ T pieces L R := hW
  apply Set.Subset.antisymm
  · rw [hW']
    intro q hq
    rcases hq with ht | hr
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      have he : retainedRow pieces (L : ℝ) i = J i.val :=
        Sum.inr.inj (retainedRow_piece pieces (L : ℝ) i).symm
      exact Or.inr ⟨J i.val, (hrows i.val).1, (hrows i.val).2.1,
        (hrows i.val).2.2.1, he ▸ hi⟩
    · exact Or.inl (periodicRowRemainder_subset _ _ _ T pieces L hr)
  · rintro q (hq | ⟨K, hlen, hK, hφ, hq⟩)
    · rw [hW']
      apply subset_periodicStackEnlargement _ _ _ Φ T pieces L hR _ hq
      intro i A hi
      have he : J i = A := Sum.inr.inj hi
      exact he ▸ (hrows i).2.2.1
    · obtain ⟨B, d, j, f, hB, hslot, hcode⟩ := hK
      let V := {r ∈ auxiliaryOldOwnerFaces B.val d | auxiliaryOldOwnerSlot B.val d r = j}
      obtain ⟨_, W, hW, _, _, _, _⟩ := auxiliaryNormalizedBlock_oldIncidenceBudget U s 0 B
      have hfin : V.Finite := by
        apply (Finset.finite_toSet W).subset
        intro r hr
        have howner := auxiliaryHistory_blockOldFaces_eq_ownerUnion B.val Finset.univ
        simp only [Finset.mem_univ, Set.iUnion_true] at howner
        rw [hW, howner]
        exact Set.mem_iUnion.mpr ⟨d, hr.1⟩
      have hn := Set.ncard_image_le (f := auxiliaryOldIncidenceContact U s) hfin
      have hcard : (Set.range (fun k => (f k).val)).ncard = K.length := by
        rw [Set.ncard_range_of_injective (show Function.Injective (fun k => (f k).val) from
          Subtype.val_injective.comp f.injective), Nat.card_fin]
      rw [hslot, hcard] at hn
      exact auxiliaryGasEnlargedWindow_contains_originalSlotTube U s h₃ β L hL R hR
        g hlow B hB d j (hlen.trans hn) K hφ f hslot hcode hq

private theorem auxiliaryMatchingSurface_mem_of_sharedTile
    {n a b : ℕ+} (M N : PeriodicHoneycombMatching (diagonalLattice n a b))
    (e : HexVertex × HexVertex) (he : e ∈ surfacePlaquetteImage (matchingSurface M))
    (hcode : projectPeriodicTile n a b e ∈
      projectPeriodicTile n a b '' surfacePlaquetteImage (matchingSurface N)) :
    e ∈ surfacePlaquetteImage (matchingSurface N) := by
  obtain ⟨f, hf, hfe⟩ := hcode
  rw [matchingSurface_image] at he hf ⊢
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := hf
  have hq : quotientHex (diagonalLattice n a b) (blackVertex q) =
      quotientHex (diagonalLattice n a b) (blackVertex p) := congrArg Prod.fst hfe
  have ho : N.val (blackVertex q) = M.val (blackVertex p) := by
    have hh := congrArg Prod.snd hfe
    change edgeOrientation (blackVertex q) (N.mate (blackVertex q)) =
      edgeOrientation (blackVertex p) (M.mate (blackVertex p)) at hh
    change edgeOrientation (blackVertex q)
      (whiteVertex (honeycombNeighborCoord q (N.val (blackVertex q)))) =
      edgeOrientation (blackVertex p)
        (whiteVertex (honeycombNeighborCoord p (M.val (blackVertex p)))) at hh
    simpa only [edgeOrientation_blackNeighbor] using hh
  have hv : N.val (blackVertex p) = M.val (blackVertex p) :=
    (N.property.1 _ _ hq.symm).trans ho
  exact ⟨p, Prod.ext rfl (congrArg (lozengeNeighbor (blackVertex p)) hv)⟩

/-- On the actual low-cost window of an auxiliary gas term, the closure
of every originating retained row is unchanged in any other matching
containing that window. The statement is in the common diagonal torus and
applies to winding tubes as well as embedded ones. -/
theorem auxiliaryGasOriginalTube_eq_in_containing_matching
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryGasCost U s g <
      ((auxiliaryNormalizedGasData U s 0).pattern g).card)
    (J : StraightRow) (hlen : L ≤ J.length) (hJ : AuxiliaryGasOriginalIncidenceRow U s g J) :
    let S := U.sectorEquiv s
    let Φ := surfacePlaquetteImage (auxiliaryReference S)
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    (J.tiles : Set _) ⊆ Φ →
    ∀ (M : HoneycombTorusMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)),
      (((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)) ⊆ canonicalMatchingTiles M →
      let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding M
      projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S')) J R =
        projectedTube S.n S.Θ₁ S.Θ₂ Φ J R := by
  intro S Φ ref Q hΦ M hM S'
  let W := ((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)
  let Ψ := surfacePlaquetteImage (auxiliaryReference S')
  let proj := projectPeriodicTile S.n S.Θ₁ S.Θ₂
  have hΨ : (W : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ⊆ proj '' Ψ := by
    have he : proj '' Ψ = (canonicalMatchingTiles M : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) :=
      auxiliaryReference_tileImage S'
    rw [he]
    exact hM
  have hW : projectedTube S.n S.Θ₁ S.Θ₂ Φ J R ⊆ (W : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) := by
    have he : (W : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) =
        (auxiliaryGasPatternTiles U s 0 g : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) ∪
          {q | ∃ K : StraightRow, L ≤ K.length ∧ AuxiliaryGasOriginalIncidenceRow U s g K ∧
            (K.tiles : Set _) ⊆ Φ ∧ q ∈ projectedTube S.n S.Θ₁ S.Θ₂ Φ K R} :=
      auxiliaryGasEnlargedWindow_tiles_eq_raw_union_originalTubes U s h₃ β L hL R hR g hlow
    rw [he]
    intro q hq
    exact Or.inr ⟨J, hlen, hJ, hΦ, hq⟩
  let common : Set (HexVertex × HexVertex) := {e | e ∈ Φ ∧ proj e ∈ W}
  have hcommon : common ⊆ Ψ := by
    rintro e ⟨he, hq⟩
    exact auxiliaryMatchingSurface_mem_of_sharedTile S.planeMatching S'.planeMatching e he (hΨ hq)
  have hclose : tilingClosure Φ (rowBallUnion J R) ⊆ common := by
    intro e he
    exact ⟨he.1, hW ⟨e, he, rfl⟩⟩
  change proj '' tilingClosure Ψ (rowBallUnion J R) = proj '' tilingClosure Φ (rowBallUnion J R)
  exact congrArg (Set.image proj) (tilingClosure_eq_of_subset_commonSet Φ Ψ common
    (auxiliaryMatchingSurface_perfect S) (auxiliaryMatchingSurface_perfect S')
    (fun _ h => h.1) hcommon (rowBallUnion J R) (rowBallUnion_isOpen J R) hclose)

/-- A retained long row of an actual low-cost gas group reads the
complete owner slice on the common lift. Its projected tube is the same
in any matching containing the enlarged window
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_originalIncidenceRow_anchor_and_copyTube
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryGasCost U s g <
      ((auxiliaryNormalizedGasData U s 0).pattern g).card)
    (J : StraightRow) (hlen : L ≤ J.length) (hJ : AuxiliaryGasOriginalIncidenceRow U s g J) :
    let S := U.sectorEquiv s
    let Λ := diagonalLattice S.n S.Θ₁ S.Θ₂
    let Φ := surfacePlaquetteImage (auxiliaryReference S)
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    ∀ (P : TorusPartialMatching Λ),
      ((quotientHoneycomb Λ).induce P.support).Connected →
      ∀ (root : P.liftSupport),
        (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryGasPatternTiles U s 0 g) : Set _) ⊆
          P.support →
        ∃ (B : AuxiliaryNormalizedBlock S) (d : AuxiliaryOldOwner B.val)
          (j : AuxiliaryOldOwnerSlot B.val d) (f : Fin J.length ↪ ↥ref),
          Sum.inl B ∈ g.support ∧
          (fun q : OrientedReferenceFace =>
            auxiliaryOldIncidenceContact U s (cylOrientedFace (auxiliaryPeriodMap S) q)) ''
            {q ∈ auxiliaryOldOwnerFootprint B.val d |
              IsWBond (P.liftComponent root) q.1 ∧
              auxiliaryOldOwnerSlot B.val d (cylOrientedFace (auxiliaryPeriodMap S) q) = j} =
            Set.range (fun i => (f i).val) ∧
          (∀ i, auxiliaryContactReferenceTile U s (f i) =
            projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile i.val)) ∧
          ∀ (M : HoneycombTorusMatching Λ),
            (((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)) ⊆
              canonicalMatchingTiles M →
            let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding M
            projectedTube S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S')) J R =
              projectedTube S.n S.Θ₁ S.Θ₂ Φ J R := by
  intro S Λ Φ ref Q P hP root hWin
  have hJtiles := auxiliaryGas_originalIncidenceRow_tiles_subset U s g J hJ
  have href : (J.tiles : Set _) ⊆ Φ := by
    apply auxiliaryProjectedRow_subset_reference S J
    intro k
    apply auxiliaryGasPatternTiles_subset U s 0 g
    apply hJtiles
    simp only [projectedPieceTiles, StraightRow.tiles, Finset.mem_image, Finset.mem_range]
    exact ⟨J.tile k.val, ⟨k.val, k.isLt, rfl⟩, rfl⟩
  have hTube := auxiliaryGasOriginalTube_eq_in_containing_matching U s h₃ β L hL R hR
    g hlow J hlen hJ href
  obtain ⟨B, d, j, f, hB, hslot, htile⟩ := hJ
  have hW := auxiliaryGas_historyBlock_window_subset U s 0 g B hB P hWin
  have hread := auxiliaryNormalizedBlock_ownerSlot_readout U s B P hP root hW d j
  refine ⟨B, d, j, f, hB, ?_, htile, hTube⟩
  rw [← Set.image_image, hread, hslot]

end
end TiltedIsing.Impl.RG

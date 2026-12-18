-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorGasRows
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicWitness
import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # The periodic row enlargement on the actual auxiliary matching -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance auxiliaryTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

local instance auxiliaryVerticesFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

theorem auxiliaryMatchingSurface_perfect (S : InterfaceMatchingSector) :
    IsPerfectHoneycombMatching (surfacePlaquetteImage (auxiliaryReference S)) := by
  let M := S.planeMatching
  rw [matchingSurface_image]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact M.adjacent (blackVertex p)
  · intro v
    let a := if v.2 then v else M.mate v
    have hcolor (q : HexVertex) : (M.mate q).2 = !q.2 := by
      rcases q with ⟨p, b⟩
      cases b <;> rfl
    have ha : a.2 = true := by
      by_cases hv : v.2 = true
      · simp [a, hv]
      · have hv' : v.2 = false := Bool.eq_false_iff.mpr hv
        simp [a, hv', hcolor]
    have hb : blackVertex a.1 = a := Prod.ext rfl ha.symm
    refine ⟨(a, M.mate a), ⟨⟨a.1, by
      change (blackVertex a.1, M.mate (blackVertex a.1)) = _
      rw [hb]⟩, ?_⟩, ?_⟩
    · by_cases hv : v.2 = true
      · exact Or.inl (by simp [a, hv])
      · have hv' : v.2 = false := Bool.eq_false_iff.mpr hv
        exact Or.inr (by
          simpa only [a, hv', Bool.false_eq_true, ite_false] using (M.involutive v).symm)
    · rintro _ ⟨⟨p, rfl⟩, hp⟩
      have h : a = blackVertex p := by
        rcases hp with rfl | rfl
        · rfl
        · change (if (M.mate (blackVertex p)).2 = true then M.mate (blackVertex p)
            else M.mate (M.mate (blackVertex p))) = blackVertex p
          rw [hcolor]
          exact M.involutive (blackVertex p)
      rw [h]

theorem auxiliaryReference_tileImage (S : InterfaceMatchingSector) :
    projectPeriodicTile S.n S.Θ₁ S.Θ₂ '' surfacePlaquetteImage (auxiliaryReference S) =
      (canonicalMatchingTiles S.matching : Set _) := by
  let M := S.planeMatching
  let L := diagonalLattice S.n S.Θ₁ S.Θ₂
  have hcode (p : HexCoord) :
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (blackVertex p, M.mate (blackVertex p)) =
        (quotientHex L (blackVertex p), S.matching.orientation (quotientHex L (blackVertex p))) := by
    apply Prod.ext
    · rfl
    · change edgeOrientation (blackVertex p)
        (whiteVertex (honeycombNeighborCoord p (M.val (blackVertex p)))) = _
      rw [edgeOrientation_blackNeighbor]
      rfl
  rw [matchingSurface_image]
  ext q
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [hcode, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    obtain ⟨p, hp⟩ := QuotientAddGroup.mk_surjective v.1
    have hb := (Finset.mem_filter.mp hv).2
    have he : quotientHex L (blackVertex p) = v := Prod.ext hp hb.symm
    exact ⟨_, ⟨p, rfl⟩, by rw [hcode, he]⟩

/-- A row whose projected tiles belong to the matching lifts into its
actual reference tiling. -/
theorem auxiliaryProjectedRow_subset_reference (S : InterfaceMatchingSector)
    (J : StraightRow) (hJ : ∀ k : Fin J.length, projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) ∈
      canonicalMatchingTiles S.matching) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S) := by
  let M := S.planeMatching
  let L := diagonalLattice S.n S.Θ₁ S.Θ₂
  rw [matchingSurface_image]
  intro e he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  let p := J.start + k • rowStep J.orientation J.direction
  have hc := (canonicalMatchingTiles_spec S.matching _ (hJ ⟨k, Finset.mem_range.mp hk⟩)).2
  change edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p J.orientation)) =
    S.matching.orientation (quotientHex L (blackVertex p)) at hc
  rw [edgeOrientation_blackNeighbor] at hc
  refine ⟨p, ?_⟩
  change (blackVertex p, whiteVertex (honeycombNeighborCoord p (M.val (blackVertex p)))) =
    (blackVertex p, whiteVertex (honeycombNeighborCoord p J.orientation))
  rw [hc]
  rfl

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "G" => auxiliaryNormalizedGasData U s 0
local notation "Φ" => surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s))

/-- Every projected tile of an actual original-owner row belongs to the
unenlarged marked gas support (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_originalIncidenceRow_tiles_subset
    (g : (G).Config) (J : StraightRow) (hJ : AuxiliaryGasOriginalIncidenceRow U s g J) :
    projectedPieceTiles (S₀).n (S₀).Θ₁ (S₀).Θ₂ (.inr J) ⊆ auxiliaryGasPatternTiles U s 0 g := by
  obtain ⟨B, d, j, f, hB, hslot, htile⟩ := hJ
  intro t ht
  change t ∈ J.tiles.image (projectPeriodicTile _ _ _) at ht
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  let a : Fin J.length := ⟨k, Finset.mem_range.mp hk⟩
  rw [← htile a]
  have hf : (f a).val ∈ (G).pattern g := by
    have h := Set.mem_range_self (f := fun k => (f k).val) a
    rw [← hslot] at h
    obtain ⟨q, hq, hqa⟩ := h
    let X := B.val
    let K : Finset (AuxiliaryHistoryBaseComponent X) := Finset.univ
    have hqOld : q ∈ ⋃ D ∈ K, cylOrientedFace (auxiliaryPeriodMap S₀) ''
        (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects D).1 := by
      rw [auxiliaryHistory_blockOldFaces_eq_ownerUnion X K]
      exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hq.1⟩⟩
    obtain ⟨D, hD, hqD⟩ := Set.mem_iUnion₂.mp hqOld
    have hqExpanded : q ∈ auxiliaryHistoryExpandedFaces X :=
      Finset.mem_biUnion.mpr ⟨D, hD, auxiliaryHistoryExpandedFootprint_contains_old X D hqD⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨Sum.inl B, hB, ?_⟩
    change (f a).val ∈ auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces X)
    exact Finset.mem_image.mpr ⟨q, hqExpanded, hqa⟩
  exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hf)

/-- The projected tube of an actual retained row is connected and meets
the raw gas support in the same matching torus (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_originalIncidenceRow_projectedTube
    (g : (G).Config) (J : StraightRow) (hJ : AuxiliaryGasOriginalIncidenceRow U s g J)
    (hlen : 0 < J.length) (R : ℝ) (hR : 2 ≤ R) :
    ∃ W : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂),
      (W : Set _) = projectedTube (S₀).n (S₀).Θ₁ (S₀).Θ₂ Φ J R ∧
      ((honeycombTorus (S₀).n (S₀).Θ₁ (S₀).Θ₂).induce
        (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ W : Set _)).Connected ∧
      ∃ v ∈ periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ W,
        v ∈ periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ (auxiliaryGasPatternTiles U s 0 g) := by
  let S := U.sectorEquiv s
  let F := projectedTube_finite S.n S.Θ₁ S.Θ₂ Φ
    (auxiliaryMatchingSurface_perfect S) J hR
  let W := F.toFinset
  let q := projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile 0)
  have hJsub := auxiliaryGas_originalIncidenceRow_tiles_subset U s g J hJ
  have ht (k : Fin J.length) : J.tile k.val ∈ J.tiles :=
    Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
  have hproj (k : Fin J.length) :
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ (J.tile k.val) ∈ auxiliaryGasPatternTiles U s 0 g :=
    hJsub (Finset.mem_image_of_mem _ (ht k))
  have hφ : (J.tiles : Set _) ⊆ Φ :=
    auxiliaryProjectedRow_subset_reference S J
      (fun k => auxiliaryGasPatternTiles_subset U s 0 g (hproj k))
  have hqW : q ∈ W := F.mem_toFinset.mpr
    ⟨J.tile 0, J.tiles_subset_straightTube Φ hφ hR (ht ⟨0, hlen⟩), rfl⟩
  refine ⟨W, F.coe_toFinset, projectedTube_connected S.n S.Θ₁ S.Θ₂ Φ
    (auxiliaryMatchingSurface_perfect S) J hlen hR, ?_⟩
  refine ⟨q.1, (mem_periodicPatternSupport_iff _ _ _ W _).mpr ⟨q, hqW, Or.inl rfl⟩, ?_⟩
  exact (mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨q, hproj ⟨0, hlen⟩, Or.inl rfl⟩

/-- Enlarge an actual auxiliary gas footprint by applying the periodic tube
construction to its retained rows. The resulting finite tile window contains
the raw gas support and belongs to the same matching (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_retainedEnlargement
    (hS : AuxiliarySectorVerticalActive S₀) (g : (G).Config)
    (L : ℕ) (hL : 2 ≤ L) (β R : ℝ) (hR : 2 ≤ R) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → StraightRow) (W : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)),
      (∀ i, L ≤ (J i).length ∧ AuxiliaryGasOriginalIncidenceRow U s g (J i) ∧
        ((J i).tiles : Set _) ⊆ Φ ∧
        Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _)) ∧
      (W : Set (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)) = periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂ Φ
        (auxiliaryGasPatternTiles U s 0 g) (fun i => .inr (J i)) L R ∧
      auxiliaryGasPatternTiles U s 0 g ⊆ W ∧ W ⊆ canonicalMatchingTiles (S₀).matching ∧
      (0 < β → interfaceHistoryBudget β * auxiliaryGasCost U s g < ((G).pattern g).card →
        ((periodicRowRemainder (S₀).n (S₀).Θ₁ (S₀).Θ₂ (auxiliaryGasPatternTiles U s 0 g)
          (fun i => .inr (J i)) L).card : ℝ) ≤
            max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) *
              (((G).pattern g).card : ℝ) / interfaceHistoryBudget β) ∧
      ((G).Valid g → ∑ i : ι, (J i).length ≤ 75 * ((G).pattern g).card) ∧
      AuxiliaryGasCoversLongIncidences U s g L J := by
  obtain ⟨ι, hι, J, f, V, hlen, htile, hV, _, hbudget, hmass, hall⟩ := auxiliaryGas_retainedRowCover U s hS g L hL β
  let : Fintype ι := hι
  let pieces : ι → StackCoverPiece := fun i => .inr (J i)
  let T := auxiliaryGasPatternTiles U s 0 g
  let A := periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂ Φ T pieces L R
  have hrows (i : ι) : ((J i).tiles : Set _) ⊆ Φ :=
    auxiliaryProjectedRow_subset_reference S₀ (J i) fun k =>
      auxiliaryGasPatternTiles_subset U s 0 g
        (auxiliaryGas_originalIncidenceRow_tiles_subset U s g (J i) (hlen i).2
          (Finset.mem_image_of_mem _
            (Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩)))
  have hpieces (i : ι) (J' : StraightRow) (h : pieces i = .inr J') :
      (J'.tiles : Set _) ⊆ Φ := Sum.inr.inj h ▸ hrows i
  have hinj (i : ι) :
      Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _) := by
    rintro e he e' he' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
    let a' : Fin (J i).length := ⟨a, Finset.mem_range.mp ha⟩
    let b' : Fin (J i).length := ⟨b, Finset.mem_range.mp hb⟩
    have heq : a' = b' := (f i).injective ((auxiliaryContactReferenceTile U s).injective
      ((htile i a').trans (h.trans (htile i b').symm)))
    exact congrArg (fun k : Fin (J i).length => (J i).tile k.val) heq
  have hA : A.Finite := periodicStackEnlargement_finite _ _ _ _
    (auxiliaryMatchingSurface_perfect S₀) T pieces L hR
  refine ⟨ι, hι, J, hA.toFinset, fun i => ⟨(hlen i).1, (hlen i).2, hrows i, hinj i⟩,
    hA.coe_toFinset, ?_, ?_, ?_, hmass, hall⟩
  · intro t ht
    apply hA.mem_toFinset.mpr
    exact subset_periodicStackEnlargement _ _ _ _ T pieces L hR hpieces ht
  · intro t ht
    have hT : (T : Set (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)) ⊆ projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ '' Φ := by
      rw [auxiliaryReference_tileImage]
      exact auxiliaryGasPatternTiles_subset U s 0 g
    have hm := periodicStackEnlargement_subset_tiling _ _ _ _ T pieces L R hT
      (hA.mem_toFinset.mp ht)
    rw [auxiliaryReference_tileImage] at hm
    exact hm
  · intro hβ hlow
    let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S₀)
    let D := ((G).pattern g \ V).subtype (· ∈ Ref)
    let code := auxiliaryContactReferenceTile U s
    let old := (retainedRows pieces L).biUnion
      (fun i => projectedPieceTiles (S₀).n (S₀).Θ₁ (S₀).Θ₂ (pieces i))
    have hold (q : ↥Ref) (hq : q.val ∈ V) : code q ∈ old := by
      obtain ⟨i, k, he⟩ := Set.mem_iUnion.mp (hV ▸ (Finset.mem_coe.mpr hq))
      have he' : f i k = q := Subtype.ext he
      have hi : i ∈ retainedRows pieces L := by
        simpa [retainedRows, pieces] using (hlen i).1
      apply Finset.mem_biUnion.mpr
      refine ⟨i, hi, ?_⟩
      rw [← he', htile i k]
      change projectPeriodicTile _ _ _ ((J i).tile k.val) ∈
        projectedPieceTiles _ _ _ (.inr (J i))
      unfold projectedPieceTiles
      apply Finset.mem_image_of_mem
      exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
    have hsub : periodicRowRemainder (S₀).n (S₀).Θ₁ (S₀).Θ₂ T pieces L ⊆ D.map code := by
      intro t ht
      change t ∈ T \ old at ht
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hm
      apply Finset.mem_map_of_mem
      exact Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_subtype.mp hq, fun h => hn (hold q h)⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map] at hcard
    have hle : D.card ≤ ((G).pattern g \ V).card := by
      rw [Finset.card_subtype]
      exact Finset.card_filter_le _ _
    exact (by exact_mod_cast hcard.trans hle :
      ((periodicRowRemainder (S₀).n (S₀).Θ₁ (S₀).Θ₂ T pieces L).card : ℝ) ≤
        (((G).pattern g \ V).card : ℝ)).trans (hbudget hβ hlow)

end
end TiltedIsing.Impl.RG

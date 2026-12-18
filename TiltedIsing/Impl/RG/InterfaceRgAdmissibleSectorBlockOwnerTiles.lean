-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockNormalization
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternTransport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRows
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerMultiplicity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestriction
import TiltedIsing.Impl.RG.CanonicalMatchingSupport
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockExpandedOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockCopyInjective
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryProjection
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.HmsosRgGeometricLift
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure
public import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijectionQuotient
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Diagonal tile readout of copied original-owner footprints -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open scoped Classical

private theorem ownerTile_shift {n a b : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n a b))
    (u : Cube) (hu : diagProj u = 0) (l : diagonalLattice n a b)
    (f : OrientedReferenceFace) :
    projectPeriodicTile n a b (plaquetteEdge (interfaceTranslateBond
      (u + matchingPeriodHom M l) f.1).1 f.1.2) =
      projectPeriodicTile n a b (plaquetteEdge f.1.1 f.1.2) := by
  change projectPeriodicTile n a b (plaquetteEdge (f.1.1 + (u + matchingPeriodHom M l)) f.1.2) = _
  rw [plaquetteEdge_translate, diagProj_add', hu, zero_add, diagProj_matchingPeriodHom]
  have h : (plaquetteEdge f.1.1 f.1.2).1.2 = true := by
    rcases f with ⟨⟨c, j⟩, tag⟩
    fin_cases j <;> rfl
  exact projectPeriodicTile_translate_period l.val l.property _ h

private theorem ownerTiles_transfer {n a b : ℕ+}
    (M N : PeriodicHoneycombMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (root : P.liftSupport) (i : Fin 3) (A D : Cube) (ht : diagProj (A - D) = 0)
    {ρ ρ' σ σ' : Cube → Bool}
    (hp : CylPeriodic (matchingPeriodHom M) ρ)
    (hσ : CylPeriodic (matchingPeriodHom M) σ)
    (hσ' : CylPeriodic (matchingPeriodHom N) σ')
    (V : Set (CylAxisSquareTorus (matchingPeriodHom M) i))
    (V' : Set (CylAxisSquareTorus (matchingPeriodHom N) i))
    (anchored : Cube → Prop)
    (hsupport : ∀ f ∈ axisReferenceFootprint i ρ
        (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i V)) ∩ orientedReferenceFaces σ,
      ∀ v ∈ projectedPlaquetteTriangles f.1, quotientHex (diagonalLattice n a b) v ∈ P.support)
    (hforward : ∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      f ∈ axisReferenceFootprint i ρ (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i V)) →
      (interfaceTranslateBond (A - D) f.1, f.2) ∈
        axisReferenceFootprint i ρ' (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i V')))
    (hback : AuxiliaryOwnerFootprintPullback M N (P.liftComponent root) i A D ρ ρ'
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i V))
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i V')) anchored)
    (href : ∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      (f ∈ orientedReferenceFaces σ ↔
        (interfaceTranslateBond (A - D) f.1, f.2) ∈ orientedReferenceFaces σ')) :
    let tile (f : OrientedReferenceFace) := projectPeriodicTile n a b (plaquetteEdge f.1.1 f.1.2)
    let F := axisReferenceFootprint i ρ
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom M) i V)) ∩ orientedReferenceFaces σ
    let F' := axisReferenceFootprint i ρ'
      (nbhd2 (cylAxisSupportLift (matchingPeriodHom N) i V')) ∩ orientedReferenceFaces σ'
    ∀ j : Fin 3,
      tile '' {f ∈ F | f.1.2 = j} ⊆ tile '' {f ∈ F' | f.1.2 = j} ∧
      (j = i ∨ matchingPeriodHom M = matchingPeriodHom N →
        tile '' {f ∈ F' | f.1.2 = j} ⊆ tile '' {f ∈ F | f.1.2 = j}) := by
  intro tile F F' j
  constructor
  · rintro _ ⟨f, ⟨hf, hj⟩, rfl⟩
    obtain ⟨l, _, hW⟩ := supportedFace_lifts M P hP root f (hsupport f hf)
    let q : OrientedReferenceFace := (interfaceTranslateBond (matchingPeriodHom M l) f.1, f.2)
    let q' : OrientedReferenceFace := (interfaceTranslateBond (A - D) q.1, q.2)
    have hq : q ∈ F :=
      ⟨axisFootprint_shift_mem i hp l V f hf.1, orientedFace_shift_mem hσ l f hf.2⟩
    refine ⟨q', ⟨⟨hforward q hW hq.1, (href q hW).mp hq.2⟩, hj⟩, ?_⟩
    change tile (interfaceTranslateBond (A - D)
      (interfaceTranslateBond (matchingPeriodHom M l) f.1), f.2) = tile f
    rw [interfaceTranslateBond_add, add_comm (matchingPeriodHom M l)]
    exact ownerTile_shift M (A - D) ht l f
  · rintro hj _ ⟨f, ⟨hf, hjf⟩, rfl⟩
    obtain ⟨l, q, hqW, hq, he⟩ := hback f hf.1
      (hj.elim (fun h => Or.inr (Or.inl (hjf.trans h))) Or.inl)
    let q' : OrientedReferenceFace := (interfaceTranslateBond (A - D) q.1, q.2)
    have hshift : (interfaceTranslateBond (matchingPeriodHom N l) q'.1, q'.2) = f := by
      simpa only [q', interfaceTranslateBond_add] using he
    have hq' : q' ∈ orientedReferenceFaces σ' := by
      have h := orientedFace_shift_mem hσ' (-l) f hf.2
      rw [← hshift] at h
      simpa only [map_neg, interfaceTranslateBond_add, add_neg_cancel, interfaceTranslateBond_zero] using h
    refine ⟨q, ⟨⟨hq, (href q hqW).mpr hq'⟩, ?_⟩, ?_⟩
    · exact (congrArg (fun g : OrientedReferenceFace => g.1.2) he).trans hjf
    · rw [← he]
      exact (ownerTile_shift N (A - D) ht l q).symm

/-- Project the old reference faces of a history owner with the indicated
face normal into the common diagonal torus. -/
def auxiliaryOldOwnerDirectionTiles {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryOldOwner X) (j : Fin 3) :
    Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂
    (plaquetteEdge f.1.1 f.1.2)) '' {f ∈ auxiliaryOldOwnerFootprint X d | f.1.2 = j}

private theorem ownerFootprint_inter_reference (i : Fin 3) (ρ : Cube → Bool) (V : Set Square) :
    axisReferenceFootprint i ρ V ∩ orientedReferenceFaces ρ = axisReferenceFootprint i ρ V :=
  Set.inter_eq_left.mpr fun _ h => h.1

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Pair owners by their sorting stage and compare their projected reference
tiles by face direction. Sorting dots agree in both cylinders. -/
def AuxiliaryOldOwnerDirectionTilesAgree {S : InterfaceMatchingSector}
    (N : HoneycombTorusMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (Y : AuxiliaryInterfaceHistory S)
    (X : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N)) :
    Prop :=
  let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
  ∃ (e₀ : CylHistoryOuterDefect Y.history.lower ≃ CylHistoryOuterDefect X.history.lower)
    (e₁ : CylHistoryInnerDefect Y.history.lower ≃ CylHistoryInnerDefect X.history.lower)
    (e₂ : ↥Y.history.verticalDefects ≃ ↥X.history.verticalDefects),
    let e : AuxiliaryOldOwner Y ≃ AuxiliaryOldOwner X :=
      Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂
    ∀ (d : AuxiliaryOldOwner Y) (j : Fin 3),
      let i : Fin 3 := d.elim (fun d' => d'.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
      @auxiliaryOldOwnerDirectionTiles S Y d j ⊆ @auxiliaryOldOwnerDirectionTiles S' X (e d) j ∧
      (j = i ∨ auxiliaryPeriodMap S = auxiliaryPeriodMap S' →
        @auxiliaryOldOwnerDirectionTiles S' X (e d) j ⊆ @auxiliaryOldOwnerDirectionTiles S Y d j)

private theorem ownerDirectionTiles_copy
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      AuxiliaryStageCopySupport N' W A D φ B.val.history.lower.intermediate
        X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ B.val.history.lower.finalSurface
        X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ B.val.history.interface X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      AuxiliaryOldOwnerDirectionTilesAgree N B.val X := by
  intro N₀ N' a b A D W φ
  obtain ⟨X, hT, hS, hI, hE, href, ⟨e₀, h₀⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ :=
    auxiliaryGas_historyBlock_copy_ownerFootprints U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have ht : diagProj (A - D) = 0 := by simp [A, D, diagProj, Prod.sub_def]
  have supported (d : AuxiliaryOldOwner B.val) (f : OrientedReferenceFace)
      (hf : f ∈ auxiliaryOldOwnerFootprint B.val d) (href : f ∈ orientedReferenceFaces φ)
      (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles f.1) : quotientHex Λ v ∈ P.support :=
    hW (auxiliaryNormalizedBlock_oldFace_in_window U s B d f href ⟨f, hf, rfl⟩ hv)
  have hp := auxiliaryReference_periodic S₀
  have hp' := auxiliaryReference_periodic N₀
  refine ⟨X, hT, hS, hI, hE, ?_⟩
  unfold AuxiliaryOldOwnerDirectionTilesAgree
  dsimp only
  refine ⟨e₀, e₁, e₂, ?_⟩
  intro d j
  rcases d with (d | d) | d
  · have h := ownerTiles_transfer (S₀).planeMatching N' P hP root 0 A D ht hp hp hp'
      d.val.support (e₀ d).val.support _
      (fun f hf => supported (.inl (.inl d)) f hf.1 hf.2)
      (h₀ d).1.1 (h₀ d).1.2.1 href j
    rw [ownerFootprint_inter_reference, ownerFootprint_inter_reference] at h
    exact h
  · exact ownerTiles_transfer (S₀).planeMatching N' P hP root 1 A D ht
      B.val.history.lower.intermediatePeriodic.1 hp hp'
      d.val.support (e₁ d).val.support _
      (fun f hf => supported (.inl (.inr d)) f hf hf.2)
      (h₁ d).1.1 (h₁ d).1.2.1 href j
  · have h := ownerTiles_transfer (S₀).planeMatching N' P hP root 2 A D ht hp hp hp'
      d.val.support (e₂ d).val.support _
      (fun f hf => supported (.inr d) f hf.1 hf.2)
      (h₂ d).1.1 (h₂ d).1.2.1 href j
    rw [ownerFootprint_inter_reference, ownerFootprint_inter_reference] at h
    exact h

/-- The projected old reference tiles of all base components, before
closing the changed-cube projections in the reference tiling. -/
def auxiliaryBlockOldTiles {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂
    (plaquetteEdge f.1.1 f.1.2)) ''
    (⋃ C : AuxiliaryHistoryBaseComponent X,
      (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1)

private theorem auxiliaryBlockOldTiles_eq_ownerTiles {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    auxiliaryBlockOldTiles X = ⋃ d : AuxiliaryOldOwner X, ⋃ j : Fin 3,
      auxiliaryOldOwnerDirectionTiles X d j := by
  ext q
  simp only [auxiliaryBlockOldTiles, auxiliaryOldOwnerDirectionTiles, Set.mem_image,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨C, hC⟩, rfl⟩
    rw [auxiliaryHistory_baseFootprint_eq_originalOwners X C] at hC
    simp only [Set.mem_union, Set.mem_iUnion] at hC
    rcases hC with (⟨d, _, hd⟩ | ⟨d, _, hd⟩) | ⟨d, _, hd⟩
    · exact ⟨.inl (.inl d), f.1.2, f, ⟨hd, rfl⟩, rfl⟩
    · exact ⟨.inl (.inr d), f.1.2, f, ⟨hd, rfl⟩, rfl⟩
    · exact ⟨.inr d, f.1.2, f, ⟨hd, rfl⟩, rfl⟩
  · rintro ⟨d, j, f, ⟨hd, _⟩, rfl⟩
    refine ⟨f, ⟨auxiliaryOldOwnerComponent X d, ?_⟩, rfl⟩
    rw [auxiliaryHistory_baseFootprint_eq_originalOwners]
    simp only [Set.mem_union, Set.mem_iUnion]
    rcases d with (d | d) | d
    · exact Or.inl (Or.inl ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hd⟩)
    · exact Or.inl (Or.inr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hd⟩)
    · exact Or.inr ⟨d, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hd⟩

/-- When the period maps agree, the paired original-owner tile sets give
equality of the full projected old footprint. -/
theorem AuxiliaryOldOwnerDirectionTilesAgree.oldTiles_eq {S : InterfaceMatchingSector}
    (N : HoneycombTorusMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (Y : AuxiliaryInterfaceHistory S)
    (X : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (hagrees : AuxiliaryOldOwnerDirectionTilesAgree N Y X)
    (hperiod : auxiliaryPeriodMap S =
      auxiliaryPeriodMap (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N)) :
    @auxiliaryBlockOldTiles S Y =
      @auxiliaryBlockOldTiles (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N) X := by
  obtain ⟨e₀, e₁, e₂, htiles⟩ := hagrees
  let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
  rw [auxiliaryBlockOldTiles_eq_ownerTiles Y, auxiliaryBlockOldTiles_eq_ownerTiles X]
  let e : AuxiliaryOldOwner Y ≃ AuxiliaryOldOwner X :=
    Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂
  ext q
  change (q ∈ ⋃ d : AuxiliaryOldOwner Y, ⋃ j : Fin 3, @auxiliaryOldOwnerDirectionTiles S Y d j) ↔
    (q ∈ ⋃ d : AuxiliaryOldOwner X, ⋃ j : Fin 3, @auxiliaryOldOwnerDirectionTiles S' X d j)
  constructor
  · intro hq
    obtain ⟨d, j, hd⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨e d, j, (htiles d j).1 hd⟩
  · intro hq
    obtain ⟨d, j, hd⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨d, rfl⟩ := e.surjective d
    exact Set.mem_iUnion₂.mpr ⟨d, j, (htiles d j).2 (Or.inr hperiod) hd⟩

/-- The union of the three actual stage changes, projected onto the
diagonal torus as elementary triangles. -/
def auxiliaryBlockChangedTriangles {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    Set (QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂)) :=
  let project := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂)
  let φ := auxiliaryReference S
  project '' projectCubeSet {c | X.history.lower.intermediate c ≠ φ c} ∪
    project '' projectCubeSet {c | X.history.lower.finalSurface c ≠ φ c} ∪
    project '' projectCubeSet {c | X.history.interface c ≠ φ c}

/-- The torus tiles in the expanded footprint of the whole block. -/
def auxiliaryBlockExpandedTiles {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S) :
    Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂
    (plaquetteEdge f.1.1 f.1.2)) '' (⋃ C : AuxiliaryHistoryBaseComponent X,
      cylInterfaceExpandedFootprint X.history C)

private theorem referenceFaceTile_mem {S : InterfaceMatchingSector} (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (auxiliaryReference S)) :
    projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2) ∈ canonicalMatchingTiles S.matching := by
  obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S) f hf
  rw [← Finset.mem_coe]
  rw [← auxiliaryReference_tileImage S]
  exact ⟨_, ⟨⟨f.1, hface⟩, rfl⟩, rfl⟩

private theorem faceTile_has_triangle {S : InterfaceMatchingSector} (f : OrientedReferenceFace)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    let q := projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2)
    let v' := quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) v
    v' = q.1 ∨ v' = quotientNeighbor _ q.1 q.2 := by
  intro q v'
  have hm : v' ∈ periodicTileEdge S.n S.Θ₁ S.Θ₂ q := by
    rw [periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
    have hv' := (mem_projectedPlaquetteTriangles_iff _ _).mp hv
    simp only [v', Sym2.map_mk, Sym2.mem_iff]
    exact hv'.imp (congrArg (quotientHex _)) (congrArg (quotientHex _))
  simpa only [periodicTileEdge, Sym2.mem_iff] using hm

private theorem ownerChange_stageChange {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (h₃ : AuxiliarySectorVerticalActive S) (C : AuxiliaryHistoryBaseComponent X) (c : Cube)
    (hc : auxiliaryRestrictedStageChange X C c) :
    X.history.lower.intermediate c ≠ auxiliaryReference S c ∨
      X.history.lower.finalSurface c ≠ auxiliaryReference S c ∨
      X.history.interface c ≠ auxiliaryReference S c := by
  let H := X.history.lower
  rcases (auxiliaryRestrictedStageChanges_iff_owner X h₃ C c).mp hc with
    ⟨d, _, hd⟩ | ⟨d, _, hd⟩ | ⟨d, _, hd⟩
  · left
    rw [H.intermediateIsPatch]
    exact cyl_patch_changed_spin_of_member _ H.outerSeparated d.val d.property c hd
  · have hs : H.finalSurface c ≠ H.intermediate c := by
      rw [H.finalIsPatch]
      exact cyl_patch_changed_spin_of_member _ H.innerSeparated d.val d.property c hd
    by_cases ht : H.intermediate c = auxiliaryReference S c
    · exact Or.inr (Or.inl (ht ▸ hs))
    · exact Or.inl ht
  · have hi : X.history.interface c ≠ H.finalSurface c := by
      rw [X.history.interfaceIsPatch]
      exact cyl_patch_changed_spin_of_member _ X.history.verticalSeparated d.val d.property c hd
    by_cases hs : H.finalSurface c = auxiliaryReference S c
    · exact Or.inr (Or.inr (hs ▸ hi))
    · exact Or.inr (Or.inl hs)

private theorem blockExpandedTile_old_or_changed {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    {q : PeriodicTile S.n S.Θ₁ S.Θ₂} (hq : q ∈ auxiliaryBlockExpandedTiles X) :
    q ∈ canonicalMatchingTiles S.matching ∧
      (q ∈ auxiliaryBlockOldTiles X ∨
        ∃ v ∈ auxiliaryBlockChangedTriangles X,
          v = q.1 ∨ v = quotientNeighbor _ q.1 q.2) := by
  obtain ⟨f, hf, rfl⟩ := hq
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
  rw [auxiliaryExpandedFootprint_eq] at hC
  obtain ⟨href, v, hvf, hv⟩ := hC
  refine ⟨referenceFaceTile_mem f href, ?_⟩
  rcases hv with ⟨g, hg, hvg⟩ | ⟨c, hc, hvc⟩
  · left
    have hvg' : v ∈ projectedPlaquetteTriangles g.1 :=
      (mem_projectedPlaquetteTriangles_iff _ _).mpr hvg
    have heg := canonicalMatchingTiles_eq_of_commonTriangle S.matching _ _
      (referenceFaceTile_mem g (cylInterfaceBaseFootprintComponents_subset _ _ C hg))
      (referenceFaceTile_mem f href) _
      (faceTile_has_triangle (S := S) g hvg') (faceTile_has_triangle (S := S) f hvf)
    exact ⟨g, Set.mem_iUnion.mpr ⟨C, hg⟩, heg⟩
  · right
    refine ⟨quotientHex _ v, ?_, faceTile_has_triangle (S := S) f hvf⟩
    rcases ownerChange_stageChange X h₃ C c hc with hc | hc | hc
    · exact Or.inl (Or.inl ⟨v, ⟨c, hc, hvc⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, ⟨c, hc, hvc⟩, rfl⟩)
    · exact Or.inr ⟨v, ⟨c, hc, hvc⟩, rfl⟩

private theorem blockOldTiles_subset_expanded {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) :
    auxiliaryBlockOldTiles X ⊆ auxiliaryBlockExpandedTiles X := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty f.1
  refine ⟨f, Set.mem_iUnion.mpr ⟨C, ?_⟩, rfl⟩
  rw [auxiliaryExpandedFootprint_eq]
  exact ⟨cylInterfaceBaseFootprintComponents_subset _ _ C hC, v, hv,
    Or.inl ⟨f, hC, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩⟩

private theorem blockExpanded_has_changedTriangle {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) {v : QuotientHexVertex (diagonalLattice S.n S.Θ₁ S.Θ₂)}
    (hv : v ∈ auxiliaryBlockChangedTriangles X) :
    ∃ q ∈ auxiliaryBlockExpandedTiles X, q ∈ canonicalMatchingTiles S.matching ∧
      (v = q.1 ∨ v = quotientNeighbor _ q.1 q.2) := by
  have changed (σ : Cube → Bool)
      (hs : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
      (hv : v ∈ quotientHex (diagonalLattice S.n S.Θ₁ S.Θ₂) '' projectCubeSet {c | σ c ≠ auxiliaryReference S c}) :
      ∃ q ∈ auxiliaryBlockExpandedTiles X, q ∈ canonicalMatchingTiles S.matching ∧
        (v = q.1 ∨ v = quotientNeighbor _ q.1 q.2) := by
    obtain ⟨w, ⟨c, hc, hw⟩, rfl⟩ := hv
    obtain ⟨f, hf, hwf⟩ := auxiliaryReference_covers_triangle S w
    obtain ⟨C, hC⟩ := auxiliaryHistory_stageChange_mem_expandedFootprint X σ hs c hc hf hwf hw
    change cylOrientedFace (auxiliaryPeriodMap S) f ∈ (auxiliaryHistoryExpandedFootprint X C : Set _) at hC
    rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hC
    obtain ⟨g, hg, hgf⟩ := hC
    let G := auxiliaryPeriodMap S
    have he : (QuotientAddGroup.mk g.1.1 : Cube ⧸ G.range) =
        QuotientAddGroup.mk f.1.1 := congrArg (fun y : CylOrientedFace G => y.1.1) hgf
    obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hd : g.1.2 = f.1.2 := congrArg (fun y : CylOrientedFace G => y.1.2) hgf
    have hg' : g.1.1 = f.1.1 + G l := by rw [hl]; abel
    have ht : projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge g.1.1 g.1.2) =
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2) := by
      rw [hg', hd]
      simpa only [zero_add, interfaceTranslateBond, G] using ownerTile_shift S.planeMatching 0 rfl l f
    exact ⟨_, ⟨g, Set.mem_iUnion.mpr ⟨C, hg⟩, ht⟩, referenceFaceTile_mem f hf,
      faceTile_has_triangle (S := S) f hwf⟩
  rcases hv with (hv | hv) | hv
  · exact changed _ (Or.inl rfl) hv
  · exact changed _ (Or.inr (Or.inl rfl)) hv
  · exact changed _ (Or.inr (Or.inr rfl)) hv

private theorem auxiliaryBlockExpandedTiles_eq_of_oldTiles_eq {S : InterfaceMatchingSector}
    (N : HoneycombTorusMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (Y : AuxiliaryInterfaceHistory S)
    (X : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (hY : AuxiliarySectorVerticalActive S)
    (hX : AuxiliarySectorVerticalActive (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (hsubset : auxiliaryBlockExpandedTiles Y ⊆ (canonicalMatchingTiles N : Set _))
    (hOld : @auxiliaryBlockOldTiles S Y =
      @auxiliaryBlockOldTiles (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N) X)
    (hChanged : @auxiliaryBlockChangedTriangles S Y =
      @auxiliaryBlockChangedTriangles (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N) X) :
    @auxiliaryBlockExpandedTiles S Y =
      @auxiliaryBlockExpandedTiles (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N) X := by
  let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
  apply Set.Subset.antisymm
  · intro q hq
    rcases (blockExpandedTile_old_or_changed Y hY hq).2 with hq' | ⟨v, hv, hqv⟩
    · exact blockOldTiles_subset_expanded X (hOld ▸ hq')
    · obtain ⟨r, hr, hrN, hrv⟩ := blockExpanded_has_changedTriangle X (hChanged ▸ hv)
      have he := canonicalMatchingTiles_eq_of_commonTriangle N q r (hsubset hq) hrN v hqv hrv
      exact he.symm ▸ hr
  · intro q hq
    obtain ⟨hqN, hq' | ⟨v, hv, hqv⟩⟩ := blockExpandedTile_old_or_changed (S := S') X hX hq
    · exact blockOldTiles_subset_expanded Y (hOld.symm ▸ hq')
    · obtain ⟨r, hr, _, hrv⟩ := blockExpanded_has_changedTriangle Y (hChanged.symm ▸ hv)
      have he := canonicalMatchingTiles_eq_of_commonTriangle N q r hqN (hsubset hr) v hqv hrv
      exact he.symm ▸ hr

/-- Projecting the normalized block's contact footprint gives exactly the
tiles of its expanded history footprint. -/
theorem auxiliaryNormalizedBlockFootprint_tiles
    (B : AuxiliaryNormalizedBlock S₀) :
    auxiliaryBlockExpandedTiles B.val =
      ((auxiliaryNormalizedBlockFootprint U s B).subtype
        (· ∈ interfacePerturbedContactFaces U s (auxiliaryReference S₀))).map
        (auxiliaryContactReferenceTile U s) := by
  classical
  ext tile
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hf
    let v := cylOrientedFace (auxiliaryPeriodMap S₀) f
    have hv : v ∈ auxiliaryHistoryExpandedFootprint B.val C := by
      change v ∈ (auxiliaryHistoryExpandedFootprint B.val C : Set _)
      rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
      exact ⟨f, hC, rfl⟩
    have hE : v ∈ auxiliaryHistoryExpandedFaces B.val := by
      unfold auxiliaryHistoryExpandedFaces
      rw [Finset.mem_biUnion]
      exact ⟨C, Finset.mem_univ _, hv⟩
    let p := (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S₀ f.1)
    have hp : p ∈ auxiliaryNormalizedBlockFootprint U s B := Finset.mem_image_of_mem _ hE
    let q : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
      ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s B.val hp⟩
    obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hC.1
    exact Finset.mem_map.mpr ⟨q, Finset.mem_subtype.mpr hp,
      auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface q
        (Equiv.apply_symm_apply _ _)⟩
  · intro ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨v, hv, hq⟩ := Finset.mem_image.mp (Finset.mem_subtype.mp hq)
    obtain ⟨C, _, hv⟩ := Finset.mem_biUnion.mp hv
    change v ∈ (auxiliaryHistoryExpandedFootprint B.val C : Set _) at hv
    rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hv
    obtain ⟨f, hf, rfl⟩ := hv
    obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hf.1
    have he := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface q
      (by rw [← hq, Equiv.apply_symm_apply]; rfl)
    exact ⟨f, Set.mem_iUnion.mpr ⟨C, hf⟩, he.symm⟩

private theorem auxiliaryBlockExpandedTiles_subset_pattern
    (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support) :
    auxiliaryBlockExpandedTiles B.val ⊆ (auxiliaryGasPatternTiles U s t g : Set _) := by
  classical
  rw [auxiliaryNormalizedBlockFootprint_tiles U s B]
  intro tile ht
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp ht
  have hqg : q.val ∈ (auxiliaryNormalizedGasData U s t).pattern g :=
    Finset.mem_biUnion.mpr ⟨Sum.inl B, hB, Finset.mem_subtype.mp hq⟩
  exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hqg)

/-- Every expanded tile of a supported block survives the copy when the old
owner tiles transfer forward and the changed triangles agree. The destination
matching contains the source term's pattern (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_expandedTiles_subset_of_ownerTiles
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (N : HoneycombTorusMatching Λ)
    (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (X : AuxiliaryInterfaceHistory
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (hOld : AuxiliaryOldOwnerDirectionTilesAgree N B.val X)
    (hChanged : @auxiliaryBlockChangedTriangles S₀ B.val =
      @auxiliaryBlockChangedTriangles
        (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N) X) :
    @auxiliaryBlockExpandedTiles S₀ B.val ⊆
      @auxiliaryBlockExpandedTiles
        (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N) X := by
  let S' := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
  have hOldSub : @auxiliaryBlockOldTiles S₀ B.val ⊆ @auxiliaryBlockOldTiles S' X := by
    obtain ⟨e₀, e₁, e₂, h⟩ := hOld
    let e : AuxiliaryOldOwner B.val ≃ AuxiliaryOldOwner X := Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂
    rw [auxiliaryBlockOldTiles_eq_ownerTiles B.val, auxiliaryBlockOldTiles_eq_ownerTiles X]
    intro q hq
    obtain ⟨d, j, hd⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_iUnion₂.mpr ⟨e d, j, (h d j).1 hd⟩
  intro q hq
  rcases (blockExpandedTile_old_or_changed B.val h₃M hq).2 with hOld | ⟨v, hv, hqv⟩
  · exact blockOldTiles_subset_expanded X (hOldSub hOld)
  · obtain ⟨r, hr, hrN, hrv⟩ := blockExpanded_has_changedTriangle X (hChanged ▸ hv)
    have hqN := hTiles (auxiliaryBlockExpandedTiles_subset_pattern U s t g B hB hq)
    have he := canonicalMatchingTiles_eq_of_commonTriangle N q r hqN hrN v hqv hrv
    exact he.symm ▸ hr

/-- The normalized copied block pairs the original owners and preserves their
projected sorting dots, including those of the intermediate graph retained
on the original reference. Each direction of the original footprint
transfers forward, and the three stages have the same projected changed
triangles. When the period maps agree, the entire old and expanded tile
sets agree (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGas_historyBlock_copy_oldOwnerDirectionTiles
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let φ := auxiliaryReference S₀
    ∃ B' : AuxiliaryNormalizedBlock N₀,
      let X := B'.val
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = B.val.history.lower.intermediate (c - A) ∧
        X.history.lower.finalSurface (c - D) = B.val.history.lower.finalSurface (c - A) ∧
        X.history.interface (c - D) = B.val.history.interface (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ B.val.history.lower.intermediate
        X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ B.val.history.lower.finalSurface
        X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ B.val.history.interface X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (∃ Q : AuxiliaryHistoryBaseComponent B.val → AuxiliaryHistoryBaseComponent X,
        Function.Surjective Q ∧ ∀ C f, IsWBond W f.1 →
          f ∈ cylInterfaceExpandedFootprint B.val.history C →
          (interfaceTranslateBond (A - D) f.1, f.2) ∈
            cylInterfaceExpandedFootprint X.history (Q C)) ∧
      AuxiliaryOldOwnerDirectionTilesAgree N B.val X ∧
      @auxiliaryBlockChangedTriangles S₀ B.val = @auxiliaryBlockChangedTriangles N₀ X ∧
      (auxiliaryPeriodMap S₀ = auxiliaryPeriodMap N₀ →
        @auxiliaryBlockOldTiles S₀ B.val = @auxiliaryBlockOldTiles N₀ X ∧
        @auxiliaryBlockExpandedTiles S₀ B.val = @auxiliaryBlockExpandedTiles N₀ X) := by
  intro N₀ N' a b A D W φ
  obtain ⟨X, hT, hS, hI, hE, htiles⟩ :=
    ownerDirectionTiles_copy U s h₃M t g B hB P hP root hM hWin N hTiles hN height
  obtain ⟨B', _, _, _, hI', _, hQ⟩ := auxiliaryGas_historyBlock_copy_normalized U s h₃M t g B hB
    P hP root hM hWin N hTiles hN height
  have hX : B'.val = X := auxiliaryHistory_interface_injective N₀
    (auxiliaryStageCopy_eq_of_support N' W A D φ B.val.history.interface _ _ hI' hI)
  rw [hX] at hQ
  obtain ⟨Y, hYcopy, _, _, hYI, _, pT, pS, pI⟩ :=
    auxiliaryGas_historyBlock_copy_projection U s h₃M t g B hB P hP root hM hWin N hTiles hN height
  have hY : Y = X := auxiliaryHistory_interface_injective N₀
    (auxiliaryStageCopy_eq_of_support N' W A D φ B.val.history.interface _ _ hYI hI)
  rw [hY] at hYcopy pT pS pI
  have hproj : @auxiliaryBlockChangedTriangles S₀ B.val = @auxiliaryBlockChangedTriangles N₀ X :=
    congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) pT pS) pI
  refine ⟨B', ?_⟩
  dsimp only
  rw [hX]
  refine ⟨hYcopy, hT, hS, hI, hE, hQ, htiles, hproj, ?_⟩
  intro hperiod
  have hold := htiles.oldTiles_eq N B.val X hperiod
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  have hpattern := auxiliaryBlockExpandedTiles_subset_pattern U s t g B hB
  exact ⟨hold, auxiliaryBlockExpandedTiles_eq_of_oldTiles_eq N B.val X h₃M h₃N
    (fun _ hq => hTiles (hpattern hq)) hold hproj⟩

/-- If the cylinder period maps agree, the blocks of the actual gas
configuration embed into normalized blocks whose expanded tile footprints
stay inside the same gas pattern. Each image has the source block's exact
expanded tile set and excess (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlocks_patternEmbedding_of_periods_eq
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let raw : Set (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) := ↑(auxiliaryGasPatternTiles U s t g)
    let Source := {B : AuxiliaryNormalizedBlock S₀ // Sum.inl B ∈ g.support}
    let Target := {B : AuxiliaryNormalizedBlock N₀ // @auxiliaryBlockExpandedTiles N₀ B.val ⊆ raw}
    auxiliaryPeriodMap S₀ = auxiliaryPeriodMap N₀ →
    ∃ copy : Source ↪ Target,
      ∀ B, (@auxiliaryBlockExpandedTiles N₀ (copy B).val.val =
        @auxiliaryBlockExpandedTiles S₀ B.val.val) ∧
        (copy B).val.val.history.excess = B.val.val.history.excess ∧
        AuxiliaryOldOwnerDirectionTilesAgree N B.val.val (copy B).val.val := by
  intro N₀ raw Source Target hperiod
  let a := height - matchingHeight (S₀).planeMatching root.val.1
  let b := height - matchingHeight N₀.planeMatching root.val.1
  have copied (B : Source) :=
    auxiliaryGas_historyBlock_copy_oldOwnerDirectionTiles U s h₃M t g B.val B.property
      P hP root hM hWin N hTiles hN height
  let block (B : Source) : AuxiliaryNormalizedBlock N₀ := (copied B).choose
  have spins (B : Source) (c : Cube) (hc : IsWCube (P.liftComponent root) c) :
      (block B).val.history.interface (c - (b, b, b)) =
        B.val.val.history.interface (c - (a, a, a)) :=
    ((copied B).choose_spec.1 c ⟨0, hc 0⟩).2.2
  have tiles (B : Source) : @auxiliaryBlockExpandedTiles N₀ (block B).val =
      @auxiliaryBlockExpandedTiles S₀ B.val.val :=
    ((copied B).choose_spec.2.2.2.2.2.2.2.2 hperiod).2.symm
  let copy (B : Source) : Target :=
    ⟨block B, tiles B ▸ auxiliaryBlockExpandedTiles_subset_pattern U s t g B.val B.property⟩
  refine ⟨⟨copy, ?_⟩, fun B => ⟨tiles B, (copied B).choose_spec.2.2.2.2.1,
    (copied B).choose_spec.2.2.2.2.2.2.1⟩⟩
  intro B C he
  have hb : block B = block C := congrArg (fun x : Target => x.val) he
  apply Subtype.ext
  apply auxiliaryNormalizedBlock_eq_of_interface_eq_on_lift U s P hP root B.val C.val
    (auxiliaryGas_historyBlock_window_subset U s t g B.val B.property P hWin)
    (auxiliaryGas_historyBlock_window_subset U s t g C.val C.property P hWin) a
  intro c hc
  have hB := spins B c hc
  rw [hb] at hB
  exact hB.symm.trans (spins C c hc)

private theorem blockFootprint_disjoint_iff_tiles (B C : AuxiliaryNormalizedBlock S₀) :
    Disjoint (auxiliaryNormalizedBlockFootprint U s B) (auxiliaryNormalizedBlockFootprint U s C) ↔
      Disjoint (auxiliaryBlockExpandedTiles B.val) (auxiliaryBlockExpandedTiles C.val) := by
  let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S₀)
  have toRef (D : AuxiliaryNormalizedBlock S₀) : auxiliaryNormalizedBlockFootprint U s D ⊆ Ref :=
    auxiliaryHistoryExpandedFaces_contact_subset U s D.val
  rw [auxiliaryNormalizedBlockFootprint_tiles U s B, auxiliaryNormalizedBlockFootprint_tiles U s C]
  let tiles (D : AuxiliaryNormalizedBlock S₀) :=
    ((auxiliaryNormalizedBlockFootprint U s D).subtype (· ∈ Ref)).map
      (auxiliaryContactReferenceTile U s)
  change _ ↔ Disjoint (↑(tiles B) : Set (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)) ↑(tiles C)
  rw [Finset.disjoint_coe]
  dsimp only [tiles]
  rw [Finset.disjoint_map]
  constructor
  · intro h
    exact Finset.disjoint_left.mpr fun q hB hC =>
      Finset.disjoint_left.mp h (Finset.mem_subtype.mp hB) (Finset.mem_subtype.mp hC)
  · intro h
    refine Finset.disjoint_left.mpr fun q hB hC => ?_
    let r : ↥Ref := ⟨q, toRef B hB⟩
    have hr : r ∈ (auxiliaryNormalizedBlockFootprint U s B).subtype (· ∈ Ref) :=
      Finset.mem_subtype.mpr hB
    exact Finset.disjoint_left.mp h hr (Finset.mem_subtype.mpr hC)

/-- Hard-core compatibility of normalized blocks is disjointness of their reference footprints. -/
theorem auxiliaryNormalizedGas_compat_iff_disjoint_footprint (t : ℝ) (B C : AuxiliaryNormalizedBlock S₀) :
    (auxiliaryNormalizedGasData U s t).compat B C ↔
      Disjoint (auxiliaryNormalizedBlockFootprint U s B) (auxiliaryNormalizedBlockFootprint U s C) := by
  let G := auxiliaryNormalizedGasData U s t
  refine ⟨?_, G.compat_of_disjoint B C⟩
  intro h
  change Disjoint (auxiliaryHistoryExpandedFaces B.val) (auxiliaryHistoryExpandedFaces C.val) at h
  apply Finset.disjoint_left.mpr
  intro q hB hC
  obtain ⟨f, hf, hqf⟩ := Finset.mem_image.mp hB
  obtain ⟨g, hg, hqg⟩ := Finset.mem_image.mp hC
  have hfg := (auxiliaryBondOrbitEquiv S₀).injective
    ((U.auxiliaryPlaquetteEquiv s).symm.injective (hqf.trans hqg.symm))
  have tag (D : AuxiliaryNormalizedBlock S₀) {r} (hr : r ∈ auxiliaryHistoryExpandedFaces D.val) :
      r.2 = true := by
    obtain ⟨f, hf, rfl⟩ := auxiliaryHistoryExpandedFaces_subset_reference U s D.val hr
    exact (orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hf).1
  have he : f = g := Prod.ext hfg ((tag B hf).trans (tag C hg).symm)
  exact Finset.disjoint_left.mp h hf (he.symm ▸ hg)

/-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
For a gas configuration on a fixed physical period sector, any other
physical matching containing the gas pattern admits an injective copy of
its normalized blocks. Each copy stays in the same pattern and preserves
the block activity and the tiles of each old owner in every direction.
The actual gas overlap of any two block objects agrees
in the two matchings, as does hard-core compatibility. -/
theorem auxiliaryGas_historyBlocks_physicalPatternEmbedding
    (hSource : (S₀).matching ∈ gammaCompatible (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : RootingVolumeTorusTiling (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N.val)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N.val))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N.val
    let s' := U.sectorEquiv.symm N₀
    let e : AuxiliaryNormalizedBlock N₀ ≃ AuxiliaryNormalizedBlock (U.sectorEquiv s') :=
      Equiv.cast (congrArg AuxiliaryNormalizedBlock (Equiv.apply_symm_apply U.sectorEquiv N₀).symm)
    let raw : Set (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) := ↑(auxiliaryGasPatternTiles U s t g)
    let Source := {B : AuxiliaryNormalizedBlock S₀ // Sum.inl B ∈ g.support}
    let Target := {B : AuxiliaryNormalizedBlock N₀ // @auxiliaryBlockExpandedTiles N₀ B.val ⊆ raw}
    let G := auxiliaryNormalizedGasData U s t
    let G' := auxiliaryNormalizedGasData U s' t
    ∃ copy : Source ↪ Target,
      (∀ B, @auxiliaryBlockExpandedTiles N₀ (copy B).val.val =
        @auxiliaryBlockExpandedTiles S₀ B.val.val ∧ G'.cw (e (copy B).val) = G.cw B.val ∧
        ∃ owner : AuxiliaryOldOwner B.val.val ≃ AuxiliaryOldOwner (copy B).val.val,
          ∀ d j, @auxiliaryOldOwnerDirectionTiles S₀ B.val.val d j =
            @auxiliaryOldOwnerDirectionTiles N₀ (copy B).val.val (owner d) j) ∧
      ∀ B C, (G'.ov (Sum.inl (e (copy B).val)) (Sum.inl (e (copy C).val)) ↔
        G.ov (Sum.inl B.val) (Sum.inl C.val)) ∧
        (G'.compat (e (copy B).val) (e (copy C).val) ↔ G.compat B.val C.val) := by
  intro N₀ s' e raw Source Target G G'
  have hperiod : auxiliaryPeriodMap S₀ = auxiliaryPeriodMap N₀ := by
    apply AddMonoidHom.ext
    intro d
    obtain ⟨p, hp⟩ := d.property
    have he : (⟨diagonalPeriods (S₀).n (S₀).Θ₁ (S₀).Θ₂ p, ⟨p, rfl⟩⟩ : Λ) = d :=
      Subtype.ext hp
    rw [← he]
    exact (hSource p).trans (N.property p).symm
  obtain ⟨copy, hcopy⟩ := auxiliaryGas_historyBlocks_patternEmbedding_of_periods_eq U s h₃M t g
    P hP root hM hWin N.val hTiles hN height hperiod
  have hcast (D : InterfaceMatchingSector) (h : N₀ = D) (B : AuxiliaryNormalizedBlock N₀) :
      (Equiv.cast (congrArg AuxiliaryNormalizedBlock h) B).val.history.excess =
        B.val.history.excess := by
    subst D
    rfl
  refine ⟨copy, fun B => ⟨(hcopy B).1, ?_, ?_⟩, ?_⟩
  · change Real.exp (-t * (e (copy B).val).val.history.excess) = _
    rw [hcast _ (Equiv.apply_symm_apply U.sectorEquiv N₀).symm, (hcopy B).2.1]
  · obtain ⟨e₀, e₁, e₂, howners⟩ := (hcopy B).2.2
    refine ⟨Equiv.sumCongr (Equiv.sumCongr e₀ e₁) e₂, fun d j => ?_⟩
    exact Set.Subset.antisymm (howners d j).1 ((howners d j).2 (Or.inr hperiod))
  · intro B C
    have hdisj (D : InterfaceMatchingSector) (h : N₀ = D)
        (X Y : AuxiliaryNormalizedBlock N₀) :
        let e' := Equiv.cast (congrArg AuxiliaryNormalizedBlock h)
        Disjoint (@auxiliaryBlockExpandedTiles D (e' X).val) (@auxiliaryBlockExpandedTiles D (e' Y).val) ↔
          Disjoint (@auxiliaryBlockExpandedTiles N₀ X.val) (@auxiliaryBlockExpandedTiles N₀ Y.val) := by
      subst D
      rfl
    have hfoot : Disjoint (auxiliaryNormalizedBlockFootprint U s' (e (copy B).val))
        (auxiliaryNormalizedBlockFootprint U s' (e (copy C).val)) ↔
          Disjoint (auxiliaryNormalizedBlockFootprint U s B.val)
            (auxiliaryNormalizedBlockFootprint U s C.val) := by
      rw [blockFootprint_disjoint_iff_tiles, blockFootprint_disjoint_iff_tiles]
      refine (hdisj (U.sectorEquiv s') (Equiv.apply_symm_apply U.sectorEquiv N₀).symm
        (copy B).val (copy C).val).trans ?_
      rw [(hcopy B).1, (hcopy C).1]
      rfl
    exact ⟨not_congr hfoot, (auxiliaryNormalizedGas_compat_iff_disjoint_footprint U s' t _ _).trans
      (hfoot.trans (auxiliaryNormalizedGas_compat_iff_disjoint_footprint U s t _ _).symm)⟩

end TiltedIsing.Impl.RG

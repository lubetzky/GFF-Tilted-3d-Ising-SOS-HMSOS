-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGas
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelLift
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The torus image of the actual planar mark footprint -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourTransferRegion
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
open TiltedIsing.Impl.Sos.EnlargedGas
noncomputable section

private theorem projectedCarrier_period
    (Λ : AddSubgroup HexCoord) (A : Set Bond) (d : Cube) (hd : diagProj d ∈ Λ) :
    (quotientHex Λ '' {v | ∃ q ∈ interfaceTranslateBondSet d A,
      v ∈ projectedPlaquetteTriangles q}) =
      quotientHex Λ '' {v | ∃ q ∈ A, v ∈ projectedPlaquetteTriangles q} := by
  ext v
  constructor
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, hv⟩, rfl⟩
    change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond d q) : Set HexVertex) at hv
    rw [projectedPlaquetteTriangles_translateBond] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, ⟨q, hq, hw⟩, (quotientHex_translate_period hd w).symm⟩
  · rintro ⟨v, ⟨q, hq, hv⟩, rfl⟩
    refine ⟨translateHex (diagProj d) v, ⟨interfaceTranslateBond d q, ⟨q, hq, rfl⟩, ?_⟩,
      quotientHex_translate_period hd v⟩
    change _ ∈ (projectedPlaquetteTriangles (interfaceTranslateBond d q) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨v, hv, rfl⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
variable (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b))
variable (hP : ((quotientHoneycomb _).induce P.support).Connected)
variable (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
variable (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)

local notation "Λ" => diagonalLattice n a b
local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)

/-- The planar label lift preserves the full projected carrier downstairs,
including carrier triangles where the mark does not contact the reference. -/
theorem auxiliaryLiftFirst_planarLabel_quotientCarrier_eq
    (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root) :
    let y := U.planarLabelLift n a b hn M P hP hM root height ht x
    quotientHex Λ '' U.projectedCarrier none y.val =
      quotientHex Λ '' U.projectedCarrier (some s₀) x.val := by
  intro y
  let read (A : Set Bond) :=
    quotientHex Λ '' {v | ∃ q ∈ A, v ∈ projectedPlaquetteTriangles q}
  let M₀ := honeycombTorusMatchingEquiv n a b hn M
  have hread (d : Λ) (w : Option U.family.Sector) (z : U.family.Label w) :
      read (interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation M₀ root.val.1 height d)
        (U.liftedCarrier w z)) = quotientHex Λ '' U.projectedCarrier w z := by
    have hd : diagProj (interfaceAnchoredPeriodTranslation M₀ root.val.1 height d) ∈ Λ := by
      rw [diagProj_anchoredPeriodTranslation]
      exact d.property
    rw [show read (interfaceTranslateBondSet _ _) = read (U.liftedCarrier w z) from
      projectedCarrier_period Λ (U.liftedCarrier w z) _ hd]
    cases w with
    | none =>
      change quotientHex Λ '' {v | ∃ q ∈ U.liftedCarrier none z,
        v ∈ projectedPlaquetteTriangles q} = _
      apply congrArg (Set.image (quotientHex Λ))
      ext v
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
        exact ⟨q, hq, hv⟩
      · rintro ⟨q, hq, hv⟩
        exact ⟨U.family.planarPlaquetteEquiv q, ⟨q, hq, rfl⟩, hv⟩
    | some w => rfl
  have he := congrArg read (U.planarLabelLift_carrier n a b hn M P hP hM root height ht x)
  change read (interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation M₀ root.val.1 height
      (Classical.choose x.property)) (U.liftedCarrier (some s₀) x.val)) =
    read (interfaceTranslateBondSet (interfaceAnchoredPeriodTranslation M₀ root.val.1 height 0)
      (U.liftedCarrier none y.val)) at he
  rw [hread, hread] at he
  exact he.symm

private theorem labelClosure_eq_filter
    (x : U.family.Label (some s₀)) (W : Finset (PeriodicTile n a b))
    (hW : W ⊆ canonicalMatchingTiles M)
    (hx : quotientHex Λ '' U.projectedCarrier (some s₀) x ⊆
      (periodicPatternSupport n a b W : Set _)) :
    auxiliaryLabelClosureTiles U hn M x =
      W.filter (fun q => ∃ v ∈ quotientHex Λ '' U.projectedCarrier (some s₀) x,
        v ∈ periodicTileEdge n a b q) := by
  let C := U.projectedCarrier (some s₀) x
  let types (R : InterfaceMatchingSector) := Finset (PeriodicTile R.n R.Θ₁ R.Θ₂)
  have transport (R : InterfaceMatchingSector) (e : R = S₀) (Q : types R)
      (hQ : ∀ B : types R, B ⊆ canonicalMatchingTiles R.matching →
        quotientHex (diagonalLattice R.n R.Θ₁ R.Θ₂) '' C ⊆
          (periodicPatternSupport R.n R.Θ₁ R.Θ₂ B : Set _) →
        Q = B.filter (fun q => ∃ v ∈ quotientHex (diagonalLattice R.n R.Θ₁ R.Θ₂) '' C,
          v ∈ periodicTileEdge R.n R.Θ₁ R.Θ₂ q)) :
      cast (congrArg types e) Q =
        W.filter (fun q => ∃ v ∈ quotientHex Λ '' C, v ∈ periodicTileEdge n a b q) := by
    subst R
    exact hQ W hW hx
  exact transport (U.sectorEquiv s₀) (U.sectorEquiv.apply_symm_apply S₀) _
    (fun B hB hC => auxiliaryReferenceLabelClosure_eq_filter U s₀ x B hB hC)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- On an embedded planar lift of the window of an actual matching,
-- the exact reference-closure tiles of either kind of mark project to
-- the torus closure of the corresponding eligible label.
theorem auxiliaryLiftFirst_planarMarkFootprint_projects
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (height : ℤ)
    (x : InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root) :
    let y := U.planarLabelLift n a b hn M P hP hM root height ht x
    let z : AuxiliaryLiftFirstPlanarWindowLabel U T := ⟨y.val, hT.symm ▸ y.property⟩
    ∀ m : AuxiliaryLiftFirstPlanarMarkLabel U φ T,
      m.elim (fun p => p.1) id = z →
      (auxiliaryLiftFirstPlanarMarkFootprint U φ T m).image (projectPeriodicTile n a b) =
        auxiliaryLabelClosureTiles U hn M x.val := by
  intro y z m hm
  let π := quotientHex Λ
  let C := U.projectedCarrier none y.val
  let W := T.image (projectPeriodicTile n a b)
  have hquot := auxiliaryLiftFirst_planarLabel_quotientCarrier_eq U hn M P hP hM root ht height x
  change π '' C = π '' U.projectedCarrier (some s₀) x.val at hquot
  have hC : C ⊆ (triangleSupport T : Set HexVertex) := z.property
  have hv (e : HexVertex × HexVertex) (he : e ∈ T) :
      e.1 ∈ triangleSupport T ∧ e.2 ∈ triangleSupport T :=
    ⟨(mem_triangleSupport_iff _ _).mpr ⟨e, he, Or.inl rfl⟩,
      (mem_triangleSupport_iff _ _).mpr ⟨e, he, Or.inr rfl⟩⟩
  have hsub : π '' C ⊆ (periodicPatternSupport n a b W : Set _) := by
    rintro _ ⟨v, hc, rfl⟩
    obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff _ _).mp (hC hc)
    apply (mem_periodicPatternSupport_iff _ _ _ _ _).mpr
    refine ⟨projectPeriodicTile n a b e, Finset.mem_image_of_mem _ he, ?_⟩
    have hm : π v ∈ periodicTileEdge n a b (projectPeriodicTile n a b e) := by
      rw [periodicTileEdge_project n a b e (hedge e he), Sym2.map_mk, Sym2.mem_iff]
      exact hve.imp (congrArg π) (congrArg π)
    exact Sym2.mem_iff.mp hm
  have hinj : Set.InjOn π (triangleSupport T : Set HexVertex) := by
    rw [hT]
    intro v hv w hw h
    obtain ⟨hper, hcol⟩ := (quotientHex_eq_iff _ w v).mp h.symm
    have he : translateHex (w.1 - v.1) v = w :=
      Prod.ext (by change v.1 + (w.1 - v.1) = w.1; abel) hcol.symm
    have hs := mem_componentStabilizer_of_meet P root hper hv (he.symm ▸ hw)
    rw [ht, AddSubgroup.mem_bot] at hs
    have hzero : w.1 - v.1 = 0 := congrArg Subtype.val hs
    exact Prod.ext (sub_eq_zero.mp hzero).symm hcol.symm
  have read : m.elim (fun p => p.1.val) Subtype.val = y.val :=
    (by cases m <;> exact congrArg Subtype.val hm)
  rw [labelClosure_eq_filter U hn M x.val W hmatch (hquot ▸ hsub), ← hquot]
  unfold auxiliaryLiftFirstPlanarMarkFootprint
  rw [read]
  change (T.filter fun e => e.1 ∈ C ∨ e.2 ∈ C).image (projectPeriodicTile n a b) = _
  ext q
  constructor
  · intro hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨heT, hc⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heT, ?_⟩
    rw [periodicTileEdge_project n a b e (hedge e heT), Sym2.map_mk]
    rcases hc with hc | hc
    · exact ⟨π e.1, ⟨e.1, hc, rfl⟩, Sym2.mem_iff.mpr (Or.inl rfl)⟩
    · exact ⟨π e.2, ⟨e.2, hc, rfl⟩, Sym2.mem_iff.mpr (Or.inr rfl)⟩
  · intro hq
    obtain ⟨hqW, _, ⟨v, hv', rfl⟩, hqv⟩ := Finset.mem_filter.mp hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hqW
    rw [periodicTileEdge_project n a b e (hedge e he), Sym2.map_mk, Sym2.mem_iff] at hqv
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    rcases hqv with h | h
    · exact Or.inl (hinj (hC hv') (hv e he).1 h ▸ hv')
    · exact Or.inr (hinj (hC hv') (hv e he).2 h ▸ hv')

include hP hM ht in
/-- On the same embedded window there is an equivalence of actual
reference-mark occurrences. It preserves their exact closure and their
weight at every multiplicity, including the occurrence factorial. The
reference-mark rule applies also when the vertical stage is inactive.
Each occurrence keeps its label mass, including at zero activity. -/
theorem auxiliaryLiftFirst_planarReferenceMarkEquiv_withMass
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c) :
    let Labels := InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root
    let TorusMarks := Σ x : Labels, ↥(auxiliaryReferenceMarkSites U s₀ x.val)
    ∃ e : TorusMarks ≃ AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T,
      ∀ m : TorusMarks,
        (auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl (e m))).image (projectPeriodicTile n a b) =
          auxiliaryLabelClosureTiles U hn M m.1.val ∧
        U.family.mass none (e m).1.val = U.family.mass (some s₀) m.1.val ∧
        ∀ (t : ℝ) (l : ℕ),
          (auxiliaryLiftFirstPlanarWindowGas U φ T t).objWeight (.inr ⟨.inl (e m), PUnit.unit⟩) l =
            auxiliaryReferenceMarkWeight U s₀ t ⟨m.1.val, m.2⟩ ^ l / (l.factorial : ℝ) := by
  intro Labels TorusMarks
  let h := matchingHeight (S₀).planeMatching root.val.1
  let lift := U.planarLabelLift n a b hn M P hP hM root h ht
  let labels : Labels ≃ AuxiliaryLiftFirstPlanarWindowLabel U T :=
    lift.trans (Equiv.subtypeEquivRight (fun _ => by rw [hT]; rfl))
  have marks (x : Labels) :=
    auxiliaryLiftFirst_planarReferenceMarks_of_reference_agreement U hn M P hP hM root ht φ hφ x
  let sites (x : Labels) :
      ↥(auxiliaryReferenceMarkSites U s₀ x.val) ≃
        ↥(auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin (labels x).val) :=
    (marks x).choose.symm
  let e : TorusMarks ≃ AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T :=
    Equiv.sigmaCongr labels sites
  refine ⟨e, ?_⟩
  rintro ⟨x, p⟩
  change
    (auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl ⟨labels x, sites x p⟩)).image
        (projectPeriodicTile n a b) = auxiliaryLabelClosureTiles U hn M x.val ∧ _
  refine ⟨auxiliaryLiftFirst_planarMarkFootprint_projects U hn M P hP hM root ht
    φ T hT hedge hmatch h x _ rfl,
    (U.planarLabelLift_mass n a b hn M P hP hM root h ht x).symm, ?_⟩
  intro t l
  have hw := (marks x).choose_spec.2 (sites x p) t
  have hs : (marks x).choose (sites x p) = p := (marks x).choose.apply_symm_apply p
  rw [hs] at hw
  change (contactActivity U.family t none (labels x).val /
    ((auxiliaryLiftFirstPlanarReferenceMarkSites U φ.spin (labels x).val).card : ℝ)) ^ l /
      (l.factorial : ℝ) = _
  exact congrArg (fun w : ℝ => w ^ l / (l.factorial : ℝ)) hw.symm

include hP hM ht in
/-- On the same embedded window there is an equivalence of actual
reference-mark occurrences. It preserves their exact closure and their
weight at every multiplicity, including the occurrence factorial. The
reference-mark rule applies also when the vertical stage is inactive. -/
theorem auxiliaryLiftFirst_planarReferenceMarkEquiv
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c) :
    let Labels := InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root
    let TorusMarks := Σ x : Labels, ↥(auxiliaryReferenceMarkSites U s₀ x.val)
    ∃ e : TorusMarks ≃ AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T,
      ∀ m : TorusMarks,
        (auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl (e m))).image (projectPeriodicTile n a b) =
          auxiliaryLabelClosureTiles U hn M m.1.val ∧
        ∀ (t : ℝ) (l : ℕ),
          (auxiliaryLiftFirstPlanarWindowGas U φ T t).objWeight (.inr ⟨.inl (e m), PUnit.unit⟩) l =
            auxiliaryReferenceMarkWeight U s₀ t ⟨m.1.val, m.2⟩ ^ l / (l.factorial : ℝ) := by
  intro Labels TorusMarks
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv_withMass U hn M P hP hM root ht
    φ T hT hedge hmatch hφ
  exact ⟨e, fun m => ⟨(he m).1, (he m).2.2⟩⟩

private theorem planarBlockFootprint_project_of_readout
    {S : InterfaceMatchingSector} {φ : PlanarFootprintReference}
    (T : Finset (HexVertex × HexVertex)) (hTiles : (T : Set _) ⊆ φ.tiling)
    (B : AuxiliaryLiftFirstPlanarWindowBlock φ T) (X : AuxiliaryInterfaceHistory S)
    (I : auxiliaryLiftFirstPlanarExpandedGraph B.val.val ≃g overlapGraph
      (auxiliaryLiftFirstExpandedFootprint X))
    (hI : ∀ C, AuxiliaryLiftFirstPlanarFaceReadout (auxiliaryPeriodMap S) (triangleSupport T : Set HexVertex)
      (auxiliaryLiftFirstPlanarExpandedComponent B.val.val C)
      (cylLiftFirstInterfaceExpandedFootprint X.history (I C))) :
    (↑((auxiliaryLiftFirstPlanarBlockFootprint φ T B).image (projectPeriodicTile S.n S.Θ₁ S.Θ₂)) :
      Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) = auxiliaryLiftFirstBlockExpandedTiles X := by
  let H := B.val.val
  have tile_mem (C) (f : OrientedReferenceFace)
      (hf : f ∈ auxiliaryLiftFirstPlanarExpandedComponent H C) :
      plaquetteEdge f.1.1 f.1.2 ∈ T := by
    let q := plaquetteEdge f.1.1 f.1.2
    have hface : f ∈ orientedReferenceFaces φ.spin := hf.1
    obtain ⟨_, hsurf⟩ := orientedReferenceFace_positive_of_monotone _
      (isMonotoneSurface_of_monotone3 φ.monotone) f hface
    have hq : q ∈ φ.tiling := ⟨⟨f.1, hsurf⟩, rfl⟩
    have hv : q.1 ∈ projectedPlaquetteTriangles f.1 :=
      (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
    have hw := (hI C).2 f hf q.1 hv
    change q.1 ∈ triangleSupport T at hw
    obtain ⟨p, hp, hqp⟩ := (mem_triangleSupport_iff T q.1).mp hw
    obtain ⟨_, _, unique⟩ := φ.isPerfectMatching.2 q.1
    have eq := (unique q ⟨hq, Or.inl rfl⟩).trans (unique p ⟨hTiles hp, hqp⟩).symm
    change q ∈ T
    rwa [eq]
  ext q
  constructor
  · intro hq
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    obtain ⟨_, C, g, hg, rfl⟩ := Finset.mem_filter.mp hf
    have ho : cylOrientedFace (auxiliaryPeriodMap S) g ∈
        cylOrientedFace (auxiliaryPeriodMap S) '' cylLiftFirstInterfaceExpandedFootprint X.history (I C) :=
      (hI C).1 ▸ Set.mem_image_of_mem _ hg
    obtain ⟨r, hr, heq⟩ := ho
    exact ⟨r, Set.mem_iUnion.mpr ⟨I C, hr⟩, liftFirst_tile_of_orbit_eq r g heq⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨D, hD⟩ := Set.mem_iUnion.mp hg
    let C := I.toEquiv.symm D
    have heq : I C = D := I.toEquiv.apply_symm_apply D
    have ho : cylOrientedFace (auxiliaryPeriodMap S) g ∈
        cylOrientedFace (auxiliaryPeriodMap S) '' auxiliaryLiftFirstPlanarExpandedComponent H C := by
      rw [(hI C).1, heq]
      exact Set.mem_image_of_mem _ hD
    obtain ⟨r, hr, he'⟩ := ho
    apply Finset.mem_coe.mpr
    apply Finset.mem_image.mpr
    refine ⟨plaquetteEdge r.1.1 r.1.2, ?_, liftFirst_tile_of_orbit_eq r g he'⟩
    change _ ∈ T.filter (fun e => ∃ C, ∃ f ∈ auxiliaryLiftFirstPlanarExpandedComponent H C,
      plaquetteEdge f.1.1 f.1.2 = e)
    exact Finset.mem_filter.mpr ⟨tile_mem C r hr, C, r, hr, rfl⟩

/-- The actual planar block equivalence preserves the complete expanded
footprint, in addition to all subset interaction weights. -/
theorem auxiliaryLiftFirst_planarBlockFootprints_project
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) :
    let Blocks := {X : AuxiliaryLiftFirstNormalizedBlock S₀ //
      auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}
    let f := (Function.Embedding.subtype (fun X : AuxiliaryLiftFirstNormalizedBlock S₀ =>
      auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport)).trans
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply S₀).symm)).toEmbedding
    ∃ e : Blocks ≃ AuxiliaryLiftFirstPlanarWindowBlock φ T,
      (∀ X : Blocks,
        (↑((auxiliaryLiftFirstPlanarBlockFootprint φ T (e X)).image (projectPeriodicTile n a b)) :
          Set (PeriodicTile n a b)) = auxiliaryLiftFirstBlockExpandedTiles X.val.val ∧
        ((e X).val.val.excess : ℝ) = X.val.val.history.excess ∧
        AuxiliaryLiftFirstPlanarHistorySupport X.val.val (P.liftComponent root) (e X).val.val) ∧
      ∀ x : InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root,
        let y := U.planarLabelLift n a b hn M P hP hM root (matchingHeight (S₀).planeMatching root.val.1) ht x
        ∀ (J : Finset Blocks) (t : ℝ),
          auxiliaryLiftFirstNormalizedInteractionWeight U s₀ t (J.map f) x.val =
            contactActivity U.family t none y.val *
              (interfacePerturbedMobiusCoefficient
                (auxiliaryLiftFirstPlanarNormalizedContact U y.val φ.spin
                  (fun X => (e X).val.val.interface.val)) J : ℝ) := by
  intro Blocks f
  obtain ⟨e, he, hweights⟩ := auxiliaryLiftFirst_planarNormalizedBlock_weightEquiv_of_reference_agreement
    U hn M P hP hM root ht φ hφ active
  let align : {H : AuxiliaryLiftFirstPlanarNormalizedBlock φ //
      ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H.val C) ⊆
        P.liftComponent root} ≃ AuxiliaryLiftFirstPlanarWindowBlock φ T :=
    Equiv.subtypeEquivRight (fun _ => by rw [hT])
  refine ⟨e.trans align, ?_, fun x => (hweights x).1⟩
  intro X
  refine ⟨?_, (he X).1, (he X).2.1⟩
  obtain ⟨I, hI⟩ := (he X).2.2
  apply planarBlockFootprint_project_of_readout T hTiles ((e.trans align) X) X.val.val I
  intro C
  refine ⟨(hI C).1, ?_⟩
  intro q hq v hv
  exact hT.symm ▸ (hI C).2 q hq v hv

end
end TiltedIsing.Impl.RG

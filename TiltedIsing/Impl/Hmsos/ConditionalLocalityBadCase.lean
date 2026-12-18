-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InteractingWitnessCount
public import TiltedIsing.Impl.RG.HmsosRgPatternBridge
public import TiltedIsing.Impl.RG.HmsosRgTorusShape
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicTiles
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNet
public import TiltedIsing.Impl.Lozenge.GeometryMixedSixClasses
public import TiltedIsing.Impl.Lozenge.GeometryConditionalLocalityNeighborhood
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMetric
import TiltedIsing.Impl.RG.CanonicalPeriodicSupportGraph

/-! # HMSOS bad witnesses on the interacting-witness carrier

The bad family is the family of deterministic periodic stack witnesses built from every
nonempty connected transverse support satisfying the source fatness inequality. In particular,
the family does not filter supports by defect activity or sample occurrence.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable local instance conditionalBadCaseVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
noncomputable local instance conditionalBadCaseTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance conditionalBadCaseTransverseEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A black-anchored physical tile pattern, viewed as a generic RG torus pattern. The source
matching and connectedness hypotheses are supplied by the actual periodic reference tiling and
the periodic-witness construction. -/
noncomputable def hmsosPeriodicTilePatternToRG
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (W : Finset (PeriodicTile n Θ₁ Θ₂))
    (hblack : PeriodicBlackAnchored W)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ W))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ W : Set _)).Connected) : RGTorusPattern T := by
  let U : HmsosPeriodicPattern n Θ₁ Θ₂ := ⟨W, hblack⟩
  let E := hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U
  have hne : E.Nonempty := by
    have hW : W.Nonempty := by
      by_contra hempty
      have hW0 : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      subst W
      have hsupp : periodicPatternSupport n Θ₁ Θ₂ ∅ = ∅ := by simp [periodicPatternSupport]
      rw [hsupp] at hconn
      rcases hconn.nonempty with ⟨v⟩
      simpa using v.property
    obtain ⟨q, hq⟩ := hW
    refine ⟨hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, hblack q hq⟩, ?_⟩
    exact (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL U _).2 ⟨q, hq, rfl⟩
  have hrgmatch : IsRGTorusEdgeMatching E := by
    intro e he f hf hef
    obtain ⟨q, hq, rfl⟩ := (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL U e).1 he
    obtain ⟨q', hq', rfl⟩ := (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL U f).1 hf
    have hqq' : q ≠ q' := by
      intro heq
      apply hef
      subst q'
      rfl
    have hphysical : Disjoint (periodicTileEdge n Θ₁ Θ₂ q).toFinset
        (periodicTileEdge n Θ₁ Θ₂ q').toFinset := by
      apply hmatch.2
      · exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
      · exact Finset.mem_image.mpr ⟨q', hq', rfl⟩
      · intro heq
        exact hqq' (periodicTileEdge_injective_black (hblack q hq) (hblack q' hq') heq)
    have hsuppq := hmsosRgTile_support T n Θ₁ Θ₂ hL
      (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, hblack q hq⟩)
    have hsuppq' := hmsosRgTile_support T n Θ₁ Θ₂ hL
      (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q', hblack q' hq'⟩)
    have hdecodeq : hmsosRgTile T n Θ₁ Θ₂ hL
        (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, hblack q hq⟩) = q := by
      change (rgQuotientVertexEquiv hL
        (rgQuotientVertexEquiv hL.symm q.1), q.2) = q
      exact Prod.ext (rgQuotientVertexEquiv_inv_apply hL.symm q.1) rfl
    have hdecodeq' : hmsosRgTile T n Θ₁ Θ₂ hL
        (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q', hblack q' hq'⟩) = q' := by
      change (rgQuotientVertexEquiv hL
        (rgQuotientVertexEquiv hL.symm q'.1), q'.2) = q'
      exact Prod.ext (rgQuotientVertexEquiv_inv_apply hL.symm q'.1) rfl
    have hsuppq'' : (periodicTileEdge n Θ₁ Θ₂ q).toFinset =
        (rgTorusEdgeOrbitSupport
          (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, hblack q hq⟩)).image
          (rgQuotientVertexEquiv hL) := by
      simpa [hdecodeq] using hsuppq
    have hsuppq''' : (periodicTileEdge n Θ₁ Θ₂ q').toFinset =
        (rgTorusEdgeOrbitSupport
          (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q', hblack q' hq'⟩)).image
          (rgQuotientVertexEquiv hL) := by
      simpa [hdecodeq'] using hsuppq'
    change Disjoint (rgTorusEdgeOrbitSupport
        (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q, hblack q hq⟩))
      (rgTorusEdgeOrbitSupport
        (hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL ⟨q', hblack q' hq'⟩))
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have hvq : rgQuotientVertexEquiv hL v ∈ (periodicTileEdge n Θ₁ Θ₂ q).toFinset := by
      rw [hsuppq'']
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hvq' : rgQuotientVertexEquiv hL v ∈ (periodicTileEdge n Θ₁ Θ₂ q').toFinset := by
      rw [hsuppq''']
      exact Finset.mem_image.mpr ⟨v, hv', rfl⟩
    exact Finset.disjoint_left.mp hphysical hvq hvq'
  have hrgconn : ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
      (rgTorusEdgeFamilySupport E : Set
        (QuotientHexVertex (rgPeriodLattice T.basis)))).Connected := by
    have hsupport := hmsosPeriodicPatternToRGEdges_support T n Θ₁ Θ₂ hL U
    have hsupportW : rgTorusEdgeFamilySupport E =
        (periodicPatternSupport n Θ₁ Θ₂ W).image (rgQuotientVertexEquiv hL.symm) := by
      ext v
      rw [hsupport]
      simp [U]
    let f := rgQuotientVertexEquiv hL.symm
    let g : ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ W : Set _)) →g
        ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
          (rgTorusEdgeFamilySupport E : Set _)) :=
      { toFun := fun q => ⟨f q.1, by
          rw [hsupportW]
          exact Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩⟩
        map_rel' := by
          intro q q' h
          obtain ⟨i, hi⟩ := h
          refine ⟨i, ?_⟩
          change f q'.1 = quotientNeighbor (rgPeriodLattice T.basis) (f q.1) i
          rw [← rgQuotientVertexEquiv_neighbor hL.symm]
          exact congrArg f hi }
    have hsurj : Function.Surjective g := by
      intro q
      have hmem : q.1 ∈ (periodicPatternSupport n Θ₁ Θ₂ W).image f := by
        rw [← hsupportW]
        exact q.2
      obtain ⟨v, hv, hvq⟩ := Finset.mem_image.mp hmem
      refine ⟨⟨v, hv⟩, ?_⟩
      apply Subtype.ext
      exact hvq
    exact SimpleGraph.Connected.map g hsurj hconn
  exact ⟨E, hne, hrgmatch, hrgconn⟩

/-- The generic RG size is the number of physical black-anchored lozenges. -/
theorem hmsosPeriodicTilePatternToRG_size
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hblack : PeriodicBlackAnchored W)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ W))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ W : Set _)).Connected) :
    rgTorusPatternSize (hmsosPeriodicTilePatternToRG T n Θ₁ Θ₂ hL W hblack hmatch hconn) = W.card := by
  change (hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL ⟨W, hblack⟩).card = W.card
  exact hmsosPeriodicPatternToRGEdges_card T n Θ₁ Θ₂ hL ⟨W, hblack⟩

/-- The physical triangle support is the RG edge support under the common quotient chart. -/
theorem hmsosPeriodicTilePatternToRG_support
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hblack : PeriodicBlackAnchored W)
    (hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ W))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ W : Set _)).Connected) :
    rgTorusPatternSupport
      (hmsosPeriodicTilePatternToRG T n Θ₁ Θ₂ hL W hblack hmatch hconn) =
        (periodicPatternSupport n Θ₁ Θ₂ W).image (rgQuotientVertexEquiv hL.symm) := by
  let U : HmsosPeriodicPattern n Θ₁ Θ₂ := ⟨W, hblack⟩
  let E := hmsosPeriodicPatternToRGEdges T n Θ₁ Θ₂ hL U
  have hs := hmsosPeriodicPatternToRGEdges_support T n Θ₁ Θ₂ hL U
  change rgTorusEdgeFamilySupport E =
    (periodicPatternSupport n Θ₁ Θ₂ W).image (rgQuotientVertexEquiv hL.symm)
  apply Finset.ext
  intro v
  have hs' := (Finset.ext_iff.mp hs) v
  simpa only [Finset.mem_image] using hs'

/-- The source family of bad witnesses, represented on the interacting-witness carrier.
Its indices are all nonempty connected transverse supports passing the fatness test; there is no
activity or sampled-occurrence filter. -/
abbrev HmsosBadWitnessSupport {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (B : ℝ) :=
  {D : Finset (TransverseTorus n Θ₁ Θ₂) //
    PeriodicSupportConnected D ∧ periodicFootprintBad φ B D}

/-- The RG-carrier pattern corresponding to one bad support and its deterministic stack witness.
The source uses the same constructed periodic witness for every occurrence test. -/
noncomputable def hmsosBadWitnessPattern {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : HmsosBadWitnessSupport φ B) :
    RGTorusPattern (hmsosRgTorusShape n Θ₁ Θ₂) := by
  let W := periodicFootprintWitness φ D.1 L R hR
  have hw := hwitness n Θ₁ Θ₂ φ D.1 D.2.1 R L B hR hL hB hsys D.2.2
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have hblack : PeriodicBlackAnchored W := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := hw.in_tiling hq
    exact projectPeriodicTile_black n Θ₁ Θ₂ e (hφ.1 e he)
  have hmatch : TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ W) :=
    periodicTilePattern_matching n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) hφ
      φ.matching φ.matching_agreement W hw.in_tiling
  exact hmsosPeriodicTilePatternToRG (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂
    (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) W hblack hmatch hw.connected

/-- The bad-witness family `W_h(D)` on the generic RG torus-pattern carrier. Its indices are
all nonempty connected supports passing the fatness test; no activity or sampled-occurrence
filter is used. -/
noncomputable def hmsosBadWitnessFamily {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Finset (RGTorusPattern (hmsosRgTorusShape n Θ₁ Θ₂)) := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact Finset.univ.image (hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ)

/-- The pattern size retains the exact number of physical witness lozenges. -/
theorem hmsosBadWitnessPattern_size {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : HmsosBadWitnessSupport φ B) :
    rgTorusPatternSize (hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ D) =
      (periodicFootprintWitness φ D.1 L R hR).card := by
  unfold hmsosBadWitnessPattern
  dsimp only
  exact hmsosPeriodicTilePatternToRG_size _ _ _ _ _ _ _ _ _

/-- The witness triangle support is transported by the same quotient equivalence as its marks. -/
theorem hmsosBadWitnessPattern_support {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : HmsosBadWitnessSupport φ B) :
    rgTorusPatternSupport (hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ D) =
      (periodicPatternSupport n Θ₁ Θ₂
        (periodicFootprintWitness φ D.1 L R hR)).image
          (rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂).symm) := by
  unfold hmsosBadWitnessPattern
  dsimp only
  exact hmsosPeriodicTilePatternToRG_support _ _ _ _ _ _ _ _ _

/-- The geometric event `𝓑_x(s)`: a bad periodic witness containing `x` and at least `s`
lozenges occurs in the reference matching. Using the full matching makes this a possible-witness
event of the reference tiling, independent of whether defects occur in a sampled fiber. -/
def hmsosBadWitnessEvent {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (RGTorusEdgeOrbit (hmsosRgTorusShape n Θ₁ Θ₂))) :=
  {M | interactingWitnessEvent
    (hmsosBadWitnessFamily C c L R B hR hL hB hsys hwitness φ)
    (rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂).symm x) s M}

/-- The full periodic reference matching on the generic RG edge-orbit carrier. -/
noncomputable def hmsosReferenceMatchingRGEdges {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    Finset (RGTorusEdgeOrbit (hmsosRgTorusShape n Θ₁ Θ₂)) := by
  classical
  let T := hmsosRgTorusShape n Θ₁ Θ₂
  letI : Fintype (RGTorusBlackVertex T) := inferInstance
  exact Finset.univ.image fun b : RGTorusBlackVertex T =>
    hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂)
      ⟨(rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂)
          b.1, φ.matching.descend.orientation
            (rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) b.1)),
        (rgQuotientVertexEquiv_color (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂)
          b.1).trans b.2⟩

/-- Every projected reference lozenge is present in the RG reference matching. -/
theorem hmsosPeriodicPatternToRGEdges_subset_referenceMatching {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (W : Finset (PeriodicTile n Θ₁ Θ₂)) (hblack : PeriodicBlackAnchored W)
    (hW : (W : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    hmsosPeriodicPatternToRGEdges (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂
      (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) ⟨W, hblack⟩ ⊆
        hmsosReferenceMatchingRGEdges φ := by
  classical
  let T := hmsosRgTorusShape n Θ₁ Θ₂
  let hL := hmsosRgPeriodBasis_lattice n Θ₁ Θ₂
  intro e he
  obtain ⟨q, hqW, hcode⟩ := (hmsosPeriodicPatternToRGEdges_mem T n Θ₁ Θ₂ hL
    ⟨W, hblack⟩ e).1 he
  obtain ⟨f, hf, hq⟩ := hW hqW
  subst q
  have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  have horient := projectPeriodicTile_orientation n Θ₁ Θ₂ φ.matching
    (hφ.1 f hf) (φ.matching_agreement f hf)
  have hinj : ∀ v, Function.Injective
      (quotientNeighbor (diagonalLattice n Θ₁ Θ₂) v) :=
    quotientNeighbor_injective_positive n Θ₁ Θ₂
  have hdesc := φ.matching.descend_orientation_of_injective hinj
    (projectPeriodicTile n Θ₁ Θ₂ f).1
  have hmark : (projectPeriodicTile n Θ₁ Θ₂ f).2 =
      φ.matching.descend.orientation (projectPeriodicTile n Θ₁ Θ₂ f).1 := by
    exact horient.trans hdesc.symm
  let b : RGTorusBlackVertex T :=
    ⟨rgQuotientVertexEquiv hL.symm (projectPeriodicTile n Θ₁ Θ₂ f).1,
      (rgQuotientVertexEquiv_color hL.symm
        (projectPeriodicTile n Θ₁ Θ₂ f).1).trans
          (projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf))⟩
  have hbmap : rgQuotientVertexEquiv hL b.1 =
      (projectPeriodicTile n Θ₁ Θ₂ f).1 :=
    rgQuotientVertexEquiv_inv_apply hL.symm _
  have heq : hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
        ⟨projectPeriodicTile n Θ₁ Θ₂ f,
          projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf)⟩ = e := by
    exact hcode
  rw [← heq]
  apply Finset.mem_image.mpr
  refine ⟨b, Finset.mem_univ _, ?_⟩
  change hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
      ⟨(rgQuotientVertexEquiv hL b.1,
        φ.matching.descend.orientation (rgQuotientVertexEquiv hL b.1)), _⟩ =
    hmsosPeriodicTileCodeEquiv T n Θ₁ Θ₂ hL
      ⟨projectPeriodicTile n Θ₁ Θ₂ f,
        projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf)⟩
  simp only [hmsosPeriodicTileCodeEquiv]
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (rgQuotientVertexEquiv hL.symm) hbmap
  · calc
      φ.matching.descend.orientation (rgQuotientVertexEquiv hL b.1) =
          φ.matching.descend.orientation (projectPeriodicTile n Θ₁ Θ₂ f).1 :=
        congrArg φ.matching.descend.orientation hbmap
      _ = (projectPeriodicTile n Θ₁ Θ₂ f).2 := hmark.symm

/-- A defect in one of the two independent periodic gases, retaining its copy label and complete
quotient support. The finite support carrier includes wrapping and whole-torus supports.
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
abbrev HmsosTwoCopyDefect (n Θ₁ Θ₂ : ℕ+) :=
  Fin 2 × Finset (TransverseTorus n Θ₁ Θ₂)

/-- The union of the actual reference footprints of the defects in a two-copy component.
(the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
@[expose] noncomputable def hmsosBoundaryComponentFootprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) : Finset (PeriodicTile n Θ₁ Θ₂) :=
  C.biUnion fun d => periodicFootprintPattern φ d.2

/-- The union `U` of all transverse supports in a two-copy component. -/
@[expose] noncomputable def hmsosBoundaryComponentUnionSupport {n Θ₁ Θ₂ : ℕ+}
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) : Finset (TransverseTorus n Θ₁ Θ₂) :=
  C.biUnion fun d => d.2

/-- Two support types are adjacent in the two-copy overlap graph when their supports intersect
or contain quotient `*`-neighbors. The copy tag is retained on the graph vertices; interaction
uses the uncolored transverse supports (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
def hmsosTwoCopySupportsTouch {n Θ₁ Θ₂ : ℕ+}
    (D E : Finset (TransverseTorus n Θ₁ Θ₂)) : Prop :=
  ∃ v ∈ D, ∃ w ∈ E,
    quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w

private theorem hmsosQuotientSqStarAdj_symm {n Θ₁ Θ₂ : ℕ+}
    {v w : TransverseTorus n Θ₁ Θ₂}
    (hvw : quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w) :
    quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) w v := by
  rcases hvw with heq | ⟨x, y, hx, hy, hadj⟩
  · exact Or.inl heq.symm
  · refine Or.inr ⟨y, x, hy, hx, ?_⟩
    rcases hadj with ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
      show y.2 - x.2 = -(x.2 - y.2) by omega,
      Int.natAbs_neg, Int.natAbs_neg]
    exact hdist

/-- The graph on a finite set of present defects in the two independent copies. -/
def hmsosTwoCopyOverlapGraph {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) :
    SimpleGraph {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present} where
  Adj a b := a.1 ≠ b.1 ∧ hmsosTwoCopySupportsTouch a.1.2 b.1.2
  symm := ⟨by
    intro a b h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨v, hv, w, hw, hvw⟩
    exact ⟨w, hw, v, hv, hmsosQuotientSqStarAdj_symm hvw⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

/-- The union component of the occupied two-copy overlap graph containing `root`. It consists
of all present defect types reachable from that root by a finite chain of support-overlap edges.
In applications `root` is chosen among defects whose footprints meet the reference window. -/
noncomputable def hmsosBoundaryComponent {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}) :
    Finset (HmsosTwoCopyDefect n Θ₁ Θ₂) := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  exact (Finset.univ.filter fun d :
      {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present} =>
        (hmsosTwoCopyOverlapGraph present).Reachable root d).image Subtype.val

/-- The chosen root is in its overlap component. -/
theorem hmsosBoundaryComponent_root_mem {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}) :
    root.1 ∈ hmsosBoundaryComponent present root := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  apply Finset.mem_image.mpr
  refine ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact SimpleGraph.Reachable.refl _

/-- Every support defect in an overlap component was present in the original two-copy family. -/
theorem hmsosBoundaryComponent_subset_present {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}) :
    hmsosBoundaryComponent present root ⊆ present := by
  classical
  intro d hd
  obtain ⟨e, he, hval⟩ := Finset.mem_image.mp hd
  subst d
  exact e.2

/-- Every two defects in the defined boundary component are joined by an overlap path through
present defects. -/
theorem hmsosBoundaryComponent_connected {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
    {a b : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}}
    (ha : a.1 ∈ hmsosBoundaryComponent present root)
    (hb : b.1 ∈ hmsosBoundaryComponent present root) :
    (hmsosTwoCopyOverlapGraph present).Reachable a b := by
  classical
  obtain ⟨a', ha', hval⟩ := Finset.mem_image.mp ha
  have hae : a' = a := Subtype.ext hval
  subst a'
  obtain ⟨b', hb', hval⟩ := Finset.mem_image.mp hb
  have hbe : b' = b := Subtype.ext hval
  subst b'
  have hA := (Finset.mem_filter.mp ha').2
  have hB := (Finset.mem_filter.mp hb').2
  exact hA.symm.trans hB

/-- The support union of an overlap component is connected in the periodic support sense. Each
individual defect support is connected, and each overlap edge joins equal or star-adjacent
quotient sites. The quotient graph formulation makes this valid for supports that wrap around
the torus. (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`].) -/
theorem hmsosBoundaryComponentUnionSupport_connected {n Θ₁ Θ₂ : ℕ+}
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
    (hsupport : ∀ d ∈ present, PeriodicSupportConnected d.2) :
    PeriodicSupportConnected
      (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)) := by
  classical
  let C := hmsosBoundaryComponent present root
  let U := hmsosBoundaryComponentUnionSupport C
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let G := quotientSupportGraph Q
  let H := G.induce (U : Set (TransverseTorus n Θ₁ Θ₂))
  have hCmem {d : HmsosTwoCopyDefect n Θ₁ Θ₂} (hd : d ∈ C) : d ∈ present := by
    obtain ⟨e, he, hval⟩ := Finset.mem_image.mp hd
    subst d
    exact e.2
  have hrootInC : root.1 ∈ C := by
    exact hmsosBoundaryComponent_root_mem present root
  have hrootSupport := hsupport root.1 root.2
  obtain ⟨x₀, hx₀⟩ := hrootSupport.1
  have hx₀U : (x₀ : TransverseTorus n Θ₁ Θ₂) ∈ U := by
    apply Finset.mem_biUnion.mpr
    exact ⟨root.1, hrootInC, hx₀⟩
  let v₀ : ↥(U : Set (TransverseTorus n Θ₁ Θ₂)) := ⟨x₀, hx₀U⟩
  have hcomponentOfReachable
      {d e : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}}
      (hdC : d.1 ∈ C) (hde : (hmsosTwoCopyOverlapGraph present).Reachable d e) :
      e.1 ∈ C := by
    obtain ⟨q, hq, hqval⟩ := Finset.mem_image.mp hdC
    have hdroot : (hmsosTwoCopyOverlapGraph present).Reachable root q :=
      (Finset.mem_filter.mp hq).2
    have hdroot' : (hmsosTwoCopyOverlapGraph present).Reachable root d := by
      have hqd : q = d := Subtype.ext hqval
      simpa only [hqd] using hdroot
    apply Finset.mem_image.mpr
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdroot'.trans hde⟩, rfl⟩
  have localReach (d : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
      (hdC : d.1 ∈ C) {x y : TransverseTorus n Θ₁ Θ₂}
      (hx : x ∈ d.1.2) (hy : y ∈ d.1.2) :
      H.Reachable
        ⟨x, Finset.mem_biUnion.mpr ⟨d.1, hdC, hx⟩⟩
        ⟨y, Finset.mem_biUnion.mpr ⟨d.1, hdC, hy⟩⟩ := by
    let f : (G.induce (d.1.2 : Set (TransverseTorus n Θ₁ Θ₂))) →g H :=
      { toFun := fun z => ⟨z.1, Finset.mem_biUnion.mpr ⟨d.1, hdC, z.2⟩⟩
        map_rel' := by intro a b hab; exact hab }
    have hconn := (hsupport d.1 d.2).quotientGraph
    exact (hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map f
  let rootSite (d : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}) :=
    Classical.choose (hsupport d.1 d.2).1
  have rootSite_mem (d : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}) :
      rootSite d ∈ d.1.2 := Classical.choose_spec (hsupport d.1 d.2).1
  have rootSite_inU (d : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
      (hdC : d.1 ∈ C) : rootSite d ∈ U :=
    Finset.mem_biUnion.mpr ⟨d.1, hdC, rootSite_mem d⟩
  have edgeReach
      {d e : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}}
      (hdC : d.1 ∈ C) (heC : e.1 ∈ C)
      (hde : (hmsosTwoCopyOverlapGraph present).Adj d e) :
      H.Reachable ⟨rootSite d, rootSite_inU d hdC⟩ ⟨rootSite e, rootSite_inU e heC⟩ := by
    obtain ⟨u, hu, v, hv, huv⟩ := hde.2
    have hru := rootSite_mem d
    have hrv := rootSite_mem e
    have huvReach : H.Reachable
        ⟨u, Finset.mem_biUnion.mpr ⟨d.1, hdC, hu⟩⟩
        ⟨v, Finset.mem_biUnion.mpr ⟨e.1, heC, hv⟩⟩ := by
      by_cases heq : u = v
      · subst v
        exact .rfl
      · have hadj : H.Adj
            ⟨u, Finset.mem_biUnion.mpr ⟨d.1, hdC, hu⟩⟩
            ⟨v, Finset.mem_biUnion.mpr ⟨e.1, heC, hv⟩⟩ := ⟨heq, huv⟩
        exact hadj.reachable
    have hleft := localReach d hdC hru hu
    have hright := localReach e heC hv hrv
    exact hleft.trans (huvReach.trans hright)
  have rootsWalk
      {d e : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present}}
      (p : (hmsosTwoCopyOverlapGraph present).Walk d e) (hdC : d.1 ∈ C) :
      H.Reachable ⟨rootSite d, rootSite_inU d hdC⟩
        ⟨rootSite e, rootSite_inU e (hcomponentOfReachable hdC p.reachable)⟩ := by
    induction p with
    | nil => exact .rfl
    | @cons a b c hab p ih =>
      have hbC : b.1 ∈ C := hcomponentOfReachable hdC hab.reachable
      exact (edgeReach hdC hbC hab).trans (ih hbC)
  have rootsReach
      (d e : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
      (hdC : d.1 ∈ C) (heC : e.1 ∈ C) :
      H.Reachable ⟨rootSite d, rootSite_inU d hdC⟩ ⟨rootSite e, rootSite_inU e heC⟩ := by
    obtain ⟨p⟩ := hmsosBoundaryComponent_connected present root hdC heC
    exact rootsWalk p hdC
  have hAllReach {x y : TransverseTorus n Θ₁ Θ₂} (hx : x ∈ U) (hy : y ∈ U) :
      H.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    obtain ⟨d, hdC, hxd⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨e, heC, hye⟩ := Finset.mem_biUnion.mp hy
    have hdP := hCmem hdC
    have heP := hCmem heC
    let d' : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present} := ⟨d, hdP⟩
    let e' : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present} := ⟨e, heP⟩
    have hrd := rootSite_mem d'
    have hre := rootSite_mem e'
    have hleft := localReach d' hdC hxd hrd
    have hmid := rootsReach d' e' hdC heC
    have hright := localReach e' heC hre hye
    exact hleft.trans (hmid.trans hright)
  have hgraph : H.Connected := by
    apply SimpleGraph.connected_iff_exists_forall_reachable H |>.mpr
    refine ⟨v₀, ?_⟩
    intro v
    exact hAllReach hx₀U v.2
  exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph U).2
    hgraph

/-- Every component footprint lies in the footprint of its union support. -/
theorem hmsosBoundaryComponentFootprint_subset_unionFootprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) :
    hmsosBoundaryComponentFootprint φ C ⊆
      periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport C) := by
  classical
  intro q hq
  obtain ⟨d, hd, hq⟩ := Finset.mem_biUnion.mp hq
  have hsub := periodicFootprintPattern_mono φ
    (Finset.subset_biUnion_of_mem (fun d => d.2) hd)
  exact hsub hq

/-- Inclusion of quotient supports enlarges the complete covered flat region and its diameter.
The diameter monotonicity is applied on the compact torus, so no systole hypothesis enters. -/
theorem hmsosPeriodicCoveredDiameter_mono {n Θ₁ Θ₂ : ℕ+}
    {V W : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))}
    (hVW : V ⊆ W) :
    periodicCoveredDiameter n Θ₁ Θ₂ V ≤ periodicCoveredDiameter n Θ₁ Θ₂ W := by
  let f : FlatDiagonalTorus n Θ₁ Θ₂ →
      GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂ :=
    orthonormalTorusEquiv n Θ₁ Θ₂
  have hregion : periodicCoveredSupportRegion n Θ₁ Θ₂ V ⊆
      periodicCoveredSupportRegion n Θ₁ Θ₂ W := by
    rintro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨u, hVW hu, z, hz, rfl⟩
  have himage : f '' periodicCoveredSupportRegion n Θ₁ Θ₂ V ⊆
      f '' periodicCoveredSupportRegion n Θ₁ Θ₂ W := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hregion hx, rfl⟩
  have hbounded : Bornology.IsBounded
      (f '' periodicCoveredSupportRegion n Θ₁ Θ₂ W) :=
    (isCompact_orthonormalTorus_univ n Θ₁ Θ₂).isBounded.subset (Set.subset_univ _)
  change Metric.diam (f '' periodicCoveredSupportRegion n Θ₁ Θ₂ V) ≤
    Metric.diam (f '' periodicCoveredSupportRegion n Θ₁ Θ₂ W)
  exact Metric.diam_mono himage hbounded

/-- The covered region of the component footprints lies in the covered region of the union
support footprint, with the corresponding diameter bound. -/
theorem hmsosBoundaryComponent_diameter_le_unionFootprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) :
    periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C)) ≤
      periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂
          (periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport C))) := by
  apply hmsosPeriodicCoveredDiameter_mono
  exact periodicPatternSupport_mono n Θ₁ Θ₂
    (hmsosBoundaryComponentFootprint_subset_unionFootprint φ C)

/-- The endpoint support and covered region of the boundary component's complete footprint
union. The region uses all quotient lifts, so this definition includes noncontractible
components. -/
@[expose] noncomputable def hmsosBoundaryComponentCoveredRegion {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂)) : Set (FlatDiagonalTorus n Θ₁ Θ₂) :=
  periodicCoveredSupportRegion n Θ₁ Θ₂
    (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C))

/-- A component footprint meets the reference window when one of its lozenges has an endpoint
in that window, the convention for `footprint meet A` in the source. -/
def hmsosBoundaryComponentMeetsWindow {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂) : Prop :=
  ∃ d ∈ C, ∃ t ∈ periodicFootprintPattern φ d.2,
    t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A

/-- A component footprint leaves the radius ball when one of its lozenges has an endpoint
outside it (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
def hmsosBoundaryComponentLeavesBall {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) : Prop :=
  ∃ d ∈ C, ∃ t ∈ periodicFootprintPattern φ d.2,
    t.1 ∉ hmsosReferenceBall o r ∨
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∉ hmsosReferenceBall o r

/-- If a two-copy component has a footprint touching `A` and a footprint leaving the radius
ball, the component footprint union contains endpoint triangles witnessing both facts, and both
triangle anchors lie in its covered region. In particular, when `A` is in the half-radius ball,
 gives flat diameter at least `r / 12 - 8` without a systole restriction. -/
 theorem hmsosBoundaryComponent_endpoints {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ C o r) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∃ y ∉ hmsosReferenceBall o r,
        quotientTriangleAnchor n Θ₁ Θ₂ x ∈ hmsosBoundaryComponentCoveredRegion φ C ∧
        quotientTriangleAnchor n Θ₁ Θ₂ y ∈ hmsosBoundaryComponentCoveredRegion φ C ∧
        x ∈ periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C) ∧
        y ∈ periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C) := by
  classical
  obtain ⟨d, hd, t, ht, hxEdge⟩ := hmeet
  obtain ⟨e, he, u, hu, hyEdge⟩ := hleaves
  let x := if hx' : t.1 ∈ A then t.1 else quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2
  let y := if hy' : u.1 ∉ hmsosReferenceBall o r then u.1 else
    quotientNeighbor (diagonalLattice n Θ₁ Θ₂) u.1 u.2
  have hxA : x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    by_cases h : t.1 ∈ A
    · simpa [x, h] using h
    · simpa [x, h] using hxEdge.resolve_left h
  have hyOut : y ∉ hmsosReferenceBall o r := by
    by_cases h : u.1 ∉ hmsosReferenceBall o r
    · simpa [y, h] using h
    · simpa [y, h] using hyEdge.resolve_left h
  have hxFoot : x = t.1 ∨ x = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 := by
    by_cases h : t.1 ∈ A <;> simp [x, h]
  have hyFoot : y = u.1 ∨ y = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) u.1 u.2 := by
    by_cases h : u.1 ∉ hmsosReferenceBall o r <;> simp [y, h]
  have hxSupport : x ∈ periodicPatternSupport n Θ₁ Θ₂
      (hmsosBoundaryComponentFootprint φ C) := by
    simp only [periodicPatternSupport, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨t, Finset.mem_biUnion.mpr ⟨d, hd, ht⟩, hxFoot⟩
  have hySupport : y ∈ periodicPatternSupport n Θ₁ Θ₂
      (hmsosBoundaryComponentFootprint φ C) := by
    simp only [periodicPatternSupport, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨u, Finset.mem_biUnion.mpr ⟨e, he, hu⟩, hyFoot⟩
  have hxCovered : quotientTriangleAnchor n Θ₁ Θ₂ x ∈
      hmsosBoundaryComponentCoveredRegion φ C := by
    let v := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) x
    have hv : quotientHex (diagonalLattice n Θ₁ Θ₂) v = x :=
      quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) x
    apply Set.mem_iUnion.mpr
    refine ⟨v, ?_⟩
    apply Set.mem_iUnion.mpr
    refine ⟨hv ▸ hxSupport, ?_⟩
    have hanchor : quotientTriangleAnchor n Θ₁ Θ₂ x =
        flatTorusProjection n Θ₁ Θ₂ (latticePoint v.1) := by
      rw [← hv, quotientTriangleAnchor_projection]
    rw [hanchor]
    exact Set.mem_image_of_mem _ (latticePoint_mem_triangleRegion v)
  have hyCovered : quotientTriangleAnchor n Θ₁ Θ₂ y ∈
      hmsosBoundaryComponentCoveredRegion φ C := by
    let v := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) y
    have hv : quotientHex (diagonalLattice n Θ₁ Θ₂) v = y :=
      quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) y
    apply Set.mem_iUnion.mpr
    refine ⟨v, ?_⟩
    apply Set.mem_iUnion.mpr
    refine ⟨hv ▸ hySupport, ?_⟩
    have hanchor : quotientTriangleAnchor n Θ₁ Θ₂ y =
        flatTorusProjection n Θ₁ Θ₂ (latticePoint v.1) := by
      rw [← hv, quotientTriangleAnchor_projection]
    rw [hanchor]
    exact Set.mem_image_of_mem _ (latticePoint_mem_triangleRegion v)
  exact ⟨x, hxA, y, hyOut, hxCovered, hyCovered, hxSupport, hySupport⟩

/-- The two endpoint triangles from a boundary-reaching component are separated by at least
`r/2` in the quotient honeycomb graph metric. This is the graph-diameter clause before applying
 to compare it with flat diameter. -/
theorem hmsosBoundaryComponent_graphDistance_ge {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ C o r) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      ∃ y, y ∉ hmsosReferenceBall o r ∧
        x ∈ periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C) ∧
        y ∈ periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C) ∧
        ((r / 2 : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y := by
  obtain ⟨x, hxA, y, hyOut, _, _, hxSupport, hySupport⟩ :=
    hmsosBoundaryComponent_endpoints φ C A o r hA hmeet hleaves
  refine ⟨x, hxA, y, hyOut, hxSupport, hySupport, ?_⟩
  let G := honeycombTorus n Θ₁ Θ₂
  have hxball := hA hxA
  change G.edist x o < ((r / 2 : ℕ) : ℕ∞) at hxball
  change ¬ G.edist y o < (r : ℕ∞) at hyOut
  by_contra hxy
  have hxy' : G.edist x y < ((r / 2 : ℕ) : ℕ∞) := lt_of_not_ge hxy
  have hyx' : G.edist y x < ((r / 2 : ℕ) : ℕ∞) := by
    rw [G.edist_comm]
    exact hxy'
  have hsum : G.edist y x + G.edist x o <
      ((r / 2 : ℕ) : ℕ∞) + ((r / 2 : ℕ) : ℕ∞) :=
    ENat.add_lt_add hyx' hxball
  have hcast : ((r / 2 : ℕ) : ℕ∞) + ((r / 2 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
    norm_cast
    omega
  have hyo : G.edist y o < (r : ℕ∞) :=
    (G.edist_triangle (u := y) (v := x) (w := o)).trans_lt
      (hsum.trans_le hcast)
  exact hyOut hyo

/-- Two points in the covered triangle region force the covered flat diameter to be at least
their flat distance. This is the final metric step used after a boundary component supplies its
inside and outside footprint points (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosCoveredDiameter_ge_of_pairDistance {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    {x y : FlatDiagonalTorus n Θ₁ Θ₂} {d : ℝ}
    (hx : x ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ V)
    (hy : y ∈ periodicCoveredSupportRegion n Θ₁ Θ₂ V)
    (hxy : d ≤ flatTorusDist n Θ₁ Θ₂ x y) :
    d ≤ periodicCoveredDiameter n Θ₁ Θ₂ V := by
  let f : FlatDiagonalTorus n Θ₁ Θ₂ →
      GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂ :=
    orthonormalTorusEquiv n Θ₁ Θ₂
  let S := periodicCoveredSupportRegion n Θ₁ Θ₂ V
  have hbounded : Bornology.IsBounded (f '' S) :=
    (isCompact_orthonormalTorus_univ n Θ₁ Θ₂).isBounded.subset (Set.subset_univ _)
  have hdiam := Metric.dist_le_diam_of_mem hbounded
    (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy)
  change d ≤ Metric.diam (f '' S)
  change d ≤ flatTorusDist n Θ₁ Θ₂ x y at hxy
  have hdist : dist (f x) (f y) = flatTorusDist n Θ₁ Θ₂ x y := rfl
  rw [hdist] at hdiam
  exact hxy.trans hdiam

/-- A reference-graph ball exit gives a linear flat-diameter lower bound for any covered region
containing the two endpoint triangles. The proof uses the quotient honeycomb comparison, so it
also covers paths that wrap around the torus (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosCoveredDiameter_ge_of_ball_escape {n Θ₁ Θ₂ : ℕ+}
    (V : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (o x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hx : x ∈ hmsosReferenceBall o (r / 2))
    (hy : y ∉ hmsosReferenceBall o r)
    (hxV : quotientTriangleAnchor n Θ₁ Θ₂ x ∈
      periodicCoveredSupportRegion n Θ₁ Θ₂ V)
    (hyV : quotientTriangleAnchor n Θ₁ Θ₂ y ∈
      periodicCoveredSupportRegion n Θ₁ Θ₂ V) :
    (r : ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂ V := by
  classical
  let G := honeycombTorus n Θ₁ Θ₂
  change G.edist x o < ((r / 2 : ℕ) : ℕ∞) at hx
  change ¬ G.edist y o < (r : ℕ∞) at hy
  obtain ⟨p, hpUpper, _⟩ := hmsosHoneycombTorusMetricComparison n (v := x) (w := y)
  have hxfinite : G.edist x o ≠ ⊤ := ne_top_of_lt hx
  obtain ⟨q, hq⟩ := G.exists_walk_of_edist_ne_top hxfinite
  have hqsmall : q.length < r / 2 := by
    have hh : (q.length : ℕ∞) < ((r / 2 : ℕ) : ℕ∞) := hq.trans_lt hx
    exact ENat.natCast_lt_natCast.mp hh
  let w := q.reverse.append p
  have hrle : r ≤ q.length + p.length := by
    by_contra hn
    have htotal : w.length < r := by
      have hn' : q.length + p.length < r := Nat.lt_of_not_ge hn
      simpa [w] using hn'
    have hball : G.edist y o < (r : ℕ∞) := by
      have hle := G.edist_le w.reverse
      have hlen : w.reverse.length = w.length := SimpleGraph.Walk.length_reverse _
      rw [hlen] at hle
      exact hle.trans_lt (by exact_mod_cast htotal)
    exact hy hball
  have hplower : r / 2 ≤ p.length := by omega
  have hplowerR : (r : ℝ) / 2 - 1 ≤ (p.length : ℝ) := by
    have hfloor : r < 2 * (r / 2 + 1) := by omega
    have hfloorR : (r : ℝ) < 2 * ((r / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hfloor
    have hcast : ((r / 2 : ℕ) : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hplower
    linarith
  have hflat : (r : ℝ) / 12 - 8 ≤ flatTorusDist n Θ₁ Θ₂
      (quotientTriangleAnchor n Θ₁ Θ₂ x) (quotientTriangleAnchor n Θ₁ Θ₂ y) := by
    have hupper := hpUpper
    change (p.length : ℝ) ≤ 6 * flatTorusDist n Θ₁ Θ₂
      (quotientTriangleAnchor n Θ₁ Θ₂ x) (quotientTriangleAnchor n Θ₁ Θ₂ y) + 8 at hupper
    linarith
  exact hmsosCoveredDiameter_ge_of_pairDistance V hxV hyV hflat

/-- A boundary component reaching from the half-radius window to outside the radius ball has
covered flat diameter at least `r / 12 - 8`. The graph-ball exit is the source `r / 2` lower
bound; the quotient honeycomb comparison converts it to the flat metric with no systole
assumption (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosBoundaryComponent_diameter_ge {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (C : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ C A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ C o r) :
    (r : ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C)) := by
  obtain ⟨x, hxA, y, hyOut, hxCovered, hyCovered, hxSupport, hySupport⟩ :=
    hmsosBoundaryComponent_endpoints φ C A o r hA hmeet hleaves
  exact hmsosCoveredDiameter_ge_of_ball_escape
    (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ C)) o x y r
    (hA hxA) hyOut hxCovered hyCovered

/-- A fat connected support whose footprint has diameter at least `r/2` produces the source
possible-witness event on the actual reference matching (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
The union-support construction and connectedness of the two-copy overlap component are separate
geometric inputs to this helper. -/
theorem hmsosBadWitnessEvent_of_footprintDiameter {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) (hbad : periodicFootprintBad φ B D)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (r : ℝ) (hr : 0 ≤ r)
    (hdiam : r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)))
    (harea : C * L / B ≤ c / R ^ 2) :
    hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x
      (Nat.floor (c * R * r / 2)) := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let d : HmsosBadWitnessSupport φ B := ⟨D, hD, hbad⟩
  let W := periodicFootprintWitness φ D L R hR
  let P := hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ d
  have hw := hwitness n Θ₁ Θ₂ φ D hD R L B hR hL hB hsys hbad
  have hsize := hmsosBadWitnessPattern_size C c L R B hR hL hB hsys hwitness φ d
  have hsupp := hmsosBadWitnessPattern_support C c L R B hR hL hB hsys hwitness φ d
  have hxW : x ∈ periodicPatternSupport n Θ₁ Θ₂ W :=
    periodicPatternSupport_mono n Θ₁ Θ₂ hw.contains hx
  have hroot :
      rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂).symm x ∈
        rgTorusPatternSupport P := by
    rw [hsupp]
    exact Finset.mem_image.mpr ⟨x, hxW, rfl⟩
  have hdiamW : periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) ≤
        periodicCoveredDiameter n Θ₁ Θ₂ (periodicPatternSupport n Θ₁ Θ₂ W) :=
    (hw.area_diameter harea).2
  have hcard : (Nat.floor (c * R * r / 2) : ℝ) ≤ W.card := by
    have hRpos : 0 < R := by linarith
    have hsystole : 0 < flatTorusSystole n Θ₁ Θ₂ :=
      flatTorusSystole_pos n Θ₁ Θ₂
    have hcpos : 0 < c := by nlinarith [hsys]
    have hcrpos : 0 < c * R := mul_pos hcpos hRpos
    have hfloor : (Nat.floor (c * R * r / 2) : ℝ) ≤ c * R * r / 2 :=
      Nat.floor_le (by positivity)
    calc
      (Nat.floor (c * R * r / 2) : ℝ) ≤ c * R * (r / 2) := by
        calc
          (Nat.floor (c * R * r / 2) : ℝ) ≤ c * R * r / 2 := hfloor
          _ = c * R * (r / 2) := by ring
      _ ≤ c * R * periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) := by
        exact mul_le_mul_of_nonneg_left hdiam hcrpos.le
      _ ≤ c * R * periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ W) := by
        exact mul_le_mul_of_nonneg_left hdiamW hcrpos.le
      _ ≤ W.card := (hw.area_diameter harea).1
  have hsizeNat : Nat.floor (c * R * r / 2) ≤ rgTorusPatternSize P := by
    rw [hsize]
    exact_mod_cast hcard
  have hmem : P ∈ hmsosBadWitnessFamily C c L R B hR hL hB hsys hwitness φ := by
    change P ∈ Finset.univ.image
      (hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ)
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hocc : P.1 ⊆ hmsosReferenceMatchingRGEdges φ := by
    have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    have hblack : PeriodicBlackAnchored W := by
      intro q hq
      obtain ⟨f, hf, rfl⟩ := hw.in_tiling hq
      exact projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf)
    change hmsosPeriodicPatternToRGEdges (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂
      (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) ⟨W, hblack⟩ ⊆ _
    exact hmsosPeriodicPatternToRGEdges_subset_referenceMatching φ W
      hblack hw.in_tiling
  change interactingWitnessEvent _ _ _ (hmsosReferenceMatchingRGEdges φ)
  exact ⟨P, hmem, hroot, hsizeNat, hocc⟩

/-- The possible-witness event decreases when its required lozenge count decreases. -/
theorem hmsosBadWitnessEvent_mono {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    {s t : ℕ} (hst : s ≤ t)
    {M : Finset (RGTorusEdgeOrbit (hmsosRgTorusShape n Θ₁ Θ₂))}
    (hM : M ∈ hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x t) :
    M ∈ hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x s := by
  change interactingWitnessEvent _ _ t M at hM
  change interactingWitnessEvent _ _ s M
  rcases hM with ⟨P, hP, hx, hsize, hM⟩
  exact ⟨P, hP, hx, hst.trans hsize, hM⟩

/-- A fat connected support gives any integer size cutoff below the deterministic witness size.
This separates the witness-event carrier from the geometric estimate used to establish the
cutoff (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosBadWitnessEvent_of_witnessCard {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) (hbad : periodicFootprintBad φ B D)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D))
    (s : ℕ)
    (hsize : (s : ℝ) ≤ (periodicFootprintWitness φ D L R hR).card) :
    hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x s := by
  classical
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    TiltedIsing.Impl.Tetris.transverseQuotientSites_finite
      (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Fintype (TransverseTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let d : HmsosBadWitnessSupport φ B := ⟨D, hD, hbad⟩
  let W := periodicFootprintWitness φ D L R hR
  let P := hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ d
  have hw := hwitness n Θ₁ Θ₂ φ D hD R L B hR hL hB hsys hbad
  have hsizePattern := hmsosBadWitnessPattern_size C c L R B hR hL hB hsys hwitness φ d
  have hsupp := hmsosBadWitnessPattern_support C c L R B hR hL hB hsys hwitness φ d
  have hxW : x ∈ periodicPatternSupport n Θ₁ Θ₂ W :=
    periodicPatternSupport_mono n Θ₁ Θ₂ hw.contains hx
  have hroot :
      rgQuotientVertexEquiv (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂).symm x ∈
        rgTorusPatternSupport P := by
    rw [hsupp]
    exact Finset.mem_image.mpr ⟨x, hxW, rfl⟩
  have hsizeNat : s ≤ rgTorusPatternSize P := by
    rw [hsizePattern]
    exact_mod_cast hsize
  have hmem : P ∈ hmsosBadWitnessFamily C c L R B hR hL hB hsys hwitness φ := by
    change P ∈ Finset.univ.image
      (hmsosBadWitnessPattern C c L R B hR hL hB hsys hwitness φ)
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hocc : P.1 ⊆ hmsosReferenceMatchingRGEdges φ := by
    have hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    have hblack : PeriodicBlackAnchored W := by
      intro q hq
      obtain ⟨f, hf, rfl⟩ := hw.in_tiling hq
      exact projectPeriodicTile_black n Θ₁ Θ₂ f (hφ.1 f hf)
    change hmsosPeriodicPatternToRGEdges (hmsosRgTorusShape n Θ₁ Θ₂) n Θ₁ Θ₂
      (hmsosRgPeriodBasis_lattice n Θ₁ Θ₂) ⟨W, hblack⟩ ⊆ _
    exact hmsosPeriodicPatternToRGEdges_subset_referenceMatching φ W
      hblack hw.in_tiling
  change interactingWitnessEvent _ _ _ (hmsosReferenceMatchingRGEdges φ)
  exact ⟨P, hmem, hroot, hsizeNat, hocc⟩

/-- Geometric bad-case bridge for a two-copy component with connected union support. Its
component endpoints give the additive diameter bound; footprint monotonicity transfers that
bound to `P_h(U)`, and the periodic witness event is evaluated in the actual reference matching.
The explicit `max` keeps the witness scale nonnegative for small radii. -/
theorem hmsosBadWitnessEvent_of_boundaryComponent {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L)
    (hB : C * L ≤ B) (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (K : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ K A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ K o r)
    (hUconn : PeriodicSupportConnected (hmsosBoundaryComponentUnionSupport K))
    (hbad : periodicFootprintBad φ B (hmsosBoundaryComponentUnionSupport K))
    (harea : C * L / B ≤ c / R ^ 2) :
    ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      hmsosReferenceMatchingRGEdges φ ∈
        hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x
          (Nat.floor (c * R * max 0 ((r : ℝ) / 6 - 16) / 2)) := by
  obtain ⟨x, hxA, y, hyout, hxCovered, hyCovered, hxComp, hyComp⟩ :=
    hmsosBoundaryComponent_endpoints φ K A o r hA hmeet hleaves
  have hdiamComp : (r : ℝ) / 12 - 8 ≤
      periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ K)) :=
    hmsosBoundaryComponent_diameter_ge φ K A o r hA hmeet hleaves
  have hdiamU : periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ (hmsosBoundaryComponentFootprint φ K)) ≤
      periodicCoveredDiameter n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂
          (periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport K))) :=
    hmsosBoundaryComponent_diameter_le_unionFootprint φ K
  let ρ : ℝ := max 0 ((r : ℝ) / 6 - 16)
  have hρ : 0 ≤ ρ := by positivity
  have hρdiam : ρ / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂
        (periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport K))) := by
    by_cases hsmall : (r : ℝ) / 6 - 16 ≤ 0
    · have hnonneg : 0 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂
            (periodicFootprintPattern φ (hmsosBoundaryComponentUnionSupport K))) :=
        Metric.diam_nonneg
      simpa [ρ, max_eq_left hsmall] using hnonneg
    · have hmax : ρ = (r : ℝ) / 6 - 16 := max_eq_right (le_of_not_ge hsmall)
      rw [hmax]
      nlinarith [hdiamComp, hdiamU]
  have harea' : C * L / B ≤ c / R ^ 2 := harea
  exact ⟨x, hxA,
    hmsosBadWitnessEvent_of_footprintDiameter C c L R B hR hL hB hsys hwitness φ
      (hmsosBoundaryComponentUnionSupport K) hUconn hbad x
      (by
        have hsubset := hmsosBoundaryComponentFootprint_subset_unionFootprint φ K
        exact (periodicPatternSupport_mono n Θ₁ Θ₂ hsubset) hxComp)
      ρ hρ hρdiam harea'⟩

/-- Source-scale bad case for an occupied two-copy boundary component. The component is the
rooted overlap-graph component, its support union is connected, and its footprint is bad. 
gives a flat-diameter bound with an additive constant; for smaller radii the bad footprint's own
cardinality supplies the required witness size. The resulting event scale is the absolute
constant `min (c / 24) (C^2 / 96)` times `R*r`, a permissible shrinking of the source witness
constant (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
/-
## Pointwise helper — geometric-regime form

Lean statement, verbatim:

```lean
theorem hmsosConditionalLocality_badCase_of_geometric_regime {n Θ₁ Θ₂ : ℕ+}
 (C c L R B: ℝ) (hC: 0 < C) (hc: 0 < c)
 (hR: 2 ≤ R) (hL: C * R ^ 2 ≤ L) (hB: C * L ≤ B)
 (hsys: R ≤ c * flatTorusSystole n Θ₁ Θ₂)
 (hwitness: PeriodicFootprintWitnesses C c)
 (φ : PeriodicFootprintReference n Θ₁ Θ₂)
 (present: Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
 (root: {d: HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
 (hsupport: ∀ d ∈ present, PeriodicSupportConnected d.2)
 (A: HmsosReferenceWindow n Θ₁ Θ₂)
 (o: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r: ℕ)
 (hA: (A: Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
 hmsosReferenceBall o (r / 2))
 (hmeet: hmsosBoundaryComponentMeetsWindow φ
 (hmsosBoundaryComponent present root) A)
 (hleaves: hmsosBoundaryComponentLeavesBall φ
 (hmsosBoundaryComponent present root) o r)
 (hbad: periodicFootprintBad φ B
 (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)))
 (harea: C * L / B ≤ c / R ^ 2):
 PeriodicSupportConnected
 (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)) ∧
 ∃ x ∈ (A: Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
 ∃ y, y ∉ hmsosReferenceBall o r ∧
 x ∈ periodicPatternSupport n Θ₁ Θ₂
 (periodicFootprintPattern φ
 (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root))) ∧
 y ∈ periodicPatternSupport n Θ₁ Θ₂
 (periodicFootprintPattern φ
 (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root))) ∧
 ((r / 2 : ℕ): ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y ∧
 (r: ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂
 (periodicPatternSupport n Θ₁ Θ₂
 (periodicFootprintPattern φ
 (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)))) ∧
 hmsosReferenceMatchingRGEdges φ ∈ hmsosBadWitnessEvent C c L R B hR hL hB hsys
 hwitness φ x (Nat.floor (min (c / 24) (C ^ 2 / 96) * R * r))
```

* This helper keeps the scale and periodic-witness proof inputs explicit; the source node in
 `ConditionalLocalityBadCaseNode.lean` derives them from the regime.
* Reference tiling and a present two-copy boundary component (`φ,present,root,hsupport`): the finite overlap-graph carrier and root.
* Window and half-radius condition (`A,o,r,hA`): the next arguments.
* A footprint meeting `A` and another leaving `B(o,r)` (`hmeet,hleaves`): the boundary-component predicates.
* Badness of the union support and witness area hypothesis (`hbad,harea`): the final hypotheses.
* Connected union support, endpoint pair in the union footprint, graph separation, and flat diameter: the first conjunct and existential geometric clauses. They implement the source's connectedness and diameter argument; the additive loss is retained explicitly as `r/12 - 8`.
* Required witness indicator for the same `x ∈ A`: the final clause. The source only specifies
 an unspecified positive constant in “at least `c R_β r` lozenges,” so the smaller positive
 choice `min (c/24) (C^2/96)` is legitimate. The graph-to-flat comparison absorbs the metric
 factor, and the `C^2/96` term absorbs its additive loss.

This helper proves the pointwise geometric implication, including for wrapped supports. It is
not the source-node declaration.
-/
theorem hmsosConditionalLocality_badCase_of_geometric_regime {n Θ₁ Θ₂ : ℕ+}
    (C c L R B : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hR : 2 ≤ R) (hL : C * R ^ 2 ≤ L) (hB : C * L ≤ B)
    (hsys : R ≤ c * flatTorusSystole n Θ₁ Θ₂)
    (hwitness : PeriodicFootprintWitnesses C c)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (present : Finset (HmsosTwoCopyDefect n Θ₁ Θ₂))
    (root : {d : HmsosTwoCopyDefect n Θ₁ Θ₂ // d ∈ present})
    (hsupport : ∀ d ∈ present, PeriodicSupportConnected d.2)
    (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (hA : (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) ⊆
      hmsosReferenceBall o (r / 2))
    (hmeet : hmsosBoundaryComponentMeetsWindow φ
      (hmsosBoundaryComponent present root) A)
    (hleaves : hmsosBoundaryComponentLeavesBall φ
      (hmsosBoundaryComponent present root) o r)
    (hbad : periodicFootprintBad φ B
      (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)))
    (harea : C * L / B ≤ c / R ^ 2) :
    PeriodicSupportConnected
        (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)) ∧
      ∃ x ∈ (A : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
        ∃ y, y ∉ hmsosReferenceBall o r ∧
          x ∈ periodicPatternSupport n Θ₁ Θ₂
            (periodicFootprintPattern φ
              (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root))) ∧
          y ∈ periodicPatternSupport n Θ₁ Θ₂
            (periodicFootprintPattern φ
              (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root))) ∧
          ((r / 2 : ℕ) : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y ∧
          (r : ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂
            (periodicPatternSupport n Θ₁ Θ₂
              (periodicFootprintPattern φ
                (hmsosBoundaryComponentUnionSupport (hmsosBoundaryComponent present root)))) ∧
          hmsosReferenceMatchingRGEdges φ ∈ hmsosBadWitnessEvent C c L R B hR hL hB hsys
            hwitness φ x (Nat.floor (min (c / 24) (C ^ 2 / 96) * R * r)) := by
  classical
  let K := hmsosBoundaryComponent present root
  let U := hmsosBoundaryComponentUnionSupport K
  let T := periodicFootprintPattern φ U
  have hUconn : PeriodicSupportConnected U :=
    hmsosBoundaryComponentUnionSupport_connected present root hsupport
  have hUpos0 : 0 < U.card := Finset.card_pos.mpr hUconn.1
  have hUpos : 1 ≤ U.card := Nat.succ_le_of_lt hUpos0
  have hC2R2 : C ^ 2 * R ^ 2 ≤ B := by
    calc
      C ^ 2 * R ^ 2 = C * (C * R ^ 2) := by ring
      _ ≤ C * L := mul_le_mul_of_nonneg_left hL hC.le
      _ ≤ B := hB
  obtain ⟨x, hxA, y, hyout, hxFoot, hyFoot, hgraph⟩ :=
    hmsosBoundaryComponent_graphDistance_ge φ K A o r hA hmeet hleaves
  have hsub := periodicPatternSupport_mono n Θ₁ Θ₂
    (hmsosBoundaryComponentFootprint_subset_unionFootprint φ K)
  have hxT : x ∈ periodicPatternSupport n Θ₁ Θ₂ T := hsub hxFoot
  have hyT : y ∈ periodicPatternSupport n Θ₁ Θ₂ T := hsub hyFoot
  have hdiamComponent := hmsosBoundaryComponent_diameter_ge φ K A o r hA hmeet hleaves
  have hdiamFootprint := hmsosBoundaryComponent_diameter_le_unionFootprint φ K
  have hdiamT : (r : ℝ) / 12 - 8 ≤ periodicCoveredDiameter n Θ₁ Θ₂
      (periodicPatternSupport n Θ₁ Θ₂ T) := hdiamComponent.trans hdiamFootprint
  have hwitnessU := hwitness n Θ₁ Θ₂ φ U hUconn R L B hR hL hB hsys hbad
  let s : ℕ := Nat.floor (min (c / 24) (C ^ 2 / 96) * R * r)
  have hevent : hmsosReferenceMatchingRGEdges φ ∈
      hmsosBadWitnessEvent C c L R B hR hL hB hsys hwitness φ x s := by
    by_cases hr : 192 ≤ r
    · have hrD : (r : ℝ) / 24 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ T) := by
        have hr' : (r : ℝ) / 24 ≤ (r : ℝ) / 12 - 8 := by
          have hrCast : (192 : ℝ) ≤ r := by exact_mod_cast hr
          linarith
        exact hr'.trans (hdiamComponent.trans hdiamFootprint)
      let ρ : ℝ := (r : ℝ) / 12
      have hρ : 0 ≤ ρ := by positivity
      have hρdiam : ρ / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂
          (periodicPatternSupport n Θ₁ Θ₂ T) := by
        have hρeq : ρ / 2 = (r : ℝ) / 24 := by
          dsimp [ρ]
          ring
        rw [hρeq]
        exact hrD
      have hbig := hmsosBadWitnessEvent_of_footprintDiameter C c L R B hR hL hB hsys
        hwitness φ U hUconn hbad x hxT ρ hρ hρdiam harea
      have hRpos : 0 ≤ R := by linarith
      have hrpos : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      have hscale : min (c / 24) (C ^ 2 / 96) * R * r ≤ c * R * ((r : ℝ) / 24) := by
        calc
          _ ≤ (c / 24) * R * r := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hRpos) hrpos
          _ = c * R * ((r : ℝ) / 24) := by ring
      have hcut : s ≤ Nat.floor (c * R * (r : ℝ) / 24) := by
        apply Nat.floor_mono
        calc
          min (c / 24) (C ^ 2 / 96) * R * r ≤ c * R * ((r : ℝ) / 24) := hscale
          _ = c * R * (r : ℝ) / 24 := by ring
      have hcut' : s ≤ Nat.floor (c * R * ρ / 2) := by
        have hρeq : ρ / 2 = (r : ℝ) / 24 := by
          dsimp [ρ]
          ring
        have heq : c * R * (r : ℝ) / 24 = c * R * ρ / 2 := by
          calc
            c * R * (r : ℝ) / 24 = c * R * ((r : ℝ) / 24) := by ring
            _ = c * R * (ρ / 2) := by rw [← hρeq]
            _ = c * R * ρ / 2 := by ring
        rw [heq] at hcut
        exact hcut
      exact hmsosBadWitnessEvent_mono C c L R B hR hL hB hsys hwitness φ x
        hcut' hbig
    · have hrlt : r < 192 := by omega
      have hBpos : 0 ≤ B := by
        have hRpos : 0 < R := by linarith
        have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRpos)) hL
        exact le_trans (le_of_lt (mul_pos hC hLpos)) hB
      have hsmallTarget : min (c / 24) (C ^ 2 / 96) * R * r ≤ B := by
        have hmin : min (c / 24) (C ^ 2 / 96) ≤ C ^ 2 / 96 := min_le_right _ _
        have hRpos : 0 ≤ R := by linarith
        have hrCast : (r : ℝ) ≤ 192 := by exact_mod_cast (Nat.le_of_lt hrlt)
        have hminR : min (c / 24) (C ^ 2 / 96) * R ≤ C ^ 2 / 96 * R :=
          mul_le_mul_of_nonneg_right hmin hRpos
        have hminRr : min (c / 24) (C ^ 2 / 96) * R * r ≤ C ^ 2 / 96 * R * r :=
          mul_le_mul_of_nonneg_right hminR (Nat.cast_nonneg r)
        have hupperR : C ^ 2 / 96 * R * r ≤ C ^ 2 / 96 * R * 192 :=
          mul_le_mul_of_nonneg_left hrCast (by positivity)
        calc
          _ ≤ (C ^ 2 / 96) * R * 192 := hminRr.trans hupperR
          _ = 2 * C ^ 2 * R := by ring
          _ ≤ C ^ 2 * R ^ 2 := by
            nlinarith [mul_nonneg (sq_nonneg C) (show 0 ≤ R - 2 by linarith)]
          _ ≤ B := hC2R2
      have hbadCard : (B * U.card : ℝ) ≤ T.card := by
        simpa [periodicFootprintBad, T] using hbad
      have hBcard : B ≤ T.card := by
        calc
          B = B * 1 := by ring
          _ ≤ B * U.card := mul_le_mul_of_nonneg_left (by exact_mod_cast hUpos) hBpos
          _ ≤ T.card := hbadCard
      have hcontains : T.card ≤ (periodicFootprintWitness φ U L R hR).card :=
        Finset.card_le_card hwitnessU.contains
      have hsize : (s : ℝ) ≤ (periodicFootprintWitness φ U L R hR).card := by
        change (Nat.floor (min (c / 24) (C ^ 2 / 96) * R * r) : ℝ) ≤ _
        exact (Nat.floor_le (by positivity)).trans
          (hsmallTarget.trans (hBcard.trans (by exact_mod_cast hcontains)))
      exact hmsosBadWitnessEvent_of_witnessCard C c L R B hR hL hB hsys
        hwitness φ U hUconn hbad x hxT s (by simpa [s] using hsize)
  exact ⟨hUconn, x, hxA, y, hyout, hxT, hyT, hgraph, hdiamT, hevent⟩

end TiltedIsing.Impl.Hmsos

end

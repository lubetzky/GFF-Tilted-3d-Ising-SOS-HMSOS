-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationLocality
public import TiltedIsing.Impl.RG.TorusFatTransformationCutLift
public import TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
public import TiltedIsing.Impl.RG.SelectedPatchPatternSupport
public import TiltedIsing.Impl.Lozenge.GeometryTorusBoundaryCut
public import TiltedIsing.Impl.Lozenge.TorusMatching
import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
import TiltedIsing.Impl.Lozenge.TorusHeight

/-! # Local charts for torus fat supports

A fat torus support supplies quotient balls with embedded half-radius
charts. These declarations provide local pattern restrictions only. The
source proof's next step cuts open one fundamental parallelogram and lifts
the whole support minus its boundary layer; it does not use a greedy
threefold-ball enlargement.
-/

public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- Finite planar edge candidates whose two endpoints lie in a chart
window and whose quotient edge-orbits belong to a fixed torus pattern. -/
@[expose] noncomputable def rgTorusPlanarWindowEdges (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex) :
    Finset (HexVertex × HexVertex) := by
  classical
  exact (V.product V).filter fun e =>
    e.1.2 = true ∧ e.2.2 = false ∧ honeycomb.Adj e.1 e.2 ∧
      rgPlanarEdgeOrbit T e ∈ P.1

/-- Every edge in a chart-window restriction is an actual planar
honeycomb edge and projects to an edge-orbit in the torus pattern. -/
theorem rgTorusPlanarWindowEdges_spec (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    {e : HexVertex × HexVertex} (he : e ∈ rgTorusPlanarWindowEdges T P V) :
    e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.2 = true ∧ e.2.2 = false ∧
      honeycomb.Adj e.1 e.2 ∧ rgPlanarEdgeOrbit T e ∈ P.1 := by
  classical
  change e ∈ (V.product V).filter _ at he
  rcases Finset.mem_filter.mp he with ⟨hprod, hprops⟩
  rcases Finset.mem_product.mp hprod with ⟨h₁, h₂⟩
  exact ⟨h₁, h₂, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

/-- A chart-window restriction of a quotient torus pattern is a finite
planar matching. The chart injectivity rules out distinct local lifts of
the same quotient edge orbit. -/
theorem rgTorusPlanarWindowEdges_matching (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    (H r : ℝ) (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (hchart : ∀ v ∈ V, periodDistance true (triangleCenter v) center ≤ r) :
    (∀ e ∈ rgTorusPlanarWindowEdges T P V,
      honeycomb.Adj e.1 e.2) ∧
    (∀ e ∈ rgTorusPlanarWindowEdges T P V,
      ∀ f ∈ rgTorusPlanarWindowEdges T P V,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) := by
  classical
  constructor
  · intro e he
    exact (rgTorusPlanarWindowEdges_spec T P V he).2.2.2.2.1
  · intro e he f hf hshare
    obtain ⟨he₁, he₂, heblack, hewhite, hadje, hproj⟩ :=
      rgTorusPlanarWindowEdges_spec T P V he
    obtain ⟨hf₁, hf₂, hfblack, hfwhite, hadjf, hprojf⟩ :=
      rgTorusPlanarWindowEdges_spec T P V hf
    have heorbitBlack :
        (rgPlanarEdgeOrbit T e).1.1 = quotientHex (rgPeriodLattice T.basis) e.1 := by
      simp [rgPlanarEdgeOrbit, heblack]
    have hforbitBlack :
        (rgPlanarEdgeOrbit T f).1.1 = quotientHex (rgPeriodLattice T.basis) f.1 := by
      simp [rgPlanarEdgeOrbit, hfblack]
    have heorbitWhite :
        rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T e) =
          quotientHex (rgPeriodLattice T.basis) e.2 := by
      have horbit : rgPlanarEdgeOrbit T e =
          (⟨quotientHex (rgPeriodLattice T.basis) e.1, by
            simp [quotientHex, heblack]⟩, edgeOrientation e.1 e.2) := by
        simp [rgPlanarEdgeOrbit, heblack]
      rw [horbit]
      change quotientNeighbor (rgPeriodLattice T.basis)
        (quotientHex (rgPeriodLattice T.basis) e.1)
        (edgeOrientation e.1 e.2) = _
      calc
        _ = quotientHex (rgPeriodLattice T.basis)
            (lozengeNeighbor e.1 (edgeOrientation e.1 e.2)) :=
              quotientNeighbor_mk _ _ _
        _ = quotientHex (rgPeriodLattice T.basis) e.2 := by
              rw [lozengeNeighbor_edgeOrientation hadje]
    have hforbitWhite :
        rgTorusEdgeWhiteEndpoint (rgPlanarEdgeOrbit T f) =
          quotientHex (rgPeriodLattice T.basis) f.2 := by
      have horbit : rgPlanarEdgeOrbit T f =
          (⟨quotientHex (rgPeriodLattice T.basis) f.1, by
            simp [quotientHex, hfblack]⟩, edgeOrientation f.1 f.2) := by
        simp [rgPlanarEdgeOrbit, hfblack]
      rw [horbit]
      change quotientNeighbor (rgPeriodLattice T.basis)
        (quotientHex (rgPeriodLattice T.basis) f.1)
        (edgeOrientation f.1 f.2) = _
      calc
        _ = quotientHex (rgPeriodLattice T.basis)
            (lozengeNeighbor f.1 (edgeOrientation f.1 f.2)) :=
              quotientNeighbor_mk _ _ _
        _ = quotientHex (rgPeriodLattice T.basis) f.2 := by
              rw [lozengeNeighbor_edgeOrientation hadjf]
    have hmeet :
        ¬ Disjoint (rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e))
          (rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f)) := by
      intro hdisj
      rcases hshare with h₁ | h₁ | h₁ | h₁
      · have hx : quotientHex (rgPeriodLattice T.basis) e.1 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) := by
          simp [rgTorusEdgeOrbitSupport, heorbitBlack]
        have hy : quotientHex (rgPeriodLattice T.basis) e.1 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f) := by
          rw [h₁]
          simp [rgTorusEdgeOrbitSupport, hforbitBlack]
        exact (Finset.disjoint_left.mp hdisj) hx hy
      · have hx : quotientHex (rgPeriodLattice T.basis) e.1 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) := by
          simp [rgTorusEdgeOrbitSupport, heorbitBlack]
        have hy : quotientHex (rgPeriodLattice T.basis) e.1 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f) := by
          rw [h₁]
          simp [rgTorusEdgeOrbitSupport, hforbitWhite]
        exact (Finset.disjoint_left.mp hdisj) hx hy
      · have hx : quotientHex (rgPeriodLattice T.basis) e.2 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) := by
          simp [rgTorusEdgeOrbitSupport, heorbitWhite]
        have hy : quotientHex (rgPeriodLattice T.basis) e.2 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f) := by
          rw [h₁]
          simp [rgTorusEdgeOrbitSupport, hforbitBlack]
        exact (Finset.disjoint_left.mp hdisj) hx hy
      · have hx : quotientHex (rgPeriodLattice T.basis) e.2 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) := by
          simp [rgTorusEdgeOrbitSupport, heorbitWhite]
        have hy : quotientHex (rgPeriodLattice T.basis) e.2 ∈
            rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f) := by
          rw [h₁]
          simp [rgTorusEdgeOrbitSupport, hforbitWhite]
        exact (Finset.disjoint_left.mp hdisj) hx hy
    have heqOrbit : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f := by
      by_contra hne
      exact hmeet (P.2.2.1 _ hproj _ hprojf hne)
    have hblackClass : quotientHex (rgPeriodLattice T.basis) e.1 =
        quotientHex (rgPeriodLattice T.basis) f.1 := by
      have h := congrArg (fun x : RGTorusEdgeOrbit T => x.1.1) heqOrbit
      simpa [heorbitBlack, hforbitBlack] using h
    have hblackLift : e.1 = f.1 := by
      apply rgTorusChart_quotientHex_injective T H r hH hshape hr center
        e.1 f.1 (hchart e.1 he₁) (hchart f.1 hf₁)
      exact hblackClass
    have horient : edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 :=
      congrArg Prod.snd heqOrbit
    have heNeighbor : lozengeNeighbor e.1 (edgeOrientation e.1 e.2) = e.2 :=
      lozengeNeighbor_edgeOrientation hadje
    have hfNeighbor : lozengeNeighbor f.1 (edgeOrientation f.1 f.2) = f.2 :=
      lozengeNeighbor_edgeOrientation hadjf
    have horient' : edgeOrientation e.1 e.2 = edgeOrientation e.1 f.2 := by
      simpa [hblackLift] using horient
    apply Prod.ext hblackLift
    calc
      e.2 = lozengeNeighbor e.1 (edgeOrientation e.1 e.2) := heNeighbor.symm
      _ = lozengeNeighbor f.1 (edgeOrientation f.1 f.2) := by
        rw [← hblackLift, horient']
      _ = f.2 := hfNeighbor

/-- The finite chart-window restriction as the existing planar partial
matching carrier used by the fat-coverage and entropy-patch theorems. -/
@[expose] noncomputable def rgTorusPlanarWindowPattern (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    (H r : ℝ) (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (hchart : ∀ v ∈ V, periodDistance true (triangleCenter v) center ≤ r) :
    SelectedPatchPattern := by
  classical
  obtain ⟨hadj, hmatch⟩ :=
    rgTorusPlanarWindowEdges_matching T P V H r hH hshape hr center hchart
  refine ⟨(rgTorusPlanarWindowEdges T P V).image
      (fun e => (e.1.1, e.2.1)), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, _, hblack, hwhite, hAdj, _⟩ :=
      rgTorusPlanarWindowEdges_spec T P V hf
    have hblackVertex : blackVertex f.1.1 = f.1 := Prod.ext rfl hblack.symm
    have hwhiteVertex : whiteVertex f.2.1 = f.2 := Prod.ext rfl hwhite.symm
    rw [hblackVertex, hwhiteVertex]
    exact hadj f hf
  · intro e he f hf hfirst
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_, _, heb, hew, _, _⟩ := rgTorusPlanarWindowEdges_spec T P V he'
    obtain ⟨_, _, hfb, hfw, _, _⟩ := rgTorusPlanarWindowEdges_spec T P V hf'
    have hblack : e'.1 = f'.1 := by
      apply Prod.ext
      · exact hfirst
      · exact heb.trans hfb.symm
    have hEq := hmatch e' he' f' hf' (Or.inl hblack)
    exact congrArg (fun q : HexVertex × HexVertex => (q.1.1, q.2.1)) hEq
  · intro e he f hf hwhitecoord
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨_, _, heb, hew, _, _⟩ := rgTorusPlanarWindowEdges_spec T P V he'
    obtain ⟨_, _, hfb, hfw, _, _⟩ := rgTorusPlanarWindowEdges_spec T P V hf'
    have hwhite : e'.2 = f'.2 := by
      apply Prod.ext
      · exact hwhitecoord
      · exact hew.trans hfw.symm
    have hEq := hmatch e' he' f' hf' (Or.inr (Or.inr (Or.inr hwhite)))
    exact congrArg (fun q : HexVertex × HexVertex => (q.1.1, q.2.1)) hEq

/-! The finite torus-pattern restriction to a cut-open cell. -/

/-- Choose one planar representative of each labelled torus edge orbit by
placing its black triangle center in a translated half-open fundamental
cell (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
@[expose] noncomputable def rgTorusCutOpenEdgeLift (T : RGTorusShape)
    (a b : ℝ) (e : RGTorusEdgeOrbit T) : HexVertex × HexVertex := by
  let v := quotientHexRepresentative (rgPeriodLattice T.basis) e.1.1
  let w := Classical.choose (rgTorus_exists_halfOpenVertexRepresentative T a b v)
  exact (w, lozengeNeighbor w e.2)

/-- The chosen lifted edge stays in its quotient edge orbit, endpoint by
endpoint, while its black center lies in the half-open cell. -/
theorem rgTorusCutOpenEdgeLift_spec (T : RGTorusShape) (a b : ℝ)
    (e : RGTorusEdgeOrbit T) :
    triangleCenter (rgTorusCutOpenEdgeLift T a b e).1 ∈
      rgTorusHalfOpenCutCell T a b ∧
    quotientHex (rgPeriodLattice T.basis) (rgTorusCutOpenEdgeLift T a b e).1 =
      e.1.1 ∧
    quotientHex (rgPeriodLattice T.basis) (rgTorusCutOpenEdgeLift T a b e).2 =
      rgTorusEdgeWhiteEndpoint e := by
  let v := quotientHexRepresentative (rgPeriodLattice T.basis) e.1.1
  let w := Classical.choose (rgTorus_exists_halfOpenVertexRepresentative T a b v)
  have hw := Classical.choose_spec (rgTorus_exists_halfOpenVertexRepresentative T a b v)
  have hv : quotientHex (rgPeriodLattice T.basis) v = e.1.1 :=
    quotientHexRepresentative_spec _ _
  refine ⟨?_, ?_, ?_⟩
  · simpa [rgTorusCutOpenEdgeLift, v, w] using hw.1
  · simpa [rgTorusCutOpenEdgeLift, v, w] using hw.2.trans hv
  · change quotientHex (rgPeriodLattice T.basis) (lozengeNeighbor w e.2) = _
    rw [← quotientNeighbor_mk, hw.2.trans hv]
    rfl

/-- The canonical planar edge lift is an actual honeycomb edge. -/
theorem rgTorusCutOpenEdgeLift_adj (T : RGTorusShape) (a b : ℝ)
    (e : RGTorusEdgeOrbit T) :
    honeycomb.Adj (rgTorusCutOpenEdgeLift T a b e).1
      (rgTorusCutOpenEdgeLift T a b e).2 := by
  unfold rgTorusCutOpenEdgeLift
  let v := quotientHexRepresentative (rgPeriodLattice T.basis) e.1.1
  let w := Classical.choose (rgTorus_exists_halfOpenVertexRepresentative T a b v)
  have hw := Classical.choose_spec (rgTorus_exists_halfOpenVertexRepresentative T a b v)
  have hv : quotientHex (rgPeriodLattice T.basis) v = e.1.1 :=
    quotientHexRepresentative_spec _ _
  have hblack : quotientHex (rgPeriodLattice T.basis) w = e.1.1 := hw.2.trans hv
  have hvcolor : w.2 = true := by
    have h := congrArg Prod.snd hblack
    simpa [quotientHex] using h.trans e.1.property
  change honeycomb.Adj w (lozengeNeighbor w e.2)
  rcases w with ⟨p, c⟩
  change c = true at hvcolor
  subst c
  change honeycomb.Adj (blackVertex p) (lozengeNeighbor (blackVertex p) e.2)
  change honeycomb.Adj (blackVertex p)
    (whiteVertex (honeycombNeighborCoord p e.2))
  exact (honeycomb_adj_black_iff p _).mpr ⟨e.2, rfl⟩

/-- The finite family of one-cell edge-orbit lifts of a quotient torus
pattern. -/
@[expose] noncomputable def rgTorusCutOpenPlanarEdges (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) : Finset (HexVertex × HexVertex) :=
  P.1.image (rgTorusCutOpenEdgeLift T a b)

/-- The cut-open representatives of a quotient partial matching form a
finite planar partial matching. This is the finite matching carrier needed
to apply `fatCoverage` after cutting the torus (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenPlanarEdges_matching (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    (∀ e ∈ rgTorusCutOpenPlanarEdges T a b P, honeycomb.Adj e.1 e.2) ∧
    (∀ e ∈ rgTorusCutOpenPlanarEdges T a b P,
      ∀ f ∈ rgTorusCutOpenPlanarEdges T a b P,
        (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f) := by
  classical
  constructor
  · intro e he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
    exact rgTorusCutOpenEdgeLift_adj T a b g
  · intro e he f hf hshare
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hf
    have hspecg := rgTorusCutOpenEdgeLift_spec T a b g
    have hspech := rgTorusCutOpenEdgeLift_spec T a b h
    have hshare' :
        (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) =
            (h.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∨
        (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) =
            rgTorusEdgeWhiteEndpoint h ∨
        rgTorusEdgeWhiteEndpoint g =
            (h.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∨
        rgTorusEdgeWhiteEndpoint g = rgTorusEdgeWhiteEndpoint h := by
      rcases hshare with hbb | hbw | hwb | hww
      · exact Or.inl (hspecg.2.1.symm.trans
          ((congrArg (quotientHex (rgPeriodLattice T.basis)) hbb).trans
            hspech.2.1))
      · exact Or.inr (Or.inl (hspecg.2.1.symm.trans
          ((congrArg (quotientHex (rgPeriodLattice T.basis)) hbw).trans
            hspech.2.2)))
      · exact Or.inr (Or.inr (Or.inl (hspecg.2.2.symm.trans
          ((congrArg (quotientHex (rgPeriodLattice T.basis)) hwb).trans
            hspech.2.1))))
      · exact Or.inr (Or.inr (Or.inr (hspecg.2.2.symm.trans
          ((congrArg (quotientHex (rgPeriodLattice T.basis)) hww).trans
            hspech.2.2))))
    have hnotdisjoint :
        ¬ Disjoint (rgTorusEdgeOrbitSupport g) (rgTorusEdgeOrbitSupport h) := by
      intro hdis
      rcases hshare' with hbb | hbw | hwb | hww
      · have hgmem : (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∈
          rgTorusEdgeOrbitSupport g := by
          simp [rgTorusEdgeOrbitSupport]
        have hhmem : (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∈
            rgTorusEdgeOrbitSupport h := by
          rw [hbb]
          simp [rgTorusEdgeOrbitSupport]
        exact (Finset.disjoint_left.mp hdis) hgmem hhmem
      · have hgmem : (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∈
          rgTorusEdgeOrbitSupport g := by
          simp [rgTorusEdgeOrbitSupport]
        have hhmem : (g.1 : QuotientHexVertex (rgPeriodLattice T.basis)) ∈
            rgTorusEdgeOrbitSupport h := by
          rw [hbw]
          simp [rgTorusEdgeOrbitSupport]
        exact (Finset.disjoint_left.mp hdis) hgmem hhmem
      · have hgmem : rgTorusEdgeWhiteEndpoint g ∈ rgTorusEdgeOrbitSupport g := by
          simp [rgTorusEdgeOrbitSupport]
        have hhmem : rgTorusEdgeWhiteEndpoint g ∈ rgTorusEdgeOrbitSupport h := by
          rw [hwb]
          simp [rgTorusEdgeOrbitSupport]
        exact (Finset.disjoint_left.mp hdis) hgmem hhmem
      · have hgmem : rgTorusEdgeWhiteEndpoint g ∈ rgTorusEdgeOrbitSupport g := by
          simp [rgTorusEdgeOrbitSupport]
        have hhmem : rgTorusEdgeWhiteEndpoint g ∈ rgTorusEdgeOrbitSupport h := by
          rw [hww]
          simp [rgTorusEdgeOrbitSupport]
        exact (Finset.disjoint_left.mp hdis) hgmem hhmem
    have hgh : g = h := by
      by_contra hne
      exact hnotdisjoint (P.2.2.1 g hg h hh hne)
    simpa [hgh]

/-- Distinct labelled edge orbits of a partial matching have distinct
canonical planar lifts, even when the quotient has parallel directional
edges (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenEdgeLift_injective_on_pattern (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) :
    ∀ e ∈ P.1, ∀ f ∈ P.1,
      rgTorusCutOpenEdgeLift T a b e = rgTorusCutOpenEdgeLift T a b f → e = f := by
  intro e he f hf hEq
  have hblack : e.1.1 = f.1.1 := by
    calc
      e.1.1 = quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b e).1 :=
            (rgTorusCutOpenEdgeLift_spec T a b e).2.1.symm
      _ = quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b f).1 :=
            congrArg (quotientHex (rgPeriodLattice T.basis))
              (congrArg Prod.fst hEq)
      _ = f.1.1 := (rgTorusCutOpenEdgeLift_spec T a b f).2.1
  have hnotdisjoint :
      ¬ Disjoint (rgTorusEdgeOrbitSupport e) (rgTorusEdgeOrbitSupport f) := by
    intro hdis
    have hemem : e.1.1 ∈ rgTorusEdgeOrbitSupport e := by
      simp [rgTorusEdgeOrbitSupport]
    have hfmem : e.1.1 ∈ rgTorusEdgeOrbitSupport f := by
      simp [rgTorusEdgeOrbitSupport, hblack]
    exact (Finset.disjoint_left.mp hdis) hemem hfmem
  by_contra hne
  exact hnotdisjoint (P.2.2.1 e he f hf hne)

/-- The finite planar cut-open matching and the quotient pattern have the
same number of edge labels, so their black and white supports can be
reindexed without loss (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenPlanarEdges_card (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    (rgTorusCutOpenPlanarEdges T a b P).card = P.1.card := by
  classical
  unfold rgTorusCutOpenPlanarEdges
  exact Finset.card_image_iff.mpr
    (rgTorusCutOpenEdgeLift_injective_on_pattern T a b P)

/-- Projection of the finite cut-open lozenge region equals the quotient
covered region, since the cut-open matching contains one representative
of each orientation-labelled edge orbit (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenPlanarRegion_projection (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusProjection T ''
      coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _) =
        rgTorusCoveredRegion T P := by
  classical
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [coveredRegion] at hy
    obtain ⟨f, hf, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    have hspec := rgTorusCutOpenEdgeLift_spec T a b e
    have hfblack : (rgTorusCutOpenEdgeLift T a b e).1.2 = true := by
      have hc := congrArg Prod.snd hspec.2.1
      simpa [quotientHex] using hc.trans e.1.property
    have hblackPair :
        (rgTorusCutOpenEdgeLift T a b e).1 =
          blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1 :=
      Prod.ext rfl hfblack
    have hedge : rgTorusCutOpenEdgeLift T a b e =
        (blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1,
          lozengeNeighbor (blackVertex (rgTorusCutOpenEdgeLift T a b e).1.1) e.2) := by
      change ((rgTorusCutOpenEdgeLift T a b e).1,
        lozengeNeighbor (rgTorusCutOpenEdgeLift T a b e).1 e.2) = _
      rw [← hblackPair]
    refine ⟨e, he, (rgTorusCutOpenEdgeLift T a b e).1.1, ?_, ?_⟩
    · rw [← hblackPair]
      exact hspec.2.1
    · rw [hedge] at hy
      exact ⟨y, hy, rfl⟩
  · intro hx
    obtain ⟨e, he, p, hp, y, hy, rfl⟩ := hx
    let f := rgTorusCutOpenEdgeLift T a b e
    have hblack : quotientHex (rgPeriodLattice T.basis) (blackVertex p) =
        quotientHex (rgPeriodLattice T.basis) f.1 :=
      hp.trans (rgTorusCutOpenEdgeLift_spec T a b e).2.1.symm
    have hquot := (quotientHex_eq_iff (rgPeriodLattice T.basis)
      (blackVertex p) f.1).mp hblack
    let t : HexCoord := p - f.1.1
    have ht : t ∈ rgPeriodLattice T.basis := by
      simpa [t, blackVertex] using hquot.1
    have hfblack : f.1.2 = true := hquot.2.symm
    have hblackTranslate : translateHex t f.1 = blackVertex p := by
      change (f.1.1 + t, f.1.2) = (p, true)
      apply Prod.ext
      · dsimp [t]
        abel
      · exact hfblack
    have htranslatedEdge : translatedEdge t f =
        (blackVertex p, lozengeNeighbor (blackVertex p) e.2) := by
      change (translateHex t f.1,
        translateHex t (lozengeNeighbor f.1 e.2)) = _
      rw [hblackTranslate, ← lozengeNeighbor_translate t f.1 e.2,
        hblackTranslate]
    have hyTranslated : y ∈ lozengeRegion (translatedEdge t f) := by
      rw [htranslatedEdge]
      exact hy
    have hyLift : y - realHex t ∈ lozengeRegion f := by
      apply (lozengeRegion_translate_mem t f (y - realHex t)).mp
      simpa using hyTranslated
    have hperiodReal : realHex t ∈
        (rgPeriodLattice T.basis).map realHexHom := by
      exact AddSubgroup.mem_map.mpr ⟨t, ht, rfl⟩
    have hprojShift : rgTorusProjection T (y - realHex t) =
        rgTorusProjection T y := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change (y - realHex t) - y ∈
        (rgPeriodLattice T.basis).map realHexHom
      simpa using (rgPeriodLattice T.basis).map realHexHom |>.neg_mem hperiodReal
    refine ⟨y - realHex t, ?_, ?_⟩
    · rw [coveredRegion]
      refine Set.mem_iUnion₂.mpr ⟨f, ?_, hyLift⟩
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    · rw [hprojShift]

/-- The quotient area of the torus pattern region is bounded by the area of
the finite planar cut-open lift (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). The planar region can have
additional pieces along the cut, which contribute a nonnegative area loss.
-/
theorem rgTorusCutOpenPlanarRegion_area_le (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusArea T (rgTorusCoveredRegion T P) ≤
      diagonalArea
        (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _)) := by
  have h := rgTorusArea_projection_le T
    (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _))
  rw [rgTorusCutOpenPlanarRegion_projection] at h
  exact h

/-- The planar cut-open matching has precisely the quotient triangle support
of the original torus pattern after applying the quotient map (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
This is the support reindexing used to compare missed-vertex counts across the
cut chart. -/
@[expose] noncomputable def rgTorusCutOpenPlanarSupport (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) :
    Finset (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  classical
  exact (rgTorusCutOpenPlanarEdges T a b P).biUnion
    (fun e => ({quotientHex (rgPeriodLattice T.basis) e.1,
      quotientHex (rgPeriodLattice T.basis) e.2} :
      Finset (QuotientHexVertex (rgPeriodLattice T.basis))))

theorem rgTorusCutOpenPlanarSupport_projection (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusCutOpenPlanarSupport T a b P = rgTorusPatternSupport P := by
  classical
  unfold rgTorusCutOpenPlanarSupport
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    have hspec := rgTorusCutOpenEdgeLift_spec T a b f
    have hx' : x ∈
        insert (quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b f).1)
          (insert (quotientHex (rgPeriodLattice T.basis)
            (rgTorusCutOpenEdgeLift T a b f).2)
            (∅ : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))) := by
      simpa using hx
    have hx'' : x = quotientHex (rgPeriodLattice T.basis)
        (rgTorusCutOpenEdgeLift T a b f).1 ∨
        x = quotientHex (rgPeriodLattice T.basis)
          (rgTorusCutOpenEdgeLift T a b f).2 := by
      simpa using hx'
    rcases hx'' with hblack | hwhite
    · rw [hblack, hspec.2.1]
      unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
      apply Finset.mem_biUnion.mpr
      refine ⟨f, hf, ?_⟩
      simp [rgTorusEdgeOrbitSupport]
    · rw [hwhite, hspec.2.2]
      unfold rgTorusPatternSupport rgTorusEdgeFamilySupport
      apply Finset.mem_biUnion.mpr
      refine ⟨f, hf, ?_⟩
      simp [rgTorusEdgeOrbitSupport]
  · intro hx
    unfold rgTorusPatternSupport rgTorusEdgeFamilySupport at hx
    obtain ⟨f, hf, hx⟩ := Finset.mem_biUnion.mp hx
    have hspec := rgTorusCutOpenEdgeLift_spec T a b f
    have hx' : x ∈ insert f.1.1
        (insert (rgTorusEdgeWhiteEndpoint f)
          (∅ : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))) := by
      simpa [rgTorusEdgeOrbitSupport] using hx
    have hx'' : x = f.1.1 ∨ x = rgTorusEdgeWhiteEndpoint f := by
      simpa using hx'
    rcases hx'' with hblack | hwhite
    · rw [hblack, ← hspec.2.1]
      apply Finset.mem_biUnion.mpr
      refine ⟨rgTorusCutOpenEdgeLift T a b f,
        Finset.mem_image.mpr ⟨f, hf, rfl⟩, ?_⟩
      simp [rgTorusCutOpenEdgeLift]
    · rw [hwhite, ← hspec.2.2]
      apply Finset.mem_biUnion.mpr
      refine ⟨rgTorusCutOpenEdgeLift T a b f,
        Finset.mem_image.mpr ⟨f, hf, rfl⟩, ?_⟩
      simp [rgTorusCutOpenEdgeLift]

/-- The source fat-support decomposition, with a local planar chart of
radius `R/2` attached to every quotient ball center.  This theorem records
the local data needed for patch extraction; it does not assert a discrete
selection or disjointness of the charts. -/
theorem rgIsFatTorusPattern_localCharts
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R) :
    ∃ Wf Wboundary : Set (RGTorusPlane T),
      rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
      (∃ centers : Set (RGTorusPlane T),
        Wf = rgTorusBallUnion T centers R.1 ∧
        ∀ c ∈ centers, ∃ q : DiagonalPoint,
          rgTorusProjection T q = c ∧
          Set.InjOn (rgTorusProjection T)
            {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2}) ∧
      rgTorusArea T Wboundary ≤
        ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) := by
  obtain ⟨Wf, Wboundary, hdecomp, ⟨centers, hballs⟩, harea⟩ := hfat
  have hsmall' : 2 * (R.1 / 2) < (T.scale : ℝ) / (3 * H) := by
    nlinarith
  refine ⟨Wf, Wboundary, hdecomp, ⟨centers, hballs, ?_⟩, harea⟩
  intro c hc
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective c
  refine ⟨q, ?_, ?_⟩
  · exact hq
  · exact rgTorusProjection_injOn_ball T H (R.1 / 2) hH hshape hsmall' q

/-- Every radius-`R/2` ball around a center supplied by torus fatness is
contained in the pattern's quotient support, because it is contained in
the corresponding radius-`R` ball. -/
theorem rgIsFatTorusPattern_centerHalfBall_subset
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R) :
    ∃ Wf Wboundary : Set (RGTorusPlane T), ∃ centers : Set (RGTorusPlane T),
      rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
      Wf = rgTorusBallUnion T centers R.1 ∧
      rgTorusArea T Wboundary ≤
        ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
      ∀ c ∈ centers,
        rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P := by
  obtain ⟨Wf, Wboundary, hdecomp, ⟨centers, hballs⟩, harea⟩ := hfat
  refine ⟨Wf, Wboundary, centers, hdecomp, hballs, harea, ?_⟩
  intro c hc x hx
  rcases hx with ⟨p, q, hpx, hqc, hdist⟩
  have hxR : x ∈ rgTorusBall T c R.1 := by
    refine ⟨p, q, hpx, hqc, ?_⟩
    exact lt_of_lt_of_le hdist (by linarith [R.property])
  have hxWf : x ∈ Wf := by
    rw [hballs]
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, hxR⟩⟩
  rw [hdecomp]
  exact Set.mem_union_left Wboundary hxWf

/-- A fat torus pattern has a quotient ball cover with embedded local
charts, and one translated fundamental-parallelogram cut loses only the
source boundary fraction of its triangle support. -/
theorem rgIsFatTorusPattern_localCharts_and_cut
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          (Wf = rgTorusBallUnion T centers R.1 ∧
            ∀ c ∈ centers, ∃ q : DiagonalPoint,
              rgTorusProjection T q = c ∧
              Set.InjOn (rgTorusProjection T)
                {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2}) ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card := by
  obtain ⟨C, hC, hcut⟩ := torusEntropyPatches_boundaryCut H hH
  obtain ⟨_, hlost⟩ := hcut T hshape L hL
  obtain ⟨τ, hτ⟩ := hlost (rgTorusPatternSupport P)
  obtain ⟨Wf', Wboundary', hdecomp', ⟨centers', hballs', hcharts⟩, harea'⟩ :=
    rgIsFatTorusPattern_localCharts T P ε R H hH hshape hsmall hfat
  refine ⟨C, hC, τ, Wf', Wboundary', centers', hdecomp',
    ⟨hballs', hcharts⟩, harea', hτ⟩

/-- The cut carrier with each half-radius patch explicitly contained in
the covered pattern. The same center family therefore supplies the fat
area cover, the planar charts, and the local pattern regions. -/
theorem rgIsFatTorusPattern_embeddedPatchCutData
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          Wf = rgTorusBallUnion T centers R.1 ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          (∀ c ∈ centers, ∃ q : DiagonalPoint,
            rgTorusProjection T q = c ∧
            Set.InjOn (rgTorusProjection T)
              {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2} ∧
            rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card := by
  obtain ⟨C, hC, hcut⟩ := torusEntropyPatches_boundaryCut H hH
  obtain ⟨_, hlost⟩ := hcut T hshape L hL
  obtain ⟨τ, hτ⟩ := hlost (rgTorusPatternSupport P)
  obtain ⟨Wf, Wboundary, hdecomp, ⟨centers, hballs⟩, harea⟩ := hfat
  have hsmall' : 2 * (R.1 / 2) < (T.scale : ℝ) / (3 * H) := by
    nlinarith
  refine ⟨C, hC, τ, Wf, Wboundary, centers, hdecomp, hballs, harea, ?_, hτ⟩
  intro c hc
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective c
  refine ⟨q, hq, rgTorusProjection_injOn_ball T H (R.1 / 2)
    hH hshape hsmall' q, ?_⟩
  intro x hx
  rcases hx with ⟨p, q', hpx, hq'c, hdist⟩
  have hxR : x ∈ rgTorusBall T c R.1 := by
    refine ⟨p, q', hpx, hq'c, ?_⟩
    exact lt_of_lt_of_le hdist (by linarith [R.property])
  have hxWf : x ∈ Wf := by
    rw [hballs]
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨hc, hxR⟩⟩
  rw [hdecomp]
  exact Set.mem_union_left Wboundary hxWf

end TiltedIsing.Impl.RG

/-!
## `rgIsFatTorusPattern_localCharts`

Lean statement, verbatim:

```lean
theorem rgIsFatTorusPattern_localCharts
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R) :
    ∃ Wf Wboundary : Set (RGTorusPlane T),
      rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
      (∃ centers : Set (RGTorusPlane T),
        Wf = rgTorusBallUnion T centers R.1 ∧
        ∀ c ∈ centers, ∃ q : DiagonalPoint,
          rgTorusProjection T q = c ∧
          Set.InjOn (rgTorusProjection T)
            {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2}) ∧
      rgTorusArea T Wboundary ≤
        ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P)
```

* Torus and matching pattern: `T` and `P`.
* Positive fatness parameters: `ε` and `R`.
* Uniform shape and short-radius regime: `H`, `hH`, `hshape`, and `hsmall`.
* Fat decomposition and exceptional area: `hdecomp` and the final area inequality are exactly the decomposition clauses of `rgIsFatTorusPattern`.
* Quantified family of ball centers: `centers`; its radius-`R` quotient balls equal `Wf`.
* Local planar charts: for each center `c`, the existential lift `q` projects to `c`, and projection is injective on its closed radius-`R/2` ball.
* Source mapping: this is carrier infrastructure for `def:rg-admissible#fat-support`, §4 [`sec:model-grassmann`], and the local-chart step in the proof of Lemma 5.4 [`lem:fat-coverage`]. It does not claim disjoint patch selection.
-/

/-!
## `rgIsFatTorusPattern_localCharts_and_cut`

Lean statement, verbatim:

```lean
theorem rgIsFatTorusPattern_localCharts_and_cut
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          (Wf = rgTorusBallUnion T centers R.1 ∧
            ∀ c ∈ centers, ∃ q : DiagonalPoint,
              rgTorusProjection T q = c ∧
              Set.InjOn (rgTorusProjection T)
                {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2}) ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card
```

* Fat torus support and bounded shape: `T`, `P`, `ε`, `R`, `H`, `hH`, `hshape`, and `hfat`.
* Locality threshold: `hsmall` makes every radius-`R/2` chart injective.
* Quantified cover and charts: `centers` and the per-center lift `q` give the quotient ball family and its embedded local charts.
* Exceptional region: the area inequality is exactly the source fatness remainder.
* Cut width and chosen cut: `L`, `hL`, and `τ`; the final inequality is the boundary-cut estimate on the full triangle support.
* Constant scope: `C` is chosen from the bounded shape parameter `H` before `P`, `ε`, `R`, and `L`.
* Source mapping: the fat decomposition is `def:rg-admissible#fat-support`, §4 [`sec:model-grassmann`]; the local chart and cut carrier feeds the torus form of `lem:fat-coverage` and the `#boundary-cut` step, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
## `rgIsFatTorusPattern_centerHalfBall_subset`

Lean statement, verbatim:

```lean
theorem rgIsFatTorusPattern_centerHalfBall_subset
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x})
    (hfat : rgIsFatTorusPattern T P ε R) :
    ∃ Wf Wboundary : Set (RGTorusPlane T), ∃ centers : Set (RGTorusPlane T),
      rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
      Wf = rgTorusBallUnion T centers R.1 ∧
      rgTorusArea T Wboundary ≤
        ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
      ∀ c ∈ centers,
        rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P
```

* Fat torus pattern: `T`, `P`, `ε`, `R`, and `hfat`.
* Quotient decomposition and exceptional area: the first three conclusion clauses are preserved verbatim from the fatness definition.
* Quantified half-radius local regions: for every source ball center, the radius-`R/2` quotient ball is contained in the pattern support because it is contained in its radius-`R` ball.
* Source mapping: the local patch containment used with the injective charts in `rgIsFatTorusPattern_localCharts`; the fat-support definition is at §4 [`sec:model-grassmann`].
-/

/-!
## `rgIsFatTorusPattern_embeddedPatchCutData`

Lean statement, verbatim:

```lean
theorem rgIsFatTorusPattern_embeddedPatchCutData
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (H : ℝ)
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hsmall : R.1 < (T.scale : ℝ) / (3 * H))
    (hfat : rgIsFatTorusPattern T P ε R)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ : TorusCutPhase,
      ∃ Wf Wboundary : Set (RGTorusPlane T),
        ∃ centers : Set (RGTorusPlane T),
          rgTorusCoveredRegion T P = Wf ∪ Wboundary ∧
          Wf = rgTorusBallUnion T centers R.1 ∧
          rgTorusArea T Wboundary ≤
            ENNReal.ofReal ε.1 * rgTorusArea T (rgTorusCoveredRegion T P) ∧
          (∀ c ∈ centers, ∃ q : DiagonalPoint,
            rgTorusProjection T q = c ∧
            Set.InjOn (rgTorusProjection T)
              {p : DiagonalPoint | periodDistance true p q ≤ R.1 / 2} ∧
            rgTorusBall T c (R.1 / 2) ⊆ rgTorusCoveredRegion T P) ∧
          ((torusCutLostVertices T τ L (rgTorusPatternSupport P)).card : ℝ) ≤
            C * L / (T.scale : ℝ) * (rgTorusPatternSupport P).card
```

* Torus, pattern, and fatness: `T`, `P`, `ε`, `R`, and `hfat`.
* Bounded shape and local radius: `H`, `hH`, `hshape`, and `hsmall`.
* Quotient fat decomposition: `Wf`, `Wboundary`, `centers`, and the first three clauses reproduce the fat-support definition and exceptional-area bound.
* Embedded local patches: every selected center has a planar lift `q`; projection is injective on its radius-`R/2` ball, and that quotient ball lies inside the pattern support.
* Fundamental-parallelogram cut: `L`, `hL`, and `τ`; the final clause bounds the support vertices lost near the cut.
* Constant scope: `C` comes from `H` and is uniform over `P` and the chosen cut width.
* Source mapping: carrier data for the torus analogue of `lem:fat-coverage` and `lem:torus-entropy-patches#boundary-cut`, the proof of Lemma 5.4 [`lem:fat-coverage`]; the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. It does not assert a disjoint finite square selection.
-/

/-!
## `rgTorusPlanarWindowEdges_spec`

Lean statement, verbatim:

```lean
theorem rgTorusPlanarWindowEdges_spec (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    {e : HexVertex × HexVertex} (he : e ∈ rgTorusPlanarWindowEdges T P V) :
    e.1 ∈ V ∧ e.2 ∈ V ∧ e.1.2 = true ∧ e.2.2 = false ∧
      honeycomb.Adj e.1 e.2 ∧ rgPlanarEdgeOrbit T e ∈ P.1
```

* Torus and quotient pattern: `T` and `P`.
* Finite planar chart window: `V`.
* Window edge: `e`, with membership `he`.
* Conclusion: both endpoints lie in the window, have the prescribed black/white colors, form a honeycomb edge, and project to an edge orbit in `P`.
* Source mapping: local finite-pattern extraction required by the chart step in `lem:fat-coverage`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## `rgTorusPlanarWindowEdges_matching`

Lean statement, verbatim:

```lean
theorem rgTorusPlanarWindowEdges_matching (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    (H r : ℝ) (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (hchart : ∀ v ∈ V, periodDistance true (triangleCenter v) center ≤ r) :
    (∀ e ∈ rgTorusPlanarWindowEdges T P V,
      honeycomb.Adj e.1 e.2) ∧
    (∀ e ∈ rgTorusPlanarWindowEdges T P V,
      ∀ f ∈ rgTorusPlanarWindowEdges T P V,
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f)
```

* Bounded-shape chart: `H`, `hH`, `hshape`, and `hr` give quotient injectivity on the vertex window.
* Local window: `center`, `V`, and `hchart` specify the planar lift.
* Quotient pattern restriction: `P` determines which planar edge candidates are retained.
* Conclusion: all retained edges are adjacent and form a partial matching; injectivity of the local chart prevents distinct planar copies of one quotient edge orbit.
* Source mapping: the local pattern-lift component of `lem:fat-coverage`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## `rgTorusPlanarWindowPattern`

Lean definition, verbatim:

```lean
noncomputable def rgTorusPlanarWindowPattern (T : RGTorusShape)
    (P : RGTorusPattern T) (V : Finset HexVertex)
    (H r : ℝ) (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H)
    (hr : 2 * r < (T.scale : ℝ) / (3 * H)) (center : DiagonalPoint)
    (hchart : ∀ v ∈ V, periodDistance true (triangleCenter v) center ≤ r) :
    SelectedPatchPattern
```

* Quotient pattern and finite planar window: `T`, `P`, and `V`.
* Embedded chart: `H`, `hH`, `hshape`, `hr`, `center`, and `hchart`.
* Conclusion carrier: the `SelectedPatchPattern` contains precisely the window edges whose quotient orbits lie in `P`; its adjacency and endpoint uniqueness are inherited from the torus matching and chart injectivity.
* Source mapping: the finite planar matching required to reuse the planar fat-coverage and entropy-patch results in the torus proof, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
### `rgTorusCutOpenEdgeLift_spec`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenEdgeLift_spec (T : RGTorusShape) (a b : ℝ)
    (e : RGTorusEdgeOrbit T) :
    triangleCenter (rgTorusCutOpenEdgeLift T a b e).1 ∈
      rgTorusHalfOpenCutCell T a b ∧
    quotientHex (rgPeriodLattice T.basis) (rgTorusCutOpenEdgeLift T a b e).1 =
      e.1.1 ∧
    quotientHex (rgPeriodLattice T.basis) (rgTorusCutOpenEdgeLift T a b e).2 =
      rgTorusEdgeWhiteEndpoint e
```

* Torus edge orbit and translated cut: `T`, `e`, `a`, and `b`.
* Half-open-cell representative: the first conjunct.
* Black endpoint orbit preservation: the second conjunct.
* White endpoint orbit preservation: the third conjunct.
* Source mapping: the canonical finite cut-open edge lift in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenEdgeLift_adj`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenEdgeLift_adj (T : RGTorusShape) (a b : ℝ)
    (e : RGTorusEdgeOrbit T) :
    honeycomb.Adj (rgTorusCutOpenEdgeLift T a b e).1
      (rgTorusCutOpenEdgeLift T a b e).2
```

* Torus edge orbit and translated cut: `T`, `e`, `a`, and `b`.
* Planar adjacency of the chosen edge lift: the conclusion.
* Source mapping: planar honeycomb edge carrier needed to apply `fatCoverage`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenPlanarEdges_matching`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarEdges_matching (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    (∀ e ∈ rgTorusCutOpenPlanarEdges T a b P, honeycomb.Adj e.1 e.2) ∧
    (∀ e ∈ rgTorusCutOpenPlanarEdges T a b P,
      ∀ f ∈ rgTorusCutOpenPlanarEdges T a b P,
        (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) → e = f)
```

* Torus, cut translation, and quotient matching: `T`, `a`, `b`, and `P`.
* Planar edge validity: the first conjunct.
* Planar endpoint disjointness: the second conjunct, inherited from the quotient partial matching.
* Source mapping: finite planar matching required for `fatCoverage`, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenPlanarRegion_projection`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarRegion_projection (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusProjection T ''
      coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _) =
        rgTorusCoveredRegion T P
```

* Torus, translated cut, and quotient edge pattern: `T`, `a`, `b`, and `P`.
* Finite planar matching region: the image of `coveredRegion` for `rgTorusCutOpenPlanarEdges`.
* Quotient covered region: the right hand side, defined from all planar lifts of each labelled torus edge orbit.
* Equality: each finite representative projects to its entire edge orbit's lozenge region; period translation gives the reverse inclusion.
* Source mapping: the finite matching and support transfer in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenEdgeLift_injective_on_pattern`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenEdgeLift_injective_on_pattern (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) :
    ∀ e ∈ P.1, ∀ f ∈ P.1,
      rgTorusCutOpenEdgeLift T a b e = rgTorusCutOpenEdgeLift T a b f → e = f
```

* Torus, translated cut, and partial matching: `T`, `a`, `b`, and `P`.
* Edge-orbit quantifiers and pattern membership: `e ∈ P.1` and `f ∈ P.1`.
* Injective finite lift: equality of the planar edge lifts implies equality of labelled quotient orbits.
* Source mapping: finite matching reindexing for the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenPlanarEdges_card`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarEdges_card (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    (rgTorusCutOpenPlanarEdges T a b P).card = P.1.card
```

* Quotient edge labels and finite planar image: `P.1` and `rgTorusCutOpenPlanarEdges T a b P`.
* Cardinality equality: every quotient matching edge orbit has one distinct canonical planar lift.
* Source mapping: balanced index reidentification for the torus exterior block assembly, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
### `rgTorusCutOpenPlanarSupport`

Lean definition, verbatim:

```lean
noncomputable def rgTorusCutOpenPlanarSupport (T : RGTorusShape)
    (a b : ℝ) (P : RGTorusPattern T) :
    Finset (QuotientHexVertex (rgPeriodLattice T.basis))
```

* Torus, cut translation, and matching: `T`, `a`, `b`, and `P` index the cut-open edge lift.
* Quotient support: the definition maps both planar endpoints of every lifted edge back to their quotient vertices and forms their finite union.
* Source mapping: the support carrier under the cut-open chart in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

### `rgTorusCutOpenPlanarSupport_projection`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarSupport_projection (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusCutOpenPlanarSupport T a b P = rgTorusPatternSupport P
```

* Torus, cut translation, and quotient pattern: `T`, `a`, `b`, and `P`.
* Planar support: `rgTorusCutOpenPlanarSupport T a b P` consists of the quotient images of the endpoints of the finite lifted matching.
* Quotient support: `rgTorusPatternSupport P` is the support of the original labelled edge orbits.
* Conclusion: the support map is onto exactly the original quotient support, preserving the vertex labels used for cut loss and patch counting.
* Source mapping: the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

/-!
### `rgTorusCutOpenPlanarRegion_area_le`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenPlanarRegion_area_le (T : RGTorusShape) (a b : ℝ)
    (P : RGTorusPattern T) :
    rgTorusArea T (rgTorusCoveredRegion T P) ≤
      diagonalArea
        (coveredRegion (rgTorusCutOpenPlanarEdges T a b P : Set _))
```

* Torus, translated cut, and pattern: `T`, `a`, `b`, and `P`.
* Quotient covered region: `rgTorusCoveredRegion T P` is the source's all-lifts torus region.
* Finite planar lift: `rgTorusCutOpenPlanarEdges` selects one edge representative per labelled orbit.
* Area comparison: projecting the finite covered region gives the quotient region; quotient projection does not increase area.
* Source mapping: cut-open region transfer, the proof of Lemma 5.14 [`lem:torus-entropy-patches`].
-/

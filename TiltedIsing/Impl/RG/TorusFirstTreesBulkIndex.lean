-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLocalPieces
public import TiltedIsing.Impl.RG.FirstTreesWindowCumulants
import Mathlib.Tactic

/-! # Common planar support index for the torus first step

The index keeps the ordered input tuple and the output support relative
to the pinned leg. A common translation of the whole piece is removed
by taking the coordinate of that leg to be zero (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

/-- One input of a connected first-step piece. A free source is attached
to a single black-to-white honeycomb edge. -/
abbrev TorusFirstTreesPlanarInput :=
  RGPlanarPattern ⊕ {e : HexVertex × HexVertex // honeycomb.Adj e.1 e.2 ∧ e.1.2 = true}

/-- One connected-expansion coefficient at a fixed physical root. The
origin is the default anchor. Ordered input
tuples retain their repetitions and the logarithmic factorial. -/
structure TorusFirstTreesPlanarRootedIndex (rootColor : Bool) (rootCoord : HexCoord := 0) where
  inputs : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput
  output : Finset HexVertex
  root_mem : (rootCoord, rootColor) ∈ output

/-- The finite triangle support of an input, including the endpoints of
any free source. -/
noncomputable def TorusFirstTreesPlanarInput.support :
    TorusFirstTreesPlanarInput → Finset HexVertex
  | .inl P => rgPlanarPatternSupportFinset P
  | .inr e => {e.val.1, e.val.2}

/-- The support needed for an entire rooted piece. Separate marked source
edges can be included in the same finite test for a local gauge. -/
noncomputable def TorusFirstTreesPlanarRootedIndex.positions {rootColor : Bool} {rootCoord : HexCoord}
    (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord) (source : Finset HexVertex) :
    Finset HexCoord :=
  ((Finset.univ.biUnion (fun v => (i.inputs.2 v).support)) ∪ i.output ∪ source).image Prod.fst

/-- Each fixed rooted piece and its finite source set eventually fit in a
single injective planar chart, independently of the twist. -/
theorem torusFirstTrees_planarRootedIndex_eventually_embeds
    {rootColor : Bool} {rootCoord : HexCoord} (T : FirstStepTorusFamily)
    (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord) (source : Finset HexVertex) :
    ∀ᶠ n in atTop,
      Set.InjOn (QuotientAddGroup.mk' (T.lattice n)) (i.positions source : Set HexCoord) :=
  torusFirstTrees_eventually_injective_planarPositions T (i.positions source)

/-- An actual planar honeycomb edge projects with exactly its original
two endpoints, in either ordering of the planar edge. -/
theorem torusFirstTrees_projectedEdge_support (T : RGTorusShape) (e : HexVertex × HexVertex)
    (h : honeycomb.Adj e.1 e.2) :
    rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) =
      {quotientHex (rgPeriodLattice T.basis) e.1,
        quotientHex (rgPeriodLattice T.basis) e.2} := by
  let L := rgPeriodLattice T.basis
  rcases e with ⟨⟨x, b⟩, v⟩
  cases b
  · obtain ⟨r, rfl⟩ := (honeycomb_adj_white_iff x v).mp h
    have ht : (lozengeNeighbor (whiteVertex x) r).2 = true := by
      fin_cases r <;> rfl
    change {quotientHex L (blackVertex (lozengeNeighbor (whiteVertex x) r).1),
      quotientNeighbor L (quotientHex L (blackVertex (lozengeNeighbor (whiteVertex x) r).1))
        (edgeOrientation (whiteVertex x) (lozengeNeighbor (whiteVertex x) r))} = _
    have hb : blackVertex (lozengeNeighbor (whiteVertex x) r).1 =
        lozengeNeighbor (whiteVertex x) r := Prod.ext rfl ht.symm
    change honeycomb.Adj (whiteVertex x) (lozengeNeighbor (whiteVertex x) r) at h
    rw [hb, edgeOrientation_symm h, quotientNeighbor_mk,
      lozengeNeighbor_edgeOrientation h.symm]
    exact Finset.pair_comm _ _
  · change honeycomb.Adj (blackVertex x) v at h
    change {quotientHex L (blackVertex x),
      quotientNeighbor L (quotientHex L (blackVertex x)) (edgeOrientation (blackVertex x) v)} = _
    rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation h]
    rfl

/-- Project an actual connected planar matching into an embedded quotient
chart. Both the geometric support and every orientation label are
retained. The construction is used on the eventual embedding event. -/
noncomputable def torusFirstTrees_projectPlanarPattern
    (T : RGTorusShape) (P : RGPlanarPattern)
    (hinj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    RGTorusPattern T := by
  let L := rgPeriodLattice T.basis
  let E := rgPlanarPatternEdges P
  let S := rgPlanarPatternSupportFinset P
  let W := E.image (rgPlanarEdgeOrbit T)
  have hEnds (e : HexVertex × HexVertex) (he : e ∈ E) :
      rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) =
        {quotientHex L e.1, quotientHex L e.2} :=
    torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))
  have hS : rgTorusEdgeFamilySupport W = S.image (quotientHex L) := by
    ext v
    simp only [rgTorusEdgeFamilySupport, W, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
      rw [hEnds e he] at hv
      rcases Finset.mem_insert.mp hv with h | h
      · exact ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, h.symm⟩
      · exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩,
          (Finset.mem_singleton.mp h).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      refine ⟨_, ⟨e, he, rfl⟩, ?_⟩
      rw [hEnds e he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
      exact hxe.imp (congrArg (quotientHex L)) (congrArg (quotientHex L))
  have hc : (honeycomb.induce (S : Set HexVertex)).Connected := by
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  have hne : W.Nonempty := by
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨e, he, _⟩ := Finset.mem_biUnion.mp v.property
    exact ⟨_, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩
  refine ⟨W, hne, ?_, ?_⟩
  · intro e he f hf hne
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.mp hf
    rw [hEnds e' he', hEnds f' hf']
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have extract {z : HexVertex × HexVertex}
        (h : x ∈ ({quotientHex L z.1, quotientHex L z.2} :
          Finset (QuotientHexVertex L))) :
        ∃ u ∈ ({z.1, z.2} : Finset HexVertex), quotientHex L u = x := by
      rcases Finset.mem_insert.mp h with h | h
      · exact ⟨z.1, by simp, h.symm⟩
      · exact ⟨z.2, by simp, (Finset.mem_singleton.mp h).symm⟩
    obtain ⟨u, hu, hux⟩ := extract hx
    obtain ⟨v, hv, hvx⟩ := extract hy
    have huv : u = v := hinj (Finset.mem_biUnion.mpr ⟨e', he', hu⟩)
      (Finset.mem_biUnion.mpr ⟨f', hf', hv⟩) (hux.trans hvx.symm)
    have hshare : e'.1 = f'.1 ∨ e'.1 = f'.2 ∨ e'.2 = f'.1 ∨ e'.2 = f'.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact Or.inl huv
      · exact Or.inr (Or.inl huv)
      · exact Or.inr (Or.inr (Or.inl huv))
      · exact Or.inr (Or.inr (Or.inr huv))
    exact hne (congrArg (rgPlanarEdgeOrbit T)
      (P.1.2.2 e' (P.2.1.mem_toFinset.mp he') f' (P.2.1.mem_toFinset.mp hf') hshare))
  · rw [hS]
    let hom : SimpleGraph.Hom (honeycomb.induce (S : Set HexVertex))
        ((quotientHoneycomb L).induce ((S.image (quotientHex L)) : Set _)) :=
      { toFun := fun v => ⟨quotientHex L v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩
        map_rel' := fun {v z} hadj =>
          (quotientHoneycomb_adj_iff _ _ _).mpr ⟨v.val, z.val, rfl, rfl, hadj⟩ }
    apply hc.map hom
    intro v
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp v.property
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩

/-- Project an interaction pattern or a free source in an injective chart.
The two summands preserve the distinction between an interaction and a source
even when they occupy the same dimer. -/
noncomputable def TorusFirstTreesPlanarInput.project (T : RGTorusShape)
    (p : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)) :
    RGTorusPattern T ⊕ RGTorusEdgeOrbit T :=
  match p with
  | .inl P => .inl (torusFirstTrees_projectPlanarPattern T P hi)
  | .inr e => .inr (rgPlanarEdgeOrbit T e.val)

/-- A joint chart embeds the support of every input in the rooted tuple. -/
theorem TorusFirstTreesPlanarRootedIndex.inputSupport_injective
    {rootColor : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord)
    (source : Finset HexVertex) (L : AddSubgroup HexCoord)
    (hi : Set.InjOn (QuotientAddGroup.mk' L) (i.positions source : Set HexCoord))
    (j : Fin (i.inputs.1 + 1)) :
    Set.InjOn (quotientHex L) ((i.inputs.2 j).support : Set HexVertex) := by
  have hmem {v : HexVertex} (hv : v ∈ (i.inputs.2 j).support) :
      v.1 ∈ i.positions source := by
    apply Finset.mem_image.mpr
    exact ⟨v, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩)), rfl⟩
  intro x hx y hy hxy
  exact Prod.ext (hi (hmem hx) (hmem hy) (congrArg Prod.fst hxy))
    ((quotientHex_eq_iff L x y).mp hxy).2

/-- Project the entire rooted tuple in one chart, preserving order and
repetitions and hence the logarithmic factorial (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def TorusFirstTreesPlanarRootedIndex.projectInputs
    {rootColor : Bool} {rootCoord : HexCoord} (i : TorusFirstTreesPlanarRootedIndex rootColor rootCoord)
    (source : Finset HexVertex) (T : RGTorusShape)
    (hi : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (i.positions source : Set HexCoord)) :
    FirstTreeInputTupleIndex (RGTorusPattern T ⊕ RGTorusEdgeOrbit T) :=
  ⟨i.inputs.1, fun j => (i.inputs.2 j).project T
    (i.inputSupport_injective source (rgPeriodLattice T.basis) hi j)⟩

/-- The small-pattern domain of the chosen planar lift in Definition 4.3 [`def:rg-admissible`]. -/
abbrev TorusFirstTreesSmallPattern {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) :=
  {Q : RGTorusPattern T // (rgTorusPatternSize Q : ℝ) < D.cstar * ((T.scale : ℕ) : ℝ)}

/-- A canonical planar lift for one quotient. The edge-image equality defines
its projection without any choice of a chart or any endpoint-order convention. -/
def TorusFirstTreesCanonicalPattern {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori) :=
  {P : RGPlanarPattern // ∃ Q : TorusFirstTreesSmallPattern D T,
    (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) = Q.val.val ∧
      D.planarLift T hT Q.val Q.property = P}

/-- Projection of the chosen planar lift, expressed as an equality of the
actual finite sets of labelled edge orbits. -/
theorem torusFirstTrees_canonicalLift_edges {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (Q : TorusFirstTreesSmallPattern D T) :
    (rgPlanarPatternEdges (D.planarLift T hT Q.val Q.property)).image
      (rgPlanarEdgeOrbit T) = Q.val.val := by
  ext e
  rw [D.planarLift_projects T hT Q.val Q.property e]
  simp only [Finset.mem_image, rgPlanarPatternEdges, Set.Finite.mem_toFinset]
  exact exists_congr fun f => and_congr_right fun _ => eq_comm

/-- The quotient map is injective on the sites of every chosen small
lift. Size preservation gives injectivity on edges and the quotient
matching property prevents collisions between their endpoints. -/
theorem torusFirstTrees_canonicalLift_injective {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (Q : TorusFirstTreesSmallPattern D T) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (D.planarLift T hT Q.val Q.property) : Set HexVertex) := by
  let P := D.planarLift T hT Q.val Q.property
  let L := rgPeriodLattice T.basis
  let p := quotientHex L
  let orbit := rgPlanarEdgeOrbit T
  have himage : (rgPlanarPatternEdges P).image orbit = Q.val.val :=
    torusFirstTrees_canonicalLift_edges D T hT Q
  have hcard : ((rgPlanarPatternEdges P).image orbit).card =
      (rgPlanarPatternEdges P).card := by
    rw [himage, rgPlanarPatternEdges_card]
    exact D.planarLift_size T hT Q.val Q.property
  have heInj := Finset.card_image_iff.mp hcard
  have hade (e : HexVertex × HexVertex) (he : e ∈ rgPlanarPatternEdges P) :
      honeycomb.Adj e.1 e.2 :=
    P.1.2.1 e (P.2.1.mem_toFinset.mp he)
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨f, hf, hyf⟩ := Finset.mem_biUnion.mp hy
  have hmem (r : HexVertex × HexVertex) (hr : r ∈ rgPlanarPatternEdges P) :
      orbit r ∈ Q.val.val := himage ▸ Finset.mem_image.mpr ⟨r, hr, rfl⟩
  have hEnds (r : HexVertex × HexVertex) (hr : r ∈ rgPlanarPatternEdges P)
      (z : HexVertex) (hz : z ∈ ({r.1, r.2} : Finset HexVertex)) :
      p z ∈ rgTorusEdgeOrbitSupport (orbit r) := by
    rw [torusFirstTrees_projectedEdge_support T r (hade r hr)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact hz.imp (congrArg p) (congrArg p)
  have horbit : orbit e = orbit f := by
    by_contra hn
    have hy' : p x ∈ rgTorusEdgeOrbitSupport (orbit f) := by
      change p x = p y at hxy
      rw [hxy]
      exact hEnds f hf y hyf
    exact Finset.disjoint_left.mp (Q.val.2.2.1 _ (hmem e he) _ (hmem f hf) hn)
      (hEnds e he x hxe) hy'
  have hef := heInj he hf horbit
  subst f
  have hopposite : e.1.2 ≠ e.2.2 := by
    have ha := hade e he
    rcases e with ⟨⟨z, b⟩, u⟩
    cases b
    · obtain ⟨r, rfl⟩ := (honeycomb_adj_white_iff z u).mp ha
      change false ≠ true
      decide
    · obtain ⟨r, rfl⟩ := (honeycomb_adj_black_iff z u).mp ha
      change true ≠ false
      decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe hyf
  rcases hxe with rfl | rfl <;> rcases hyf with rfl | rfl
  · rfl
  · have hc := congrArg (fun v : QuotientHexVertex L => v.2) hxy
    exact (hopposite hc).elim
  · have hc := congrArg (fun v : QuotientHexVertex L => v.2) hxy
    exact (hopposite hc.symm).elim
  · rfl

/-- Projecting the chosen lift through its injective chart recovers the
actual torus matching, with the original orientation labels. -/
theorem torusFirstTrees_project_canonicalLift {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (Q : TorusFirstTreesSmallPattern D T) :
    torusFirstTrees_projectPlanarPattern T (D.planarLift T hT Q.val Q.property)
      (torusFirstTrees_canonicalLift_injective D T hT Q) = Q.val :=
  Subtype.ext (torusFirstTrees_canonicalLift_edges D T hT Q)

/-- Each small torus pattern has exactly one fixed point of lift after
projection. This is a bijection at the specified torus and scale. -/
noncomputable def torusFirstTrees_canonicalPatternEquiv {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori) :
    TorusFirstTreesSmallPattern D T ≃ TorusFirstTreesCanonicalPattern D T hT :=
  Equiv.ofBijective
    (fun Q => ⟨D.planarLift T hT Q.val Q.property, Q,
      torusFirstTrees_canonicalLift_edges D T hT Q, rfl⟩)
    ⟨fun Q R h => Subtype.ext (Subtype.ext
        ((torusFirstTrees_canonicalLift_edges D T hT Q).symm.trans
          ((congrArg (fun P : TorusFirstTreesCanonicalPattern D T hT =>
            (rgPlanarPatternEdges P.val).image (rgPlanarEdgeOrbit T)) h).trans
              (torusFirstTrees_canonicalLift_edges D T hT R)))),
      fun ⟨_P, Q, _, hP⟩ => ⟨Q, Subtype.ext hP⟩⟩

/-- The torus coefficient is the planar coefficient of its canonical fixed
point, for the given admissible temperature and parameter (Definition 4.3 [`def:rg-admissible`]). -/
theorem torusFirstTrees_canonicalPattern_coefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (Q : TorusFirstTreesSmallPattern D T) :
    D.torusCoefficient β ξ T hT Q.val =
      D.planarCoefficient β ξ (torusFirstTrees_canonicalPatternEquiv D T hT Q).val :=
  D.common_bulk_coefficients β hβ ξ hξ T hT Q.val Q.property

/-- Anchoring the represented lift by a simultaneous planar translation
preserves its coefficient. -/
theorem torusFirstTrees_canonicalPattern_translatedCoefficient {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (Q : TorusFirstTreesSmallPattern D T) (P : RGPlanarPattern)
    (hP : rgPlanarTranslationRelated (torusFirstTrees_canonicalPatternEquiv D T hT Q).val P) :
    D.torusCoefficient β ξ T hT Q.val = D.planarCoefficient β ξ P :=
  (torusFirstTrees_canonicalPattern_coefficient D T hT β hβ ξ hξ Q).trans
    (D.planar_translation_invariant β hβ ξ hξ _ P hP)

end TiltedIsing.Impl.RG

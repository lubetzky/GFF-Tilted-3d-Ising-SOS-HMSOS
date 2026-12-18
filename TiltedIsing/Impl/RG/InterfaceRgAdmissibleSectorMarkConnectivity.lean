-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
import TiltedIsing.Impl.Interface.ConnectedCarrierUnion
import TiltedIsing.Impl.Interface.InterfaceBallKeep
import TiltedIsing.Impl.Interface.InterfaceGroupSixClassCover
import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity

/-! # Connectivity of the tiling closure of an auxiliary contact mark -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

private theorem auxiliaryContactClosure_mem_iff
    (x : U.family.Label (some s)) (q : ↥Ref) :
    q ∈ interfaceContactClosurePattern U (some s) Ref x ↔
      ∃ v ∈ quotientHex Λ '' U.projectedCarrier (some s) x,
        v ∈ periodicTileEdge _ _ _ (auxiliaryContactReferenceTile U s q) := by
  let S := U.sectorEquiv s
  let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s q.val)
  have hb := interfaceCylinderPlaquetteProjection_liftOne S (U.auxiliaryPlaquetteEquiv s q.val)
  have href := (auxiliaryContactFace_equiv_mem U s _
    (auxiliaryReference_plaquettes_finite S) q.val).mp q.property
  rw [← hb, auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S)] at href
  have hsurf : IsSurfacePlaquette (auxiliaryReference S) b.1 b.2 := by
    have h := (orientedReferenceFace_positive_of_monotone (auxiliaryReference S)
      (auxiliaryReference_isMonotone S) (b, auxiliaryReference S b.1) ⟨href, rfl⟩).2
    exact h
  have ht := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s b.1 b.2 hsurf q hb.symm
  dsimp only at ht
  rw [ht, periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj b.1 b.2)]
  have hmem (v : QuotientHexVertex Λ) :
      v ∈ Sym2.map (quotientHex Λ) s((plaquetteEdge b.1 b.2).1, (plaquetteEdge b.1 b.2).2) ↔
        v ∈ quotientHex Λ '' (projectedPlaquetteTriangles b : Set HexVertex) := by
    simp only [Sym2.map_mk, Sym2.mem_iff, projectedPlaquetteTriangles, Finset.coe_insert,
      Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  rw [show q ∈ interfaceContactClosurePattern U (some s) Ref x ↔
      interfacePlaquetteMeetsProjectedCarrier U (some s) q.val x by
    simp [interfaceContactClosurePattern]]
  constructor
  · rintro ⟨a, ha, v, hv, d, hd⟩
    refine ⟨quotientHex Λ v, ⟨v, hv, rfl⟩, (hmem _).mpr ⟨a, ha, ?_⟩⟩
    rw [← hd, quotientHex_translate_period d.property]
  · rintro ⟨_, ⟨v, hv, rfl⟩, hm⟩
    obtain ⟨a, ha, he⟩ := (hmem _).mp hm
    obtain ⟨hd, hc⟩ := (quotientHex_eq_iff Λ v a).mp he.symm
    refine ⟨a, ha, v, hv, ⟨v.1 - a.1, hd⟩, Prod.ext ?_ hc.symm⟩
    change a.1 + (v.1 - a.1) = v.1
    abel

/-- A label's projected carrier is one nonempty connected lift, before
identifying triangles modulo the diagonal periods. -/
theorem auxiliaryProjectedCarrier_planarConnected (x : U.family.Label (some s)) :
    let C := U.projectedCarrier (some s) x
    C.Nonempty ∧ ∀ v ∈ C, ∀ w ∈ C,
      Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ honeycomb.Adj a b) v w := by
  intro C
  let S := U.sectorEquiv s
  let N := (U.family.carrier (some s) x).map (U.auxiliaryPlaquetteEquiv s).toEmbedding
  have hex : ∃ root : InterfaceCylinderLiftRoot S N, C = interfaceConnectedCarrierProjection S N root :=
    ⟨_, rfl⟩
  obtain ⟨root, hroot⟩ := hex
  rw [hroot]
  refine ⟨⟨(plaquetteEdge root.val.1 root.val.2).1, root.val,
    ⟨root.property, SimpleGraph.Reachable.refl _⟩, by simp [projectedPlaquetteTriangles]⟩, ?_⟩
  exact interfaceConnectedCarrierProjection_connected S N root

private theorem auxiliaryProjectedCarrier_connected (x : U.family.Label (some s)) :
    ((honeycombTorus (S₀).n (S₀).Θ₁ (S₀).Θ₂).induce
      (quotientHex Λ '' U.projectedCarrier (some s) x)).Connected := by
  let S := U.sectorEquiv s
  let C := U.projectedCarrier (some s) x
  obtain ⟨hCne, hconn⟩ := auxiliaryProjectedCarrier_planarConnected U s x
  let H := (honeycombTorus S.n S.Θ₁ S.Θ₂).induce (quotientHex Λ '' C)
  have : Nonempty {v // v ∈ quotientHex Λ '' C} :=
    ⟨⟨_, Set.mem_image_of_mem _ hCne.choose_spec⟩⟩
  refine ⟨?_⟩
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  have hwalk : Relation.ReflTransGen (BallAdj honeycomb C) a b := hconn a ha b hb
  have hpath {a b : HexVertex} (path : Relation.ReflTransGen (BallAdj honeycomb C) a b) :
      ∀ (ha : a ∈ C) (hb : b ∈ C), H.Reachable
        ⟨quotientHex Λ a, Set.mem_image_of_mem _ ha⟩
        ⟨quotientHex Λ b, Set.mem_image_of_mem _ hb⟩ := by
    induction path with
    | refl => intro ha hb; exact SimpleGraph.Reachable.refl _
    | tail _ hstep ih =>
      intro ha hb
      exact (ih ha hstep.1).trans (SimpleGraph.Adj.reachable
        ((quotientHoneycomb_adj_iff Λ _ _).mpr ⟨_, _, rfl, rfl, hstep.2.2⟩))
  exact hpath hwalk ha hb

/-- Every contact mark on the actual auxiliary matching has a connected
tile support after the reference-tiling closure (the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryContactClosurePattern_connected (x : U.family.Label (some s)) :
    let S := U.sectorEquiv s
    let W := (interfaceContactClosurePattern U (some s) Ref x).map
      (auxiliaryContactReferenceTile U s)
    ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ W : Set _)).Connected := by
  intro S W
  let V := quotientHex Λ '' U.projectedCarrier (some s) x
  let hV : V.Finite := Set.toFinite V
  let A := hV.toFinset
  have hA : (A : Set (QuotientHexVertex Λ)) = V := hV.coe_toFinset
  letI : Fintype (QuotientHexVertex Λ) := Fintype.ofFinite _
  letI : DecidableEq (PeriodicTile S.n S.Θ₁ S.Θ₂) := Classical.decEq _
  apply periodicPatternSupport_connected_of_meets
    (show ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce (A : Set _)).Connected by
      rw [hA]
      exact auxiliaryProjectedCarrier_connected U s x)
  · intro v hv
    have hv' : v ∈ V := hV.mem_toFinset.mp hv
    let m := S.matching
    let w := if v.2 then v else m.mate v
    have hw : w.2 = true := by
      have hc : (m.mate v).2 = !v.2 := by rw [m.orientation_spec]; rfl
      cases h : v.2 <;> simp [w, h, hc]
    let e : PeriodicTile S.n S.Θ₁ S.Θ₂ := (w, m.orientation w)
    have he : e ∈ canonicalMatchingTiles m := by
      unfold canonicalMatchingTiles
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
    have hve : v = w ∨ v = quotientNeighbor Λ w (m.orientation w) := by
      rw [← m.orientation_spec]
      cases h : v.2
      · exact Or.inr (by simp [w, h, m.involutive v])
      · exact Or.inl (by simp [w, h])
    obtain ⟨q, hq⟩ := auxiliaryContactReferenceTile_surjOn U s e he
    have hql : q ∈ interfaceContactClosurePattern U (some s) Ref x :=
      (auxiliaryContactClosure_mem_iff U s x q).mpr
        ⟨v, hv', by simpa [hq, e, periodicTileEdge, Sym2.mem_iff] using hve⟩
    exact (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ W v).mpr
      ⟨e, hq ▸ Finset.mem_map_of_mem _ hql, hve⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨v, hv, he⟩ := (auxiliaryContactClosure_mem_iff U s x q).mp hq
    exact ⟨v, hV.mem_toFinset.mpr hv, he⟩

local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "Mark" => AuxiliaryReferenceMark U s

/-- The closure tiles of a single reference mark on its matching. -/
def auxiliaryReferenceMarkTiles (m : Mark) : Finset Tile :=
  (interfaceContactClosurePattern U (some s) Ref m.1).map (auxiliaryContactReferenceTile U s)

/-- The tile support of a reference-only marked gas configuration. -/
def auxiliaryReferenceGasTiles (g : Mark →₀ ℕ) : Finset Tile :=
  g.support.biUnion (auxiliaryReferenceMarkTiles U s)

/-- The actual closure contains the full quotient projection of the label
carrier. Each projected triangle is covered by the tile of the reference
matching incident to that triangle. -/
theorem auxiliaryReferenceLabelClosure_covers_carrier
    (x : U.family.Label (some s)) :
    let W := (interfaceContactClosurePattern U (some s) Ref x).map
      (auxiliaryContactReferenceTile U s)
    quotientHex Λ '' U.projectedCarrier (some s) x ⊆
      (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ W : Set _) := by
  intro W v hv
  letI : Fintype (QuotientHexVertex Λ) := Fintype.ofFinite _
  letI : DecidableEq Tile := Classical.decEq _
  let m := (S₀).matching
  let w := if v.2 then v else m.mate v
  have hw : w.2 = true := by
    have hc : (m.mate v).2 = !v.2 := by rw [m.orientation_spec]; rfl
    cases h : v.2 <;> simp [w, h, hc]
  let q : Tile := (w, m.orientation w)
  have hq : q ∈ canonicalMatchingTiles m := by
    unfold canonicalMatchingTiles
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hqv : v = w ∨ v = quotientNeighbor Λ w (m.orientation w) := by
    rw [← m.orientation_spec]
    cases h : v.2
    · exact Or.inr (by simp [w, h, m.involutive v])
    · exact Or.inl (by simp [w, h])
  obtain ⟨p, hp⟩ := auxiliaryContactReferenceTile_surjOn U s q hq
  have hmem := (auxiliaryContactClosure_mem_iff U s x p).mpr
    ⟨v, hv, by simpa only [hp, q, periodicTileEdge, Sym2.mem_iff] using hqv⟩
  exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr
    ⟨q, hp ▸ Finset.mem_map_of_mem _ hmem, hqv⟩

/-- On a window containing the projected carrier, the actual reference-mark
closure keeps precisely the tiles of the window that meet that carrier. -/
theorem auxiliaryReferenceLabelClosure_eq_filter
    (x : U.family.Label (some s)) (W : Finset Tile) (hW : W ⊆ canonicalMatchingTiles (S₀).matching)
    (hcarrier : quotientHex Λ '' U.projectedCarrier (some s) x ⊆
      (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂ W : Set _)) :
    (interfaceContactClosurePattern U (some s) Ref x).map (auxiliaryContactReferenceTile U s) =
      W.filter (fun q => ∃ v ∈ quotientHex Λ '' U.projectedCarrier (some s) x,
        v ∈ periodicTileEdge _ _ _ q) := by
  ext q
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨v, hv, he⟩ := (auxiliaryContactClosure_mem_iff U s x p).mp hp
    obtain ⟨q, hq, hqv⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ W v).mp (hcarrier hv)
    have ht := auxiliaryContactReferenceTile_mem U s p
    have hpv : v = (auxiliaryContactReferenceTile U s p).1 ∨
        v = quotientNeighbor Λ (auxiliaryContactReferenceTile U s p).1
          (auxiliaryContactReferenceTile U s p).2 := by
      simpa only [periodicTileEdge, Sym2.mem_iff] using he
    have heq := canonicalMatchingTiles_eq_of_commonTriangle (S₀).matching _ q ht (hW hq) v hpv hqv
    exact ⟨heq ▸ hq, v, hv, he⟩
  · rintro ⟨hq, v, hv, he⟩
    obtain ⟨p, hp⟩ := auxiliaryContactReferenceTile_surjOn U s q (hW hq)
    exact ⟨p, (auxiliaryContactClosure_mem_iff U s x p).mpr ⟨v, hv, hp.symm ▸ he⟩, hp⟩

/-- Every connected group of auxiliary reference marks, including in
the inactive branch, has connected support in the actual matching torus
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryReferenceGroup_pattern_connected
    (g : AuxiliaryReferenceMark U s →₀ ℕ)
    (hg : IsGroup (AuxiliaryReferenceMarkOverlap U s) g) :
    let S := U.sectorEquiv s
    ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (auxiliaryReferenceGasTiles U s g) : Set _)).Connected := by
  intro S
  let tiles := auxiliaryReferenceMarkTiles U s
  let face := auxiliaryReferenceMarkFootprint U s
  let H := (overlapGraph face).induce (g.support : Set _)
  let G := honeycombTorus S.n S.Θ₁ S.Θ₂
  let P (m : ↥g.support) : Set (QuotientHexVertex Λ) :=
    periodicPatternSupport S.n S.Θ₁ S.Θ₂ (tiles m.val)
  have hH : H.Connected := by
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hg.1
    have : Nonempty ↥(g.support : Set _) := ⟨⟨a, ha⟩⟩
    refine ⟨?_⟩
    intro m n
    have hp {a b} (path : Relation.ReflTransGen (SuppRel (AuxiliaryReferenceMarkOverlap U s) g) a b) :
        ∀ (ha : a ∈ g.support) (hb : b ∈ g.support), H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      induction path with
      | refl => intro ha hb; exact SimpleGraph.Reachable.refl _
      | @tail b c hab hbc ih =>
        intro ha hc
        have hr := ih ha hbc.1
        by_cases he : b = c
        · subst c
          exact hr
        · exact hr.trans (SimpleGraph.Adj.reachable ⟨he, hbc.2.2⟩)
    exact hp (hg.2 m.val m.property n.val n.property) m.property n.property
  have hP (m : ↥g.support) : (G.induce (P m)).Connected :=
    auxiliaryContactClosurePattern_connected U s m.val.1
  have hE {a b : ↥g.support} (hab : H.Adj a b) : (G.induce (P a ∪ P b)).Connected := by
    have hd : ¬ Disjoint (face a.val) (face b.val) := hab.2
    obtain ⟨q, hqa, hqb⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨qa, ha, hqa⟩ := Finset.mem_image.mp hqa
    obtain ⟨qb, hb, hqb⟩ := Finset.mem_image.mp hqb
    have he : qa = qb := Subtype.ext (hqa.trans hqb.symm)
    subst qb
    let e := auxiliaryContactReferenceTile U s qa
    have hmem (m : ↥g.support) (hm : qa ∈ interfaceContactClosurePattern U (some s) Ref m.val.1) :
        e.1 ∈ P m :=
      (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr
        ⟨e, Finset.mem_map_of_mem _ hm, Or.inl rfl⟩
    exact G.induce_union_connected (hP a).preconnected (hP b).preconnected
      ⟨e.1, hmem a ha, hmem b hb⟩
  have heq : (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (g.support.biUnion tiles) :
      Set (QuotientHexVertex Λ)) = ⋃ m, P m := by
    ext v
    simp only [Finset.mem_coe, periodicPatternSupport, Finset.mem_biUnion,
      Set.mem_iUnion, P]
    constructor
    · rintro ⟨e, ⟨m, hm, he⟩, hv⟩
      exact ⟨⟨m, hm⟩, e, he, hv⟩
    · rintro ⟨m, e, he, hv⟩
      exact ⟨e, ⟨m.val, m.property, he⟩, hv⟩
  change (G.induce (periodicPatternSupport S.n S.Θ₁ S.Θ₂ (g.support.biUnion tiles) : Set _)).Connected
  rw [heq]
  exact carrierUnion_connected_of_edgeUnions H G P hH hP hE

end
end TiltedIsing.Impl.RG

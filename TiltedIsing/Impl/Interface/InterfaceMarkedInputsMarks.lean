-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsChange
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionMarkFootprint
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode

/-! # Connection inputs of the interface marked law, mark side

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Each mark footprint is connected, meets the footprints of its neighbors and has at most `C₁m_X` tiles"), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (a label is retained when the
tiling closure of its projection lies in the window). The footprint of a contact label `X` is the
union of the quotient triangles of its carrier plaquettes and of the reference faces of its closure
pattern (the reference faces whose lozenges share a triangle with the projected carrier). Fields
`conn_mark`, `forbidden_mark` and the mark part of `change_footprint` of
`InterfaceMarkedConnectionInputs`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Marks

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- Transport of a cube quotient along equality of the subgroups (the same cast as in
`interfacePhysicalPlaquetteEquiv`). -/
private def markQuotientEqEquiv {G H : AddSubgroup Cube} (h : G = H) :
    Cube ⧸ G ≃ Cube ⧸ H := by rw [← h]

private theorem markQuotientEqEquiv_mk {G H : AddSubgroup Cube} (h : G = H) (c : Cube) :
    markQuotientEqEquiv h (QuotientAddGroup.mk c) = QuotientAddGroup.mk c := by
  subst H
  rfl

/-- The physical plaquette orbit of a bond is the auxiliary plaquette `(normal, class of the cube)`
(the canonical equivalence only changes the product order and transports the quotient). -/
theorem interfacePhysicalPlaquetteEquiv_mk (c : Cube) (j : Fin 3) :
    interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk c, j) =
      (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).symm
        (j, (QuotientAddGroup.mk c)) := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have hp : (U.sectorEquiv s).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa [s] using interfacePhysicalSector_periodLattice hn M hM
  have hmap : interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk c, j) =
      (U.auxiliaryPlaquetteEquiv s).symm (j, markQuotientEqEquiv hp.symm (QuotientAddGroup.mk c)) :=
    rfl
  rw [hmap, markQuotientEqEquiv_mk]

/-- The quotient plaquette orbit of any covering bond of a contact plaquette is the physical
plaquette orbit of that plaquette. -/
theorem interfacePhysicalPlaquetteEquiv_symm_of_lift
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M)) (b : Bond)
    (hb : b ∈ InterfaceCylinderPlaquette.lift
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
      (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) p)) :
    (interfacePhysicalPlaquetteEquiv U hn M hM).symm p = (QuotientAddGroup.mk b.1, b.2) := by
  have h2 : (U.auxiliaryPlaquetteEquiv
      (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))) p =
      (b.2, (QuotientAddGroup.mk b.1)) := Prod.ext hb.1.symm hb.2.symm
  have h3 : interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk b.1, b.2) = p := by
    rw [interfacePhysicalPlaquetteEquiv_mk]
    exact (Equiv.symm_apply_eq _).mpr h2.symm
  rw [Equiv.symm_apply_eq]
  exact h3.symm

/-- Adjacent plaquettes of the cubic lattice have honeycomb-adjacent projected triangles
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]); the bond form of the cross-adjacency. -/
theorem interfacePlaquetteAdj_cross (q r : Bond) (hqr : TiltedIsing.PlaquetteAdj q r) :
    ∃ x ∈ projectedPlaquetteTriangles q, ∃ y ∈ projectedPlaquetteTriangles r, honeycomb.Adj x y := by
  obtain ⟨hneq, c, i, j, hij, hq, hr⟩ := hqr
  have hk : ∃ k : Fin 4, q = interfaceSquareEdgeBond c i j k := by
    rcases hq with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  have hl : ∃ l : Fin 4, r = interfaceSquareEdgeBond c i j l := by
    rcases hr with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  have hkl : k ≠ l := by
    intro he
    apply hneq
    rw [hk, hl, he]
  obtain ⟨x, hx, y, hy, hxy⟩ := interfaceSquareEdgeTriangles_cross c i j hij k l hkl
  exact ⟨x, by simpa [hk] using hx, y, by simpa [hl] using hy, hxy⟩

/-- The two quotient triangles of a plaquette orbit are adjacent in the honeycomb torus, hence
form a connected set. -/
theorem interfaceQuotientPlaquetteTriangles_connected
    (o : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPlaquetteTriangles o :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective o.1
  have ho : o = (QuotientAddGroup.mk (c, o.2).1, (c, o.2).2) := Prod.ext hc.symm rfl
  rw [ho, interfaceQuotientPlaquetteTriangles_mk]
  have hadj : (honeycombTorus n Θ₁ Θ₂).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c o.2).1)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c o.2).2) :=
    (quotientHoneycomb_adj_iff _ _ _).mpr ⟨_, _, rfl, rfl, plaquetteEdge_adj _ _⟩
  have hset : ((quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (c, o.2) :
      Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      {quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c o.2).1,
        quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c o.2).2} := by
    simp [quotientPlaquetteTriangles]
  rw [hset]
  exact SimpleGraph.induce_pair_connected_of_adj hadj

/-- Adjacent contact plaquettes have covering bonds that are adjacent in the cubic lattice. -/
theorem interfaceContactPlaquette_adj_lift
    (a b : U.family.Plaquette (interfacePhysicalContactWorld U hn M))
    (hab : (U.family.graph (interfacePhysicalContactWorld U hn M)).Adj a b) :
    ∃ b₁ ∈ InterfaceCylinderPlaquette.lift
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
        (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) a),
      ∃ b₂ ∈ InterfaceCylinderPlaquette.lift
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)))
        (U.auxiliaryPlaquetteEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) b),
      TiltedIsing.PlaquetteAdj b₁ b₂ := by
  have h := (U.auxiliaryGraph_matches
    (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) a b).mp hab
  obtain ⟨-, b₁, hb₁, b₂, hb₂, hadj⟩ := h
  exact ⟨b₁, hb₁, b₂, hb₂, hadj⟩

/-- **The projection of a contact carrier has connected footprint**: the carrier is connected in
the plaquette graph (`carrier_connected`), adjacent plaquettes have honeycomb-adjacent projected
triangles, and each plaquette projects to an adjacent pair (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedMarkTriangles_connected
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfacePerturbedMarkTriangles U hn M hM x :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  let w := interfacePhysicalContactWorld U hn M
  let H := (U.family.graph w).induce (U.family.carrier w x : Set (U.family.Plaquette w))
  have hH : H.Connected := U.family.carrier_connected w x
  have hU := carrierUnion_connected_of_edgeUnions H (honeycombTorus n Θ₁ Θ₂)
    (fun a : ↥(U.family.carrier w x : Set (U.family.Plaquette w)) =>
      (interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm a.1) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    hH (fun a => interfaceQuotientPlaquetteTriangles_connected _) (by
      intro a b hab
      obtain ⟨b₁, hb₁, b₂, hb₂, hadj⟩ := interfaceContactPlaquette_adj_lift U hn M a.1 b.1 hab
      obtain ⟨x₁, hx₁, y₁, hy₁, hxy⟩ := interfacePlaquetteAdj_cross b₁ b₂ hadj
      have ha := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM a.1 b₁ hb₁
      have hb := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM b.1 b₂ hb₂
      refine SimpleGraph.connected_induce_union
        (interfaceQuotientPlaquetteTriangles_connected _).preconnected
        (interfaceQuotientPlaquetteTriangles_connected _).preconnected
        (v := quotientHex (diagonalLattice n Θ₁ Θ₂) x₁)
        (w := quotientHex (diagonalLattice n Θ₁ Θ₂) y₁) ?_ ?_ ?_
      · rw [Finset.mem_coe, ha]
        exact quotientHex_mem_interfaceQuotientPlaquetteTriangles b₁ x₁ hx₁
      · rw [Finset.mem_coe, hb]
        exact quotientHex_mem_interfaceQuotientPlaquetteTriangles b₂ y₁ hy₁
      · exact (quotientHoneycomb_adj_iff _ _ _).mpr ⟨x₁, y₁, rfl, rfl, hxy⟩)
  have heq : (interfacePerturbedMarkTriangles U hn M hM x :
      Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      ⋃ a : ↥(U.family.carrier w x : Set (U.family.Plaquette w)),
        (interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm a.1) :
          Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    ext t
    simp only [interfacePerturbedMarkTriangles, Finset.mem_coe, Finset.mem_biUnion,
      Set.mem_iUnion, Subtype.exists, exists_prop]
    exact Iff.rfl
  rw [heq]
  exact hU

/-- A reference face of the closure pattern of a label has a quotient triangle in the projection of
the label's carrier (the closure relation of the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`], read in the physical quotient: the
projected carrier is the planar projection of a connected lift of the carrier, and the face and the
carrier share a planar triangle up to a diagonal period). -/
theorem interfaceClosureFace_meets_markTriangles
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (p : U.family.Plaquette (interfacePhysicalContactWorld U hn M))
    (hp : interfacePlaquetteMeetsProjectedCarrier U (interfacePhysicalContactWorld U hn M) p x) :
    ∃ t ∈ interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p),
      t ∈ interfacePerturbedMarkTriangles U hn M hM x := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have hS : U.sectorEquiv s = interfaceMatchingSectorOf n Θ₁ Θ₂ hn M :=
    U.sectorEquiv.apply_symm_apply _
  have hSn : (U.sectorEquiv s).n = n := congrArg InterfaceMatchingSector.n hS
  have hSΘ₁ : (U.sectorEquiv s).Θ₁ = Θ₁ := congrArg InterfaceMatchingSector.Θ₁ hS
  have hSΘ₂ : (U.sectorEquiv s).Θ₂ = Θ₂ := congrArg InterfaceMatchingSector.Θ₂ hS
  obtain ⟨q, hq, v, hv, d, hd⟩ := hp
  -- the face side
  have hq' : q ∈ projectedPlaquetteTriangles (InterfaceCylinderPlaquette.liftOne (U.sectorEquiv s)
      (U.auxiliaryPlaquetteEquiv s p)) := hq
  have hb₀ := InterfaceCylinderPlaquette.liftOne_mem_lift (U.sectorEquiv s)
    (U.auxiliaryPlaquetteEquiv s p)
  have hsymm₀ := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM p _ hb₀
  have hqt : quotientHex (diagonalLattice n Θ₁ Θ₂) q ∈
      interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p) := by
    rw [hsymm₀]
    exact quotientHex_mem_interfaceQuotientPlaquetteTriangles _ q hq'
  -- the carrier side
  obtain ⟨b, hb, hvb⟩ := hv
  obtain ⟨hbN, -⟩ := hb
  obtain ⟨p'', hp'', hp''eq⟩ := Finset.mem_map.mp hbN
  have hbl : b ∈ InterfaceCylinderPlaquette.lift (U.sectorEquiv s)
      (U.auxiliaryPlaquetteEquiv s p'') := by
    change b.2 = (U.auxiliaryPlaquetteEquiv s p'').1 ∧
      QuotientAddGroup.mk b.1 = (U.auxiliaryPlaquetteEquiv s p'').2
    have h := hp''eq
    change (U.auxiliaryPlaquetteEquiv s) p'' = (b.2, QuotientAddGroup.mk b.1) at h
    rw [h]
    exact ⟨rfl, rfl⟩
  have hsymm := interfacePhysicalPlaquetteEquiv_symm_of_lift U hn M hM p'' b hbl
  have hvt : quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈ interfacePerturbedMarkTriangles U hn M hM x := by
    unfold interfacePerturbedMarkTriangles
    refine Finset.mem_biUnion.mpr ⟨p'', hp'', ?_⟩
    rw [hsymm]
    exact quotientHex_mem_interfaceQuotientPlaquetteTriangles b v hvb
  -- the two triangles agree modulo the diagonal period
  have hL : diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ =
      diagonalLattice n Θ₁ Θ₂ := by
    rw [hSn, hSΘ₁, hSΘ₂]
  have hd2 : (d : HexCoord) ∈ diagonalLattice n Θ₁ Θ₂ :=
    (congrArg (fun L : AddSubgroup HexCoord => (d : HexCoord) ∈ L) hL).mp d.2
  have hqv : quotientHex (diagonalLattice n Θ₁ Θ₂) q = quotientHex (diagonalLattice n Θ₁ Θ₂) v := by
    rw [← hd]
    apply (quotientHex_eq_iff _ _ _).mpr
    refine ⟨?_, rfl⟩
    have : (q.1 - (translateHex (d : HexCoord) q).1) = -(d : HexCoord) := by
      simp [translateHex]
    rw [this]
    exact neg_mem hd2
  exact ⟨_, hqt, hqv ▸ hvt⟩

/-- The footprint `mfoot` of a contact label (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the triangles of its projected
carrier together with the triangles of the faces of its closure pattern in the reference interface
`φ`. -/
def interfaceMarkFootprint (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  interfacePerturbedMarkTriangles U hn M hM x ∪
    (interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
      (interfacePhysicalContactFaces U hn M hM φ) x).biUnion fun p =>
        interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1)

theorem interfacePerturbedMarkTriangles_subset_markFootprint (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    interfacePerturbedMarkTriangles U hn M hM x ⊆ interfaceMarkFootprint U hn M hM φ x :=
  Finset.subset_union_left

/-- **Field `forbidden_mark`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): a label not retained in the
window `T` (the tiling closure of its projection leaves `T`) has a footprint triangle outside `T`. -/
theorem interfaceMarkFootprint_forbidden (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (T : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (x : U.family.Label (interfacePhysicalContactWorld U hn M))
    (hx : ¬ interfacePerturbedRetainClosedContactInWindow U hn M hM φ T x) :
    ∃ y ∈ interfaceMarkFootprint U hn M hM φ x, y ∉ T := by
  unfold interfacePerturbedRetainClosedContactInWindow at hx
  push Not at hx
  obtain ⟨p, hp, hnot⟩ := hx
  obtain ⟨y, hy, hyT⟩ := Finset.not_subset.mp hnot
  exact ⟨y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hy⟩), hyT⟩

/-- **Field `conn_mark`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]): the footprint of a contact label is connected:
the projected carrier is connected, and every closure face meets it. -/
theorem interfaceMarkFootprint_connected (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceMarkFootprint U hn M hM φ x :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  have hmark := interfacePerturbedMarkTriangles_connected U hn M hM x
  obtain ⟨u, hu⟩ := hmark.nonempty
  have hsub := Finset.coe_subset.mpr
    (interfacePerturbedMarkTriangles_subset_markFootprint U hn M hM φ x)
  apply SimpleGraph.induce_connected_of_patches u (hsub hu)
  intro v hv
  have hv' := Finset.mem_coe.mp hv
  unfold interfaceMarkFootprint at hv'
  rcases Finset.mem_union.mp hv' with hvm | hvc
  · exact ⟨_, hsub, hu, hvm, hmark.preconnected ⟨u, hu⟩ ⟨v, hvm⟩⟩
  · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp hvc
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨t, htp, htm⟩ := interfaceClosureFace_meets_markTriangles U hn M hM x p.1 hp'
    have hconn := SimpleGraph.induce_union_connected hmark.preconnected
      (interfaceQuotientPlaquetteTriangles_connected
        ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1)).preconnected
      ⟨t, htm, htp⟩
    refine ⟨_, ?_, Or.inl hu, Or.inr hvp, hconn.preconnected _ _⟩
    intro y hy
    rcases hy with hy | hy
    · exact hsub hy
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hy⟩))

/-- **Size of the mark footprint** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "a mark footprint ... has at most `C₁ m_X` tiles", with
`C₁ = 6C₀`): the closure faces inject into the triangles of the projected carrier (distinct
reference faces have disjoint triangle pairs), and each closure face contributes two triangles. -/
theorem interfaceMarkFootprint_card_le (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (x : U.family.Label (interfacePhysicalContactWorld U hn M)) :
    (interfaceMarkFootprint U hn M hM φ x).card ≤
      6 * C₀ * U.family.mass (interfacePhysicalContactWorld U hn M) x := by
  unfold interfaceMarkFootprint
  have h1 := interfacePerturbedMarkTriangles_card_le U hn M hM x
  have h2 : (interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
      (interfacePhysicalContactFaces U hn M hM φ) x).card ≤
      (interfacePerturbedMarkTriangles U hn M hM x).card := by
    refine Finset.card_le_card_of_forall_subsingleton
      (fun (p : {p // p ∈ interfacePhysicalContactFaces U hn M hM φ})
        (t : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =>
          t ∈ interfaceQuotientPlaquetteTriangles
            ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1)) ?_ ?_
    · intro p hp
      obtain ⟨t, htp, htm⟩ := interfaceClosureFace_meets_markTriangles U hn M hM x p.1
        (Finset.mem_filter.mp hp).2
      exact ⟨t, htm, htp⟩
    · intro t _ p hp p' hp'
      have hface : ∀ r : {p // p ∈ interfacePhysicalContactFaces U hn M hM φ},
          ∃ q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1,
            interfacePhysicalPlaquetteEquiv U hn M hM q.1 = r.1 := by
        intro r
        have := r.2
        rw [← Finset.mem_coe, coe_interfacePhysicalContactFaces] at this
        exact this
      obtain ⟨q, hq, hqp⟩ := hface p
      obtain ⟨q', hq', hqp'⟩ := hface p'
      have e1 : (interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1 = q.1 := by
        rw [← hqp]; simp
      have e2 : (interfacePhysicalPlaquetteEquiv U hn M hM).symm p'.1 = q'.1 := by
        rw [← hqp']; simp
      have ht1 : t ∈ interfaceQuotientPlaquetteTriangles q.1 := by rw [← e1]; exact hp.2
      have ht2 : t ∈ interfaceQuotientPlaquetteTriangles q'.1 := by rw [← e2]; exact hp'.2
      by_cases hqq : q = q'
      · exact Subtype.ext (by rw [← hqp, ← hqp', hqq])
      · exact (Finset.disjoint_left.mp
          (interfaceReferenceFaces_triangles_disjoint hφ hq hq' hqq) ht1 ht2).elim
  have h3 : ((interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
      (interfacePhysicalContactFaces U hn M hM φ) x).biUnion fun p =>
        interfaceQuotientPlaquetteTriangles
          ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p.1)).card ≤
      2 * (interfaceContactClosurePattern U (interfacePhysicalContactWorld U hn M)
        (interfacePhysicalContactFaces U hn M hM φ) x).card := by
    refine Finset.card_biUnion_le.trans ?_
    simp [interfaceQuotientPlaquetteTriangles_card, Nat.mul_comm]
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * C₀ * U.family.mass (interfacePhysicalContactWorld U hn M) x + 2 * (2 * C₀ *
        U.family.mass (interfacePhysicalContactWorld U hn M) x) := by omega
    _ = _ := by ring

end Marks

end
end TiltedIsing.Impl.Interface

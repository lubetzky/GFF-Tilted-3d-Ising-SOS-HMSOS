-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompletion
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds

/-! # Auxiliary sectors of arbitrary perfect matchings on an interface RG torus -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal

noncomputable section

local instance interfaceRgAuxiliaryTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance interfaceRgAuxiliaryVertexFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

private theorem interfaceRg_incidentEdge_exists {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
    ∃ e ∈ M.1, v ∈ rgTorusEdgeOrbitSupport e :=
  Finset.mem_biUnion.mp (M.2.2 v)

private def interfaceRgIncidentEdge {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) : RGTorusEdgeOrbit T :=
  Classical.choose (interfaceRg_incidentEdge_exists M v)

private theorem interfaceRgIncidentEdge_eq {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) {v : QuotientHexVertex (rgPeriodLattice T.basis)}
    {e : RGTorusEdgeOrbit T} (he : e ∈ M.1) (hv : v ∈ rgTorusEdgeOrbitSupport e) :
    interfaceRgIncidentEdge M v = e := by
  have hs := Classical.choose_spec (interfaceRg_incidentEdge_exists M v)
  by_contra hne
  exact Finset.disjoint_left.mp (M.2.1 _ hs.1 _ he hne) hs.2 hv

private theorem interfaceRg_neighbor_mem_edge {T : RGTorusShape}
    {v : QuotientHexVertex (rgPeriodLattice T.basis)} {e : RGTorusEdgeOrbit T}
    (hv : v ∈ rgTorusEdgeOrbitSupport e) :
    quotientNeighbor (rgPeriodLattice T.basis) v e.2 ∈ rgTorusEdgeOrbitSupport e := by
  have h : v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
    simpa [rgTorusEdgeOrbitSupport] using hv
  rcases h with rfl | rfl
  · simp [rgTorusEdgeOrbitSupport, rgTorusEdgeWhiteEndpoint]
  · have he := quotientNeighbor_involutive (rgPeriodLattice T.basis) e.2 e.1.1
    change quotientNeighbor _ (rgTorusEdgeWhiteEndpoint e) e.2 = e.1.1 at he
    rw [he]
    simp [rgTorusEdgeOrbitSupport]

private def interfaceRgMatchingOnQuotient {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : HoneycombTorusMatching (rgPeriodLattice T.basis) where
  mate v := quotientNeighbor (rgPeriodLattice T.basis) v (interfaceRgIncidentEdge M v).2
  adjacent v := ⟨(interfaceRgIncidentEdge M v).2, rfl⟩
  involutive v := by
    let e := interfaceRgIncidentEdge M v
    have hs : e ∈ M.1 ∧ v ∈ rgTorusEdgeOrbitSupport e :=
      Classical.choose_spec (interfaceRg_incidentEdge_exists M v)
    have h := interfaceRgIncidentEdge_eq M hs.1 (interfaceRg_neighbor_mem_edge hs.2)
    change quotientNeighbor _ (quotientNeighbor _ v e.2)
      (interfaceRgIncidentEdge M (quotientNeighbor _ v e.2)).2 = v
    rw [h]
    exact quotientNeighbor_involutive _ e.2 v

/-- Decode the orientation-labelled edge orbits into a perfect matching in the physical
diagonal coordinates. This takes arbitrary RG perfect matchings, including auxiliary sectors. -/
def interfaceRgDecodeMatching (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) :=
  let f := rgQuotientVertexEquiv hL
  let D := interfaceRgMatchingOnQuotient M
  { mate := fun v => f (D.mate (f.symm v))
    adjacent := fun v => by
      obtain ⟨i, h⟩ := D.adjacent (f.symm v)
      refine ⟨i, ?_⟩
      rw [h, rgQuotientVertexEquiv_neighbor]
      simp [f]
    involutive := fun v => by
      change f (D.mate (f.symm (f (D.mate (f.symm v))))) = v
      rw [Equiv.symm_apply_apply, D.involutive (f.symm v), Equiv.apply_symm_apply] }

/-- The decoded matching has exactly the original edge orbits as its tile codes. -/
theorem interfaceRgDecodeMatching_tiles (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) :
    hmsosRgPattern T n Θ₁ Θ₂ hL M.1 =
      canonicalMatchingTiles (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M) := by
  let f := rgQuotientVertexEquiv hL
  let D := interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M
  have hmate (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      D.mate (f v) = f ((interfaceRgMatchingOnQuotient M).mate v) := by
    change f ((interfaceRgMatchingOnQuotient M).mate (f.symm (f v))) = _
    rw [Equiv.symm_apply_apply]
  have horient (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      D.orientation (f v) = (interfaceRgIncidentEdge M v).2 := by
    apply quotientNeighbor_injective_positive n Θ₁ Θ₂ (f v)
    rw [← D.orientation_spec, hmate, ← rgQuotientVertexEquiv_neighbor]
    rfl
  have htile (e : RGTorusEdgeOrbit T) : hmsosRgTile T n Θ₁ Θ₂ hL e = (f e.1.1, e.2) := rfl
  ext p
  constructor
  · intro hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    rw [htile]
    unfold canonicalMatchingTiles
    refine Finset.mem_image.mpr ⟨f e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp [f, rgQuotientVertexEquiv_color, e.1.2]
    · rw [horient, interfaceRgIncidentEdge_eq M he (by simp [rgTorusEdgeOrbitSupport])]
  · intro hp
    obtain ⟨hv, hr⟩ := canonicalMatchingTiles_spec D p hp
    let v := f.symm p.1
    let e := interfaceRgIncidentEdge M v
    have hs : e ∈ M.1 ∧ v ∈ rgTorusEdgeOrbitSupport e :=
      Classical.choose_spec (interfaceRg_incidentEdge_exists M v)
    have hv' : v.2 = true := by
      rw [← rgQuotientVertexEquiv_color hL v]
      simpa [f, v] using hv
    have hblack : v = e.1.1 := by
      have h : v = e.1.1 ∨ v = rgTorusEdgeWhiteEndpoint e := by
        simpa [rgTorusEdgeOrbitSupport] using hs.2
      rcases h with h | h
      · exact h
      · have hc := congrArg Prod.snd h
        simp [hv', rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2] at hc
    refine Finset.mem_image.mpr ⟨e, hs.1, ?_⟩
    rw [htile, ← hblack, ← horient]
    have hf : f v = p.1 := f.apply_symm_apply _
    exact Prod.ext hf ((congrArg D.orientation hf).trans hr.symm)

/-- Encoding the decoded matching recovers the actual RG edge-orbit matching. -/
theorem interfaceRgMatchingEdges_decode (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) :
    interfaceRgMatchingEdges T n Θ₁ Θ₂ hL (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M) =
      M.1 := by
  apply hmsosRgPattern_injective T n Θ₁ Θ₂ hL
  exact (interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL _).trans
    (interfaceRgDecodeMatching_tiles T n Θ₁ Θ₂ hL M).symm

/-- On every perfect RG matching the completion reindexes to the pattern polynomial
of its decoded auxiliary matching. -/
theorem interfaceRgTorusCompletion_eq_decoded (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) (c : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ) :
    rgTorusPatternCompletion (fun P => c (hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) M.1 =
      ∑ F ∈ canonicalCompletionCollections (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M),
        ∏ P ∈ F, c P := by
  exact interfaceRgTorusCompletion_eq_canonical_of_containment T n Θ₁ Θ₂ hL _ M.1
    (interfaceRgTorusPattern_containment_of_matching_image T n Θ₁ Θ₂ hL _ M.1
      (interfaceRgDecodeMatching_tiles T n Θ₁ Θ₂ hL M)) c

/-- Read the auxiliary primitive weight for an arbitrary RG edge-orbit matching. -/
@[expose] def interfaceRgAuxiliaryPrimitiveWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (t : ℝ) (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (M : RGTorusPerfectEdgeMatching T) : ℝ≥0∞ :=
  interfacePerturbedPositivePrimitiveCompletion U
    (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn
      (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M))) t

/-- The primitive weight is positive and finite for every RG perfect matching in the
large-temperature regime of the auxiliary history bound. -/
theorem interfaceRgAuxiliaryPrimitiveWeight_pos_finite {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (M : RGTorusPerfectEdgeMatching T),
      0 < interfaceRgAuxiliaryPrimitiveWeight U t T n Θ₁ Θ₂ hn hL M ∧
        interfaceRgAuxiliaryPrimitiveWeight U t T n Θ₁ Θ₂ hn hL M < ⊤ := by
  obtain ⟨C, c, t₀, _, _, hb⟩ := interfaceAuxiliaryPrimitive_bounds U
  refine ⟨t₀, fun t ht T n Θ₁ Θ₂ hn hL M => ?_⟩
  obtain ⟨hlo, hhi⟩ := hb t ht (U.sectorEquiv.symm
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn (interfaceRgDecodeMatching T n Θ₁ Θ₂ hL M)))
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hlo, hhi.trans_lt ENNReal.ofReal_lt_top⟩

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarLongSlotEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRowAnchor
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowWindows
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles

/-! # Exact planar tiles of each retained row -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem sheetVertex_injOn {Λ : AddSubgroup HexCoord} (P : TorusPartialMatching Λ)
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥) :
    Set.InjOn (quotientHex Λ) (P.liftComponent root) := by
  intro u hu v hv h
  obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff Λ u v).mp h
  let d := u.1 - v.1
  have he : translateHex d v = u := Prod.ext (by change v.1 + (u.1 - v.1) = u.1; abel) hcolor.symm
  have hs := mem_componentStabilizer_of_meet P root hd hv (he.symm ▸ hu)
  rw [ht, AddSubgroup.mem_bot] at hs
  have hz : d = 0 := congrArg Subtype.val hs
  simpa only [hz, translateHex_zero'] using he.symm

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S) (InterfaceMatchingSector.Θ₂ S)
local notation "G" => auxiliaryPeriodMap S
local notation "ρ" => auxiliaryReference S
local notation "Ref" => interfacePerturbedContactFaces U s ρ
local notation "code" => projectPeriodicTile (InterfaceMatchingSector.n S) (InterfaceMatchingSector.Θ₁ S) (InterfaceMatchingSector.Θ₂ S)

private theorem contactTile_eq_faceTile
    {q : CylOrientedFace G} (hq : q ∈ cylOrientedFace G '' orientedReferenceFaces ρ)
    (f : OrientedReferenceFace) (hf : cylOrientedFace G f = q)
    (p : ↥Ref) (hp : p.val = auxiliaryOldIncidenceContact U s q) :
    auxiliaryContactReferenceTile U s p = code (plaquetteEdge f.1.1 f.1.2) := by
  obtain ⟨w, hw, he⟩ := hq
  have hor := (orientedReferenceFace_positive_of_monotone _ (auxiliaryReference_isMonotone S) w hw).2
  have hr := auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hor p (by
    rw [hp, ← he]
    exact Equiv.apply_symm_apply _ _)
  exact hr.trans (liftFirst_tile_of_orbit_eq w f (he.trans hf.symm))

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- A complete row lifted to the embedded sheet enumerates exactly the
-- planar tiles of the corresponding retained occurrence. Equality of
-- quotient tile codes implies equality of the tiles on that sheet.
theorem auxiliaryLiftFirst_rowTiles_eq_planarRetainedFaces
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (j : AuxiliaryLiftFirstLongSlots U s t g L)
    (J : StraightRow) (k : Fin J.length ↪ ↥Ref)
    (hJ : AuxiliaryLiftFirstRowReadsSlot U s t g L j J k)
    (hrow : ∀ e ∈ J.tiles, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root)
    (D : Set OrientedReferenceFace)
    (hD : cylOrientedFace G '' D =
      auxiliaryLiftFirstRetainedSlot j.1.val.val j.2.1 j.2.2.val)
    (hSheet : ∀ f ∈ D, IsWBond (P.liftComponent root) f.1) :
    (J.tiles : Set _) = (fun f : OrientedReferenceFace => plaquetteEdge f.1.1 f.1.2) '' D := by
  let E (f : OrientedReferenceFace) := plaquetteEdge f.1.1 f.1.2
  let V := auxiliaryLiftFirstRetainedSlot j.1.val.val j.2.1 j.2.2.val
  change cylOrientedFace G '' D = V at hD
  have uniq (a : Fin J.length) (f : OrientedReferenceFace) (hf : f ∈ D)
      (he : code (J.tile a.val) = code (E f)) : J.tile a.val = E f := by
    have htile : J.tile a.val ∈ J.tiles :=
      Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr a.isLt, rfl⟩
    have hfW : (E f).1 ∈ P.liftComponent root := hSheet f hf _
      ((mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl))
    have hgW : (E f).2 ∈ P.liftComponent root := hSheet f hf _
      ((mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inr rfl))
    let π := quotientHex Λ
    have hblack (k : ℕ) : (J.tile k).1.2 = true := rfl
    have hwhite (k : ℕ) : (J.tile k).2.2 = false := rfl
    have hblack' : (E f).1.2 = true := by
      rcases f with ⟨⟨c, i⟩, b⟩
      fin_cases i <;> rfl
    have hb : (J.tile a.val).1 = (E f).1 :=
      sheetVertex_injOn P root ht (hrow _ htile).1 hfW (by
        have hc := congrArg Prod.fst he
        simpa only [projectPeriodicTile, hblack, hblack', ite_true] using hc)
    have hw : π (J.tile a.val).2 ∈ periodicTileEdge _ _ _ (code (E f)) := by
      rw [← he, periodicTileEdge_project _ _ _ _ (J.tile_adj a.val).1]
      exact Sym2.mem_iff.mpr (Or.inr rfl)
    rw [periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj f.1.1 f.1.2)] at hw
    have he' : π (J.tile a.val).2 = π (E f).1 ∨ π (J.tile a.val).2 = π (E f).2 := by
      simpa only [Sym2.map_mk, Sym2.mem_iff] using hw
    refine Prod.ext hb (sheetVertex_injOn P root ht (hrow _ htile).2 hgW ?_)
    exact he'.resolve_left (fun h => by
      have hc := ((quotientHex_eq_iff Λ _ _).mp h).2
      rw [hwhite, hblack'] at hc
      cases hc)
  ext e
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    let i : Fin J.length := ⟨a, Finset.mem_range.mp ha⟩
    have reach : (k i).val ∈ auxiliaryOldIncidenceContact U s '' V := by
      rw [hJ.2.1]
      exact Set.mem_range_self i
    obtain ⟨q, hq, hp⟩ := reach
    obtain ⟨f, hf, hF⟩ := hD.symm ▸ hq
    have hc := contactTile_eq_faceTile U s hq.1.2 f hF (k i) hp.symm
    exact ⟨f, hf, (uniq i f hf ((hJ.2.2 i).symm.trans hc)).symm⟩
  · rintro ⟨f, hf, rfl⟩
    have hq : cylOrientedFace G f ∈ V := hD ▸ Set.mem_image_of_mem _ hf
    have reach : auxiliaryOldIncidenceContact U s (cylOrientedFace G f) ∈ Set.range (fun i => (k i).val) := by
      rw [← hJ.2.1]
      exact Set.mem_image_of_mem _ hq
    obtain ⟨i, hi⟩ := reach
    have hc := contactTile_eq_faceTile U s hq.1.2 f rfl (k i) hi
    exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt,
      uniq i f hf ((hJ.2.2 i).symm.trans hc)⟩

end
end TiltedIsing.Impl.RG

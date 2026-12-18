-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumPlanarDensity
import Mathlib.Tactic

/-! # Rooting a lifted ultraviolet footprint at one input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Independent input translations move each input's cells before taking
the union that apportions the vacuum weight (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuumCells_independentTranslation
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput) (Z : Fin (m + 1) → HexCoord) :
    witnessFirstStepPlanarVacuumCells ⟨m, fun i => firstBulkInputTranslation (Z i) (p i)⟩ =
      Finset.univ.biUnion (fun i =>
        ((rgPlanarPatternSupportFinset (p i).1).image Prod.fst).image (fun v => v + Z i)) := by
  have hshift (i : Fin (m + 1)) :
      rgPlanarPatternSupportFinset (firstBulkInputTranslation (Z i) (p i)).1 =
        (rgPlanarPatternSupportFinset (p i).1).image (translateHex (Z i)) :=
    firstBulkPlanarSupport_translate (p i).1 (firstBulkTranslatePattern (Z i) (p i).1) (Z i)
      (firstBulkTranslatePattern_set (Z i) (p i).1)
  unfold witnessFirstStepPlanarVacuumCells
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro i _
  rw [hshift, Finset.image_image, Finset.image_image]
  rfl

/-- For an embedded lifted footprint, a root in the union must lie in
every lifted input whose projection contains the root. Thus the embedded
part of the planar fibre can use the same one-input root condition as
the history winding estimate (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def lastMode_movingVacuumEmbeddedRootedLiftEquiv
    {m : ℕ} (T : RGTorusShape) (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (root : Fin (m + 1)) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let cells (i : Fin (m + 1)) := (rgPlanarPatternSupportFinset (p i).1).image Prod.fst
    q x ∈ (cells root).image q →
    let lifted (Z : Fin (m + 1) → Γ) :=
      witnessFirstStepPlanarVacuumCells ⟨m, fun i => firstBulkInputTranslation (Z i).val (p i)⟩
    let rooted (Z : Fin (m + 1) → Γ) := x ∈ (cells root).image (fun v => v + (Z root).val)
    {Z : Fin (m + 1) → Γ // x ∈ lifted Z ∧ Set.InjOn q (lifted Z : Set HexCoord)} ≃
      {Z : {Z : Fin (m + 1) → Γ // rooted Z} //
        Set.InjOn q (lifted Z.val : Set HexCoord)} := by
  intro Γ q cells hx lifted rooted
  have hcells (Z : Fin (m + 1) → Γ) :
      lifted Z = Finset.univ.biUnion (fun i => (cells i).image (fun v => v + (Z i).val)) :=
    lastMode_movingVacuumCells_independentTranslation p (fun i => (Z i).val)
  have hsubset (Z : Fin (m + 1) → Γ) :
      (cells root).image (fun v => v + (Z root).val) ⊆ lifted Z := by
    rw [hcells]
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _, hu⟩
  have hroot (Z : Fin (m + 1) → Γ) (hmem : x ∈ lifted Z)
      (hinj : Set.InjOn q (lifted Z : Set HexCoord)) : rooted Z := by
    obtain ⟨v, hv, hq⟩ := Finset.mem_image.mp hx
    have hz : v + (Z root).val ∈ (cells root).image (fun u => u + (Z root).val) :=
      Finset.mem_image.mpr ⟨v, hv, rfl⟩
    have hzero : q (Z root).val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (Z root).property
    have heq : q (v + (Z root).val) = q x := by rw [map_add, hzero, add_zero, hq]
    have hsame := hinj (hsubset Z hz) hmem heq
    change x ∈ (cells root).image (fun u => u + (Z root).val)
    rwa [← hsame]
  exact
    { toFun := fun Z => ⟨⟨Z.val, hroot Z.val Z.property.1 Z.property.2⟩, Z.property.2⟩
      invFun := fun Z => ⟨Z.val.val, hsubset Z.val.val Z.val.property, Z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end TiltedIsing.Impl.Transfer

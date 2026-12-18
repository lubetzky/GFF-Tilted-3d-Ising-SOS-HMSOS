-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # Pinning a source-free ultraviolet root on the embedded planar fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- For any input whose reference footprint projects onto the torus
root, there is exactly one period shift taking the reference root
cell to the prescribed planar root. On every embedded lift the full
footprint contains the planar root precisely when that input has this
shift. Choosing one such input therefore preserves multiplicity even
when several inputs contain the root. -/
theorem physicalT3_nativeUVEmbeddedRoot_iff_pin
    {k : ℕ} (T : RGTorusShape) (p : Fin (k + 1) → FirstTreeCanonicalInput)
    (root : Fin (k + 1)) (x : HexCoord) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
    Set.InjOn q (cells : Set HexCoord) →
    q x ∈ cells.image q →
    ∃ t : Γ,
      (∀ d : Γ, x ∈ cells.image (fun v => v + d.val) ↔ d = t) ∧
      ∀ Z : Fin (k + 1) → Γ,
        let footprint := witnessFirstStepPlanarVacuumCells
          ⟨k, fun v => firstBulkInputTranslation (Z v).val (p v)⟩
        Set.InjOn q (footprint : Set HexCoord) →
        (x ∈ footprint ↔ Z root = t) := by
  intro Γ q cells hinj hx
  obtain ⟨u, hu, hProj⟩ := Finset.mem_image.mp hx
  let t : Γ := ⟨x - u, (QuotientAddGroup.eq_zero_iff _).mp (by
    change q (x - u) = 0
    rw [map_sub, hProj, sub_self])⟩
  have ht (d : Γ) : x ∈ cells.image (fun v => v + d.val) ↔ d = t := by
    constructor
    · intro hm
      obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hm
      have hz : q d.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr d.property
      have hqu : q v = q u := by
        rw [hProj, ← hEq, map_add, hz, add_zero]
      have hvu := hinj hv hu hqu
      rw [hvu] at hEq
      apply Subtype.ext
      change d.val = x - u
      rw [← hEq]
      abel
    · rintro rfl
      exact Finset.mem_image.mpr ⟨u, hu, by
        change u + (x - u) = x
        abel⟩
  refine ⟨t, ht, ?_⟩
  intro Z footprint hembed
  have hsubset : cells.image (fun v => v + (Z root).val) ⊆ footprint := by
    rw [show footprint = _ from lastMode_movingVacuumCells_independentTranslation p
      (fun v => (Z v).val)]
    intro y hy
    exact Finset.mem_biUnion.mpr ⟨root, Finset.mem_univ _, hy⟩
  constructor
  · intro hmem
    let y := u + (Z root).val
    have hy : y ∈ cells.image (fun v => v + (Z root).val) :=
      Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hqy : q y = q x := by
      have hz : q (Z root).val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (Z root).property
      simp only [y, map_add, hz, add_zero, hProj]
    have heq := hembed (hsubset hy) hmem hqy
    exact (ht (Z root)).mp (heq ▸ hy)
  · intro hz
    exact hsubset ((ht (Z root)).mpr hz)

/-- A rooted projected vacuum tuple determines a common pin for its
embedded planar fibre. On that fibre the full planar footprint has
the original torus cardinality, so each contraction uses the same
root divisor, even for interacting supports that overlap. -/
theorem physicalT3_nativeUVRootPin_and_weight_of_project
    {k : ℕ} (T : RGTorusShape) (p : Fin (k + 1) → FirstTreeCanonicalInput)
    (x : HexCoord)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hchart : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (p v).1) : Set HexCoord)) :
    let Γ := rgPeriodLattice T.basis
    let q := QuotientAddGroup.mk' Γ
    let footprint := witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T ⟨k, p⟩ hi)
    q x ∈ footprint →
    ∃ (root : Fin (k+1)) (t : Γ), ∀ Z : Fin (k+1) → Γ,
      let lifted := witnessFirstStepPlanarVacuumCells
        ⟨k, fun v => firstBulkInputTranslation (Z v).val (p v)⟩
      Set.InjOn q (lifted : Set HexCoord) →
      (x ∈ lifted ↔ Z root = t) ∧ lifted.card = footprint.card := by
  intro Γ q footprint hx
  have hProjection : footprint = (witnessFirstStepPlanarVacuumCells ⟨k, p⟩).image q :=
    witnessFirstStepVacuumCells_project T ⟨k, p⟩ hi
  have hx' := hProjection ▸ hx
  obtain ⟨u, hu, hqu⟩ := Finset.mem_image.mp hx'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨root, _, hv⟩ := Finset.mem_biUnion.mp hv
  let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
  have hroot : q x ∈ cells.image q :=
    Finset.mem_image.mpr ⟨v.1, Finset.mem_image_of_mem _ hv, hqu⟩
  have hinj : Set.InjOn q (cells : Set HexCoord) := by
    apply (hchart root).mono
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    exact Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩
  obtain ⟨t, _, hPin⟩ := physicalT3_nativeUVEmbeddedRoot_iff_pin T p root x hinj hroot
  refine ⟨root, t, ?_⟩
  intro Z lifted hembed
  refine ⟨hPin Z hembed, ?_⟩
  let shifted : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
    ⟨k, fun v => firstBulkInputTranslation (Z v).val (p v)⟩
  have hsi (v : Fin (k+1)) : Set.InjOn (quotientHex Γ)
      (rgPlanarPatternSupportFinset (shifted.2 v).1 : Set HexVertex) :=
    lastModeUVTranslateInput_injOn T (Z v) (.inl (p v).1) (hi v)
  have hproject : torusFirstStepCanonicalTupleProject T shifted hsi =
      torusFirstStepCanonicalTupleProject T ⟨k, p⟩ hi := by
    unfold torusFirstStepCanonicalTupleProject
    congr 1
    funext v
    have h := lastModeUVTranslateInput_project T (Z v) (.inl (p v).1) (hi v)
    exact congrArg Sum.inl (Sum.inl.inj h)
  have himage := witnessFirstStepVacuumCells_project T shifted hsi
  rw [hproject] at himage
  change witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T ⟨k, p⟩ hi) =
    lifted.image q at himage
  rw [show footprint = lifted.image q from himage, Finset.card_image_of_injOn hembed]

end TiltedIsing.Impl.RG.Packet3

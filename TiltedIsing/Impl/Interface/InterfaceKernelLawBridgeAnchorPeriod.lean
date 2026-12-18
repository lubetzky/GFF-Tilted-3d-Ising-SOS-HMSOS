-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSwapColumn
public import TiltedIsing.Impl.Interface.InterfacePlanarLift
import TiltedIsing.Impl.Interface.InterfaceAtomCover
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationRigidity

/-! # Column anchors under physical periods

The third-stage observation uses the reference-face anchor of each support
column (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- A graph reference's column anchor translates by the diagonal projection
of a physical period. -/
theorem interfaceColumnAnchorSite_physicalPeriod
    {n a b : ℕ+} (ref : Cube → Bool) (hg : IsGraphConfiguration ref)
    (q : ℤ × ℤ) (hp : ∀ c, ref (c + physicalPeriods n a b q) = ref c)
    (v : ℤ × ℤ) :
    interfaceColumnAnchorSite (TiltedIsing.columnHeight ref)
        (v.1 + (physicalPeriods n a b q).1, v.2 + (physicalPeriods n a b q).2.1) =
      interfaceColumnAnchorSite (TiltedIsing.columnHeight ref) v +
        diagonalPeriods n a b q := by
  let t := physicalPeriods n a b q
  let w : ℤ × ℤ := (v.1 + t.1, v.2 + t.2.1)
  have hc (z : ℤ) : decide (z + t.2.2 < TiltedIsing.columnHeight ref w) =
      decide (z < TiltedIsing.columnHeight ref v) := by
    rw [← hg w, ← hg v]
    exact hp (v.1, v.2, z)
  have hh : TiltedIsing.columnHeight ref w = TiltedIsing.columnHeight ref v + t.2.2 := by
    have h₀ := hc (TiltedIsing.columnHeight ref v)
    have h₁ := hc (TiltedIsing.columnHeight ref v - 1)
    have hle : TiltedIsing.columnHeight ref w ≤ TiltedIsing.columnHeight ref v + t.2.2 := by
      by_contra h
      have ht : decide (TiltedIsing.columnHeight ref v + t.2.2 <
          TiltedIsing.columnHeight ref w) = true := decide_eq_true (by omega)
      rw [h₀] at ht
      simp at ht
    have hge : TiltedIsing.columnHeight ref v + t.2.2 ≤ TiltedIsing.columnHeight ref w := by
      have ht : decide (TiltedIsing.columnHeight ref v - 1 + t.2.2 <
          TiltedIsing.columnHeight ref w) = true := by simpa using h₁
      have := of_decide_eq_true ht
      omega
    omega
  change interfaceColumnAnchorSite (TiltedIsing.columnHeight ref) w = _
  rw [show diagonalPeriods n a b q = diagProj t from rfl]
  simp only [interfaceColumnAnchorSite, hh, w, diagProj]
  apply Prod.ext <;> dsimp <;> ring

/-- The encoder's anchor membership is invariant when the column and base
site are translated by the same physical period. -/
theorem interfaceColumnAnchorSite_mem_component_physicalPeriod
    {n a b : ℕ+} (ref : Cube → Bool) (hg : IsGraphConfiguration ref)
    (q : ℤ × ℤ) (hp : ∀ c, ref (c + physicalPeriods n a b q) = ref c)
    (S : Set (QuotientHexVertex (diagonalLattice n a b))) (x v : ℤ × ℤ) :
    blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight ref)
        (v.1 + (physicalPeriods n a b q).1, v.2 + (physicalPeriods n a b q).2.1)) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex (x + diagonalPeriods n a b q)) ↔
    blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight ref) v) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x) := by
  rw [interfaceColumnAnchorSite_physicalPeriod ref hg q hp v,
    blackVertex_add_eq_translateHex, blackVertex_add_eq_translateHex,
    planarComponent_translate S (show diagonalPeriods n a b q ∈ diagonalLattice n a b from ⟨q, rfl⟩)]
  exact (interfaceTranslateHex_injective (diagonalPeriods n a b q)).mem_set_image

/-- For an actual periodic monotone reference and vertical defect, a physical
period preserves the support, anchor condition, and reference-relative column
record together. -/
theorem interfaceGroupThirdStageColumn_period_data
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    {ψ : Cube → Bool} (d : AxisTorusDefect n a b 2 ψ)
    (S : Set (QuotientHexVertex (diagonalLattice n a b))) (x v q : ℤ × ℤ)
    (hne : (referenceOccupiedParams φ.1 x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams φ.1 x)) :
    let t := physicalPeriods n a b q
    let v' := (v.1 + t.1, v.2 + t.2.1)
    let x' := x + diagonalPeriods n a b q
    (v' ∈ axisSupportLift 2 d.support ↔ v ∈ axisSupportLift 2 d.support) ∧
    (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v') ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x') ↔
     blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x)) ∧
    (v' - ((referenceCube φ.1 x').1, (referenceCube φ.1 x').2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v'.1, v'.2, k))
        (referenceCube φ.1 x').2.2) =
    (v - ((referenceCube φ.1 x).1, (referenceCube φ.1 x).2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
        (referenceCube φ.1 x).2.2) := by
  have hp : ∀ c, φ.1 (c + physicalPeriods n a b q) = φ.1 c :=
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) q
  dsimp only
  refine ⟨?_, interfaceColumnAnchorSite_mem_component_physicalPeriod φ.1
    (referenceGraph φ hφ) q hp S x v, ?_⟩
  · simpa [axisPlanePoint] using
      (axisSupportLift_add_physicalPeriod 2 d.support (v.1, v.2, 0) q)
  · exact interfaceGroupThirdStageColumn_relative_physicalPeriod d φ.1 x v q hp hne hbdd

/-- Every diagonal fibre of an actual reference has a highest occupied cube. -/
theorem interfaceReferenceOccupiedParams_bounds
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (x : ℤ × ℤ) : (referenceOccupiedParams φ.1 x).Nonempty ∧
      BddAbove (referenceOccupiedParams φ.1 x) := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ :=
    hmsosPlanarReference_diagonalEnds (planarHistory_reference φ hφ) x
  constructor
  · refine ⟨lo - 1, ?_⟩
    simpa [referenceOccupiedParams, diagonalFibrePoint, diagonalSurfaceFiber,
      matchingCube, planarHistory_reference] using hlo (lo - 1) (by omega)
  · refine ⟨hi, ?_⟩
    intro k hk
    by_contra h
    have hf := hhi k (by omega)
    have ht : φ.1 (diagonalFibrePoint x k) = true := hk
    simp only [diagonalSurfaceFiber, matchingCube, planarHistory_reference] at hf
    change φ.1 (diagonalFibrePoint x k) = false at hf
    rw [ht] at hf
    contradiction

/-- Actual group columns preserve all three encoder conditions under a
physical period, with the reference-fibre bounds discharged. -/
theorem interfaceGroupThirdStageColumn_period_data_actual
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    {ψ : Cube → Bool} (d : AxisTorusDefect n a b 2 ψ)
    (S : Set (QuotientHexVertex (diagonalLattice n a b))) (x v q : ℤ × ℤ) :
    let t := physicalPeriods n a b q
    let v' := (v.1 + t.1, v.2 + t.2.1)
    let x' := x + diagonalPeriods n a b q
    (v' ∈ axisSupportLift 2 d.support ↔ v ∈ axisSupportLift 2 d.support) ∧
    (blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v') ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x') ↔
     blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight φ.1) v) ∈
      planarComponent (diagonalLattice n a b) S (blackVertex x)) ∧
    (v' - ((referenceCube φ.1 x').1, (referenceCube φ.1 x').2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v'.1, v'.2, k))
        (referenceCube φ.1 x').2.2) =
    (v - ((referenceCube φ.1 x).1, (referenceCube φ.1 x).2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
        (referenceCube φ.1 x).2.2) := by
  obtain ⟨hne, hbdd⟩ := interfaceReferenceOccupiedParams_bounds φ hφ x
  exact interfaceGroupThirdStageColumn_period_data φ hφ d S x v q hne hbdd

/-- The third-stage set of an actual group is unchanged when the site is
shifted by a diagonal period. -/
theorem interfaceGroupThirdStageSet_add_period
    {n a b : ℕ+} {M : RootingVolumeTorusTiling n a b}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (G : InterfaceGroupOf M) (x q : ℤ × ℤ) :
    interfaceGroupThirdStageSet enl G (x + diagonalPeriods n a b q) =
      interfaceGroupThirdStageSet enl G x := by
  let φ := interfaceReferenceSurface M
  have hφ : IsMonotoneSurface φ.1 := sosPhysicalImageReference_monotone M
  have hforward (y p : ℤ × ℤ) :
      interfaceGroupThirdStageSet enl G y ⊆
        interfaceGroupThirdStageSet enl G (y + diagonalPeriods n a b p) := by
    intro z hz
    obtain ⟨atom, ha, d, hd, v, hv, hanchor, rfl⟩ := hz
    obtain ⟨hs, hanchor', hrecord⟩ := interfaceGroupThirdStageColumn_period_data_actual
      φ hφ d (interfaceGroupTriangles enl G) y v p
    refine ⟨atom, ha, d, hd,
      (v.1 + (physicalPeriods n a b p).1, v.2 + (physicalPeriods n a b p).2.1),
      hs.mpr hv, hanchor'.mpr hanchor, ?_⟩
    exact hrecord.symm
  apply Set.Subset.antisymm
  · have h := hforward (x + diagonalPeriods n a b q) (-q)
    simpa using h
  · exact hforward x q

/-- Both lower-stage change sets of a geometric group are invariant under
physical periods. -/
theorem interfaceGroupLowerStageSets_physicalPeriod
    {n a b : ℕ+} {M : RootingVolumeTorusTiling n a b}
    (G : InterfaceGroupOf M) (q : ℤ × ℤ) (c : Cube) :
    (c + physicalPeriods n a b q ∈ interfaceGroupFirstStageSet G ↔
      c ∈ interfaceGroupFirstStageSet G) ∧
    (c + physicalPeriods n a b q ∈ interfaceGroupSecondStageSet G ↔
      c ∈ interfaceGroupSecondStageSet G) := by
  have hp : (interfaceReferenceSurface M).1 (c + physicalPeriods n a b q) =
      (interfaceReferenceSurface M).1 c :=
    tiltedConfigs_periodic_physicalPeriod
      (Classical.choose_spec (interfaceReferenceSurface M).2) q c
  have hi (z : InterfaceAtomOf M) : z.history.lower.intermediate
      (c + physicalPeriods n a b q) = z.history.lower.intermediate c :=
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec z.history.lower.intermediatePeriodic) q c
  have hf (z : InterfaceAtomOf M) : z.history.lower.finalSurface
      (c + physicalPeriods n a b q) = z.history.lower.finalSurface c :=
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec z.history.lower.finalPeriodic) q c
  simp only [interfaceGroupFirstStageSet, interfaceGroupSecondStageSet, Set.mem_ofPred_eq, hp, hi, hf,
    and_self]

/-- Every field of the actual group datum is invariant under a diagonal
period, including the anchor-filtered third-stage columns. -/
theorem interfaceGroupDatum_add_period
    {n a b : ℕ+} {M : RootingVolumeTorusTiling n a b}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (G : InterfaceGroupOf M) (x q : ℤ × ℤ) :
    interfaceGroupDatum enl G (x + diagonalPeriods n a b q) = interfaceGroupDatum enl G x := by
  let φ := interfaceReferenceSurface M
  have hφ : IsMonotoneSurface φ.1 := sosPhysicalImageReference_monotone M
  obtain ⟨hne, hbdd⟩ := interfaceReferenceOccupiedParams_bounds φ hφ x
  have hp : ∀ c, φ.1 (c + physicalPeriods n a b q) = φ.1 c :=
    tiltedConfigs_periodic_physicalPeriod (Classical.choose_spec φ.2) q
  have hc := referenceCube_add_period φ.1 (physicalPeriods n a b q) hp x hne hbdd
  change referenceCube φ.1 (x + diagonalPeriods n a b q) = _ at hc
  unfold interfaceGroupDatum
  rw [planarRelativePattern_add_period _ (show diagonalPeriods n a b q ∈ diagonalLattice n a b
    from ⟨q, rfl⟩), interfaceGroupThirdStageSet_add_period, hc]
  have ht : diagProj (physicalPeriods n a b q) ∈ diagonalLattice n a b := ⟨q, rfl⟩
  have hfirst := planarRelativeCubeFinset_add_period (interfaceGroupTriangles enl G)
    (interfaceGroupFirstStageSet G) (physicalPeriods n a b q) ht
    (fun c => (interfaceGroupLowerStageSets_physicalPeriod G q c).1) x (referenceCube φ.1 x)
  have hsecond := planarRelativeCubeFinset_add_period (interfaceGroupTriangles enl G)
    (interfaceGroupSecondStageSet G) (physicalPeriods n a b q) ht
    (fun c => (interfaceGroupLowerStageSets_physicalPeriod G q c).2) x (referenceCube φ.1 x)
  change planarRelativeCubeFinset _ _ _ (x + diagonalPeriods n a b q) _ = _ at hfirst hsecond
  rw [hfirst, hsecond]

/-- The actual site observation is periodic in the diagonal lattice. -/
theorem interfaceSurfaceDatum_add_period
    {n a b : ℕ+} {M : RootingVolumeTorusTiling n a b}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (O : Finset (InterfaceGroupOf M)) (x q : ℤ × ℤ) :
    interfaceSurfaceDatum enl O (x + diagonalPeriods n a b q) = interfaceSurfaceDatum enl O x := by
  have hγ : diagonalPeriods n a b q ∈ diagonalLattice n a b := ⟨q, rfl⟩
  have hm (G : InterfaceGroupOf M) : InterfaceGroupMeets enl G (x + diagonalPeriods n a b q) ↔
      InterfaceGroupMeets enl G x := by
    unfold InterfaceGroupMeets
    rw [blackVertex_add_eq_translateHex]
    exact planarPreimage_translateHex hγ (blackVertex x)
  have hf : O.filter (fun G => InterfaceGroupMeets enl G (x + diagonalPeriods n a b q)) =
      O.filter (fun G => InterfaceGroupMeets enl G x) := by
    apply Finset.filter_congr
    intro G _
    exact hm G
  have ha (G : InterfaceGroupOf M) : PlanarAt (diagonalLattice n a b)
      (interfaceGroupTriangles enl G) (x + diagonalPeriods n a b q) ↔
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles enl G) x :=
    planarAt_add_period _ hγ x
  unfold interfaceSurfaceDatum
  rw [hf]
  simp only [ha, interfaceGroupDatum_add_period]

end
end TiltedIsing.Impl.Interface

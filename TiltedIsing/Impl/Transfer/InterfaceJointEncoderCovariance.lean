-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoder
public import TiltedIsing.Impl.Interface.InterfaceReferenceCubeTilted
import TiltedIsing.Impl.Sos.AxisQuotientBridge

/-! # Periodicity of the encoder under the physical periods

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the joint law is stationary under reindexing of sites) and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The encoded configuration `interfaceJointEncode U β M X` is invariant under the
period lattice: moving the site `x` by `diagProj` of a physical period `t = physicalPeriods q`
does not change the base datum, the pattern, the changed cubes of the two lower stages or the
excess of any group record (every coordinate of the record is relative to the site and to the
reference cube over the site, see `Transfer/InterfaceJointCarrier.lean`).  This is why the
reindexing action of the joint carrier is the translation action of the source.  The third-stage
columns are not covered here (their anchor sites need the shift identity for the column heights).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The base datum is periodic: it is read off a torus tiling. -/
theorem interfaceJointBaseField_add_period (M : RootingVolumeTorusTiling n Θ₁ Θ₂) {γ : HexCoord}
    (hγ : γ ∈ diagonalLattice n Θ₁ Θ₂) (x : ℤ × ℤ) :
    interfaceJointBaseField M (x + γ) = interfaceJointBaseField M x :=
  (physicalMatchingEquiv n Θ₁ Θ₂ M.1).property.1 _ _ (by
    rw [blackVertex_add_eq_translateHex, quotientHex_translateHex hγ])

theorem diagProj_physicalPeriods_mem (q : Square) :
    diagProj (physicalPeriods n Θ₁ Θ₂ q) ∈ diagonalLattice n Θ₁ Θ₂ := ⟨q, rfl⟩

/-- The reference of a physical tiling is periodic under every physical period. -/
theorem interfaceReference_periodic (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (q : Square) :
    ∀ c, (interfaceReferenceSurface M).1 (c + physicalPeriods n Θ₁ Θ₂ q) =
      (interfaceReferenceSurface M).1 c :=
  TiltedIsing.Impl.Sos.tiltedConfigs_periodic_physicalPeriod (interfaceReferenceSurface M).2.choose_spec q

theorem interfaceGroupFirstStageSet_periodic {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (G : InterfaceGroupOf M) (q : Square) (c : Cube) :
    c + physicalPeriods n Θ₁ Θ₂ q ∈ interfaceGroupFirstStageSet G ↔
      c ∈ interfaceGroupFirstStageSet G := by
  unfold interfaceGroupFirstStageSet
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [TiltedIsing.Impl.Sos.tiltedConfigs_periodic_physicalPeriod a.history.lower.intermediatePeriodic.choose_spec q c,
    interfaceReference_periodic M q c]

theorem interfaceGroupSecondStageSet_periodic {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (G : InterfaceGroupOf M) (q : Square) (c : Cube) :
    c + physicalPeriods n Θ₁ Θ₂ q ∈ interfaceGroupSecondStageSet G ↔
      c ∈ interfaceGroupSecondStageSet G := by
  unfold interfaceGroupSecondStageSet
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [TiltedIsing.Impl.Sos.tiltedConfigs_periodic_physicalPeriod a.history.lower.finalPeriodic.choose_spec q c,
    TiltedIsing.Impl.Sos.tiltedConfigs_periodic_physicalPeriod a.history.lower.intermediatePeriodic.choose_spec q c]

/-- The reference cube over the site shifts with the period, at every site. -/
theorem interfaceReferenceCube_add_period (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (q : Square)
    (x : ℤ × ℤ) :
    referenceCube (interfaceReferenceSurface M).1 (x + diagProj (physicalPeriods n Θ₁ Θ₂ q)) =
      referenceCube (interfaceReferenceSurface M).1 x + physicalPeriods n Θ₁ Θ₂ q :=
  referenceCube_add_period _ _ (interfaceReference_periodic M q) x
    (referenceOccupiedParams_nonempty_of_tilted (interfaceReferenceSurface M).2.choose_spec x)
    (referenceOccupiedParams_bddAbove_of_tilted (interfaceReferenceSurface M).2.choose_spec x)

theorem interfaceGroupDatum_pattern_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) {γ : HexCoord} (hγ : γ ∈ diagonalLattice n Θ₁ Θ₂) (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G (x + γ)).pattern = (interfaceGroupDatum enl G x).pattern :=
  planarRelativePattern_add_period _ hγ x

theorem interfaceGroupDatum_firstStage_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (q : Square) (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q))).firstStageChanges =
      (interfaceGroupDatum enl G x).firstStageChanges := by
  unfold interfaceGroupDatum
  dsimp only
  rw [interfaceReferenceCube_add_period M q x]
  exact planarRelativeCubeFinset_add_period _ _ _ (diagProj_physicalPeriods_mem q)
    (interfaceGroupFirstStageSet_periodic G q) x _

theorem interfaceGroupDatum_secondStage_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (q : Square) (x : ℤ × ℤ) :
    (interfaceGroupDatum enl G (x + diagProj (physicalPeriods n Θ₁ Θ₂ q))).secondStageChanges =
      (interfaceGroupDatum enl G x).secondStageChanges := by
  unfold interfaceGroupDatum
  dsimp only
  rw [interfaceReferenceCube_add_period M q x]
  exact planarRelativeCubeFinset_add_period _ _ _ (diagProj_physicalPeriods_mem q)
    (interfaceGroupSecondStageSet_periodic G q) x _

theorem interfaceGroupDatum_excess_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) (x y : ℤ × ℤ) :
    (interfaceGroupDatum enl G y).excess = (interfaceGroupDatum enl G x).excess := rfl

/-- A group meets the shifted site exactly when it meets the site (the footprint preimage is
invariant under the period lattice). -/
theorem interfaceGroupMeets_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) {γ : HexCoord} (hγ : γ ∈ diagonalLattice n Θ₁ Θ₂) (x : ℤ × ℤ) :
    InterfaceGroupMeets enl G (x + γ) ↔ InterfaceGroupMeets enl G x := by
  unfold InterfaceGroupMeets
  rw [blackVertex_add_eq_translateHex]
  exact planarPreimage_translateHex hγ _

/-- A group is planar at the shifted site exactly when it is planar at the site. -/
theorem interfaceGroupPlanarAt_add_period {M : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M) {γ : HexCoord} (hγ : γ ∈ diagonalLattice n Θ₁ Θ₂) (x : ℤ × ℤ) :
    PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) (x + γ) ↔
      PlanarAt (diagonalLattice n Θ₁ Θ₂) (interfaceGroupTriangles enl G) x :=
  planarAt_add_period _ hγ x

end

end TiltedIsing.Impl.Transfer

end

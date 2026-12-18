-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryPhysicalSector

/-! # Physical complete histories ≃ auxiliary histories at the physical sector

Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] ("on `M_Γ` they give exactly the original interface
histories") and the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]. For a matching `M ∈ M_Γ`, with `S` its auxiliary sector, the map
`X ↦ transport (completeHistoryCylEquiv X)` sends every physical complete history over the lifted
surface of `M` to an auxiliary history of `S`: the two end-test clauses of `AuxiliaryInterfaceHistory`
 follow from the physical carriers, namely `axisTorusDefect_quotientModification`
(first-exit test in the frame of the sorting direction, from the physical bubble-free test) and
`hasFiberEnds_of_tiltedConfigs` (ends of the intermediate surface). The map is a bijection
preserving every surface, defect configuration, and the excess. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
include hM

/-- The physical complete histories over the lifted surface of `M ∈ M_Γ`. -/
abbrev PhysicalSectorHistory :=
  CompleteInterfaceHistory n Θ₁ Θ₂ (physicalSectorReference hn M hM)
    (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))

/-- The identification of the cylinder histories of the physical period map and of the period map
`g_M` of the sector of `M ∈ M_Γ` (equal ranges). -/
abbrev physicalSectorTransport :
    CylCompleteHistory (physicalPeriods n Θ₁ Θ₂)
      (auxiliaryReference (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) ≃
    CylCompleteHistory (auxiliaryPeriodMap (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (auxiliaryReference (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) :=
  cylCompleteHistoryTransportEquiv (physicalSector_range hn M hM) _ _

/-- The cylinder history of the auxiliary sector underlying a physical complete history. -/
def physicalToAuxiliaryCyl (X : PhysicalSectorHistory hn M hM) :
    CylCompleteHistory (auxiliaryPeriodMap (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (auxiliaryReference (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
      (auxiliaryReference_isMonotone (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) :=
  physicalSectorTransport hn M hM (completeHistoryCylEquiv X)

/-- Every outer defect of the image of a physical history is a physical defect, whose
configuration passes the first-exit end test in the frame of the sorting direction `0`. -/
theorem physicalToAuxiliaryCyl_outer_noBubble (X : PhysicalSectorHistory hn M hM) :
    ∀ d ∈ (physicalToAuxiliaryCyl hn M hM X).lower.outerDefects,
      PlaneNoBubble (axisRotatedConfig 0 d.configuration) := by
  intro d hd
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.mp hd1
  exact (axisTorusDefect_quotientModification d0).2.1

/-- Every inner defect of the image of a physical history passes the first-exit end test in the
frame of the sorting direction `1`. -/
theorem physicalToAuxiliaryCyl_inner_noBubble (X : PhysicalSectorHistory hn M hM) :
    ∀ d ∈ (physicalToAuxiliaryCyl hn M hM X).lower.innerDefects,
      PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  intro d hd
  obtain ⟨d1, hd1, rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨d0, hd0, rfl⟩ := Finset.mem_map.mp hd1
  exact (axisTorusDefect_quotientModification d0).2.1

/-- The intermediate surface of a physical history has the ends of the active inner fibre. -/
theorem physicalToAuxiliaryCyl_intermediate_hasFiberEnds (X : PhysicalSectorHistory hn M hM) :
    HasFiberEnds 1 (physicalToAuxiliaryCyl hn M hM X).lower.intermediate := by
  obtain ⟨K, hK⟩ := X.lower.intermediatePeriodic
  exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K _ hK 1

/-- The physical complete history is an auxiliary history of the sector of `M`: the two end-test
clauses of the carrier hold, and the inactive-step clauses are vacuous because all three counts
are positive. -/
def physicalToAuxiliary (X : PhysicalSectorHistory hn M hM) :
    AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) where
  history := physicalToAuxiliaryCyl hn M hM X
  outerStep :=
    ⟨fun h0 => absurd h0 (lozengeCount_ne_zero_of_mem M hM 0),
      fun _ => ⟨X.lower.outerTetris, physicalToAuxiliaryCyl_outer_noBubble hn M hM X⟩⟩
  innerStep :=
    ⟨fun h1 => absurd h1 (lozengeCount_ne_zero_of_mem M hM 1),
      fun _ => ⟨X.lower.innerTetris, physicalToAuxiliaryCyl_intermediate_hasFiberEnds hn M hM X,
        physicalToAuxiliaryCyl_inner_noBubble hn M hM X⟩⟩
  verticalIdentityOfInactive := fun h2 => absurd h2 (lozengeCount_ne_zero_of_mem M hM 2)

/-- The physical complete history underlying an auxiliary history of a physical sector. -/
def auxiliaryToPhysical (A : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) :
    PhysicalSectorHistory hn M hM :=
  (completeHistoryCylEquiv).symm ((physicalSectorTransport hn M hM).symm A.history)

/-- At the physical sector the auxiliary histories are exactly the physical complete histories
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
def physicalAuxiliaryHistoryEquiv :
    PhysicalSectorHistory hn M hM ≃
      AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) where
  toFun := physicalToAuxiliary hn M hM
  invFun := auxiliaryToPhysical hn M hM
  left_inv X := by
    change (completeHistoryCylEquiv).symm ((physicalSectorTransport hn M hM).symm
      (physicalToAuxiliaryCyl hn M hM X)) = X
    simp [physicalToAuxiliaryCyl]
  right_inv A := by
    apply AuxiliaryInterfaceHistory.ext'
    change physicalToAuxiliaryCyl hn M hM (auxiliaryToPhysical hn M hM A) = A.history
    simp [physicalToAuxiliaryCyl, auxiliaryToPhysical]

/-- The bijection preserves the excess. -/
theorem physicalAuxiliaryHistoryEquiv_excess (X : PhysicalSectorHistory hn M hM) :
    (physicalAuxiliaryHistoryEquiv hn M hM X).history.excess = X.excess := by
  change (physicalToAuxiliaryCyl hn M hM X).excess = X.excess
  unfold physicalToAuxiliaryCyl physicalSectorTransport
  rw [cylCompleteHistoryTransportEquiv_excess]
  exact completeHistoryCylEquiv_excess X

/-- The bijection preserves the interface. -/
theorem physicalAuxiliaryHistoryEquiv_interface (X : PhysicalSectorHistory hn M hM) :
    (physicalAuxiliaryHistoryEquiv hn M hM X).history.interface = X.interface := rfl

end
end TiltedIsing.Impl.Interface
end

/-!
## The physical sector costs nothing ( condition; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

```lean
def physicalAuxiliaryHistoryEquiv {n Θ₁ Θ₂ : ℕ+} (hn: 3 ≤ (n: ℕ)) (M: TorusTiling n Θ₁ Θ₂)
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂):
 PhysicalSectorHistory hn M hM ≃
 AuxiliaryInterfaceHistory (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)

theorem physicalAuxiliaryHistoryEquiv_excess (X: PhysicalSectorHistory hn M hM):
 (physicalAuxiliaryHistoryEquiv hn M hM X).history.excess = X.excess

theorem physicalToAuxiliaryCyl_outer_noBubble / _inner_noBubble /
 _intermediate_hasFiberEnds -- the two end-test clauses of the carrier
```

* Source: Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] ("on `M_Γ` they give exactly the original interface histories"); the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]
 (prescribed ends, column magnetizations, first-exit end tests on every active fibre).
* Quantifier order: positive integers `n Θ₁ Θ₂`, `3 ≤ n` (local-embedding regime of
 `InterfaceMatchingSector`), a torus tiling `M` in the physical sector `M_Γ`
 (`gammaCompatible`), then a physical complete history over the lifted surface
 `matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M)` (`physicalSectorReference`). No constants.
* The three counts of `M ∈ M_Γ` are `(nΘ₁, nΘ₂, n²)` (`exactSector_orientationCounts`,
 `lozengeCount_ne_zero_of_mem`): all three sorting directions are active, so the inactive-step
 clauses of the carrier are vacuous and both end-test clauses are required for every defect.
* Clause (i), `PlaneNoBubble (axisRotatedConfig i d.configuration)` for `i = 0, 1`:
 `axisTorusDefect_quotientModification` (Sos/AxisQuotientBridge) applied to the physical defect
 (its `periodicBubbleFree` field: slab membership and `IsBubbleFree`).
* Clause (ii), `HasFiberEnds 1` on the intermediate surface: `hasFiberEnds_of_tiltedConfigs` from
 the slab membership `intermediatePeriodic` of the physical lower history.
* The identification of the cylinders (`g_M` has domain `Υ Γ`, the physical period map has domain
 `ℤ²`; both have range `Γ` in `M_Γ`, `physicalSector_range`) is `cylCompleteHistoryTransportEquiv`
 (InterfacePerturbedCylRangeTransport): histories on the cylinder depend on the period map only
 through its range.
* Consumers of `InterfacePerturbedAuxiliaryBudgetStatement` / the auxiliary carrier (statements and definitions that refer to
 `lem:interface-perturbed-auxiliary-sorting`):
 `eq:interface-perturbed-auxiliary-budget`, `eq:interface-perturbed-positive-primitive-completion`
 (`interfacePerturbedPositivePrimitiveCompletion`), `lem:interface-perturbed-anchored-lifting`
 (and `#inactive-step-consistency`), `st:interface-completion-geometry#cover`,
 `prop:interface-perturbed-positive-completion#prescribed-sector-identification` (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]),
 `prop:ising-contour-kernel#filling-geometry`. The two
 consumers that identify the auxiliary sum at the physical sector (`prescribed-sector-identification`
 and Theorem 4.7 [`thm:history-rg-input`], §6.5.1 [`sec:interface-rooting`]) use exactly the embedding above.
* Windows and faces: the window compatibility of this embedding (the expanded-footprint restriction
 `ExpandedFootprintsIn W` of the image is the physical expanded-footprint restriction) is proved in a
 module that is not part of this release, and no declaration of this release depends on it.
 `InterfacePerturbedAuxiliaryPrescribedSector` proves `interfacePerturbedPositivePrimitiveCompletion_eq_input`:
 at `M ∈ M_Γ` the perturbed positive primitive completion at the auxiliary sector of `M` is
 `interfaceInputPositivePrimitiveCompletion`, using `interfacePerturbedContactFaces_eq_physical`.
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylReplacementPatch
public import TiltedIsing.Impl.Interface.AuxiliaryFiberTransfer

/-! # The vertical-stage hypotheses hold for a sector with `N_3(M) > 0`

For `S : InterfaceMatchingSector` with `0 < N_3(M)` the period map `g_M = auxiliaryPeriodMap S` has no
vertical period and its horizontal projection has finite index `N_3(M)` (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section

theorem cylNoVerticalPeriod_auxiliary (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    CylNoVerticalPeriod (auxiliaryPeriodMap S) := by
  intro t ht
  have hmem : (auxiliaryPeriodMap S) t ∈ S.periodLattice := by
    rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
    exact ⟨t, rfl⟩
  have hinj := auxiliarySectorProjection_injective S 2 h
  have h0 : auxiliarySectorProjection S 2 ⟨_, hmem⟩ = auxiliarySectorProjection S 2 0 := by
    simpa [auxiliarySectorProjection, sectorProjection, axisProjection, axisPlanePoint] using ht
  exact congrArg Subtype.val (hinj h0)

theorem cylFiniteIndex_auxiliary (S : InterfaceMatchingSector)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    CylFiniteIndex (auxiliaryPeriodMap S) := by
  have hfi := (auxiliarySectorQuotient S 2 h).finiteIndex
  have hEq : CylAxisPeriods (auxiliaryPeriodMap S) 2 = (auxiliarySectorProjection S 2).range := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : (auxiliaryPeriodMap S) t ∈ S.periodLattice := by
        rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
        exact ⟨t, rfl⟩
      exact ⟨⟨_, hmem⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      have hp : p.1 ∈ (auxiliaryPeriodMap S).range := by
        rw [← InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
        exact p.2
      obtain ⟨t, ht⟩ := hp
      exact ⟨t, by simp [auxiliarySectorProjection, sectorProjection, axisProjection,
        axisPlanePoint, ht]⟩
  unfold CylFiniteIndex
  rw [hEq]
  exact hfi

end
end TiltedIsing.Impl.Interface
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRotation

/-! # The stage hypotheses hold in every active direction of a sector

For `S : InterfaceMatchingSector` and a direction `i` with `0 < N_i(M)`, the period map
`g_M = auxiliaryPeriodMap S` read with the sorting coordinate `i` vertical (`cylRot i g_M`) has no
vertical period and a finite-index horizontal projection (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]); the transverse lattice is the projection of `Γ_M` to the plane transverse to `x_i`,
up to the order of the two coordinates. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section

/-- The order of the two transverse coordinates of `sectorProjection i` against `axisProjection i`. -/
def axisSectorSwap (i : Fin 3) : Square ≃+ Square :=
  if i = 1 then AddEquiv.prodComm else AddEquiv.refl _

theorem axisProjection_eq_swap (i : Fin 3) (c : Cube) :
    axisProjection i c = axisSectorSwap i (sectorProjection i c) := by
  fin_cases i <;> simp [axisSectorSwap, sectorProjection, axisProjection, axisPlanePoint]

theorem cylRotNoVerticalPeriod_auxiliary (S : InterfaceMatchingSector) (i : Fin 3)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) :
    CylNoVerticalPeriod (cylRot i (auxiliaryPeriodMap S)) := by
  intro t ht
  have hmem : (auxiliaryPeriodMap S) t ∈ S.periodLattice := by
    rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
    exact ⟨t, rfl⟩
  have hinj := auxiliarySectorProjection_injective S i h
  have h0 : auxiliarySectorProjection S i ⟨_, hmem⟩ = auxiliarySectorProjection S i 0 := by
    have ht' : axisProjection i (auxiliaryPeriodMap S t) = 0 := ht
    rw [axisProjection_eq_swap] at ht'
    have := (axisSectorSwap i).injective (ht'.trans (map_zero (axisSectorSwap i)).symm)
    simpa [auxiliarySectorProjection] using this
  have hz : (auxiliaryPeriodMap S) t = 0 := congrArg Subtype.val (hinj h0)
  rw [cylRot_apply, hz]
  exact map_zero (axisRotateHom i)

theorem cylRotFiniteIndex_auxiliary (S : InterfaceMatchingSector) (i : Fin 3)
    (h : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching i) :
    CylFiniteIndex (cylRot i (auxiliaryPeriodMap S)) := by
  have hfi := (auxiliarySectorQuotient S i h).finiteIndex
  have hEq : CylAxisPeriods (auxiliaryPeriodMap S) i =
      (auxiliarySectorProjection S i).range.map (axisSectorSwap i).toAddMonoidHom := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : (auxiliaryPeriodMap S) t ∈ S.periodLattice := by
        rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
        exact ⟨t, rfl⟩
      refine ⟨auxiliarySectorProjection S i ⟨_, hmem⟩, ⟨⟨_, hmem⟩, rfl⟩, ?_⟩
      simp [auxiliarySectorProjection, axisProjection_eq_swap]
    · rintro ⟨y, ⟨p, rfl⟩, rfl⟩
      have hp : p.1 ∈ (auxiliaryPeriodMap S).range := by
        rw [← InterfaceMatchingSector.periodLattice_eq_periodHom_range S]
        exact p.2
      obtain ⟨t, ht⟩ := hp
      refine ⟨t, ?_⟩
      simp [auxiliarySectorProjection, axisProjection_eq_swap, ht]
  unfold CylFiniteIndex
  change (CylAxisPeriods (auxiliaryPeriodMap S) i).FiniteIndex
  rw [hEq]
  have hidx := AddSubgroup.index_map_equiv (axisSectorSwap i)
    (H := (auxiliarySectorProjection S i).range)
  refine ⟨?_⟩
  have hfi' : (auxiliarySectorProjection S i).range.FiniteIndex := hfi
  have h0 := hfi'.index_ne_zero
  rw [← hidx] at h0
  exact h0

end
end TiltedIsing.Impl.Interface
end

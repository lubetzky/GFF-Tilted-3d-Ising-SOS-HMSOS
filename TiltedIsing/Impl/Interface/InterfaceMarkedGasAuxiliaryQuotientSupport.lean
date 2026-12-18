-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces

/-! # Disjoint changes on the cylinder of each auxiliary matching -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {τ : Cube → Bool}

private theorem cylAxisSupport_period_iff (D : Set (CylAxisSquareTorus P i))
    (c : Cube) (t : Λ) :
    axisPlanePoint i (c + P t) ∈ cylAxisSupportLift P i D ↔
      axisPlanePoint i c ∈ cylAxisSupportLift P i D := by
  have hq : (QuotientAddGroup.mk (axisPlanePoint i (c + P t)) : CylAxisSquareTorus P i) =
      QuotientAddGroup.mk (axisPlanePoint i c) := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change axisProjection i (c + P t) - axisProjection i c ∈ ((axisProjection i).comp P).range
    rw [map_add, add_sub_cancel_left]
    exact ⟨t, rfl⟩
  change QuotientAddGroup.mk _ ∈ D ↔ QuotientAddGroup.mk _ ∈ D
  rw [hq]

private theorem cylCombine_periodic (hτ : CylPeriodic P τ)
    (F : Finset (CylAxisDefect P i τ)) (hF : CylAxisDefectFamilySeparated F) :
    CylPeriodic P (combineCylAxisDefectFamily P i τ F hF) := by
  intro t c
  by_cases h : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hcd⟩ := h
    rw [combineCylAxisDefectFamily_eq_on_support F hF d hd _
          ((cylAxisSupport_period_iff _ c t).mpr hcd),
      combineCylAxisDefectFamily_eq_on_support F hF d hd c hcd]
    exact d.periodicBubbleFree.1 t c
  · rw [combineCylAxisDefectFamily_eq_off_support F hF (c + P t) (fun d hd hcd =>
          h ⟨d, hd, (cylAxisSupport_period_iff _ c t).mp hcd⟩),
        combineCylAxisDefectFamily_eq_off_support F hF c (fun d hd hcd => h ⟨d, hd, hcd⟩)]
    exact hτ t c

private theorem cylRebase_periodic {τ' : Cube → Bool} (hτ : CylPeriodic P τ)
    (hτ' : CylPeriodic P τ') (F : Finset (CylAxisDefect P i τ))
    (hF : CylAxisDefectFamilySeparated F) :
    CylPeriodic P (rebaseCylAxisDefectPatch F hF τ') := by
  intro t c
  have h : (∃ d ∈ F, axisPlanePoint i (c + P t) ∈ cylAxisSupportLift P i d.support) ↔
      (∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support) := by
    simp only [cylAxisSupport_period_iff]
  unfold rebaseCylAxisDefectPatch
  by_cases hc : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · rw [ite_eq_left (h.mpr hc), ite_eq_left hc]
    exact cylCombine_periodic hτ F hF t c
  · rw [ite_eq_right (mt h.mp hc), ite_eq_right hc]
    exact hτ' t c

/-- Every actual restricted patch is periodic under its matching cylinder's periods. -/
theorem auxiliaryRestrictedInterface_periodic {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryHistoryBaseComponent X → Prop) :
    CylPeriodic (auxiliaryPeriodMap S) (cylInterfaceRestrictedInterface X.history keep) := by
  apply cylRebase_periodic X.history.lower.finalPeriodic.1
  apply cylRebase_periodic X.history.lower.intermediatePeriodic.1
  exact cylCombine_periodic (auxiliaryReference_periodic S) _ _

/-- A plaquette orbit belongs to a periodic auxiliary interface exactly when any fixed lift
of that orbit is a disagreeing bond. -/
theorem auxiliaryInterfacePlaquettes_mem_projection_iff {S : InterfaceMatchingSector}
    {σ : Cube → Bool} (hσ : CylPeriodic (auxiliaryPeriodMap S) σ) (b : Bond) :
    interfaceCylinderPlaquetteProjection S b ∈ auxiliaryInterfacePlaquettes S σ ↔
      IsReferencePlaquette σ b := by
  constructor
  · rintro ⟨a, ha, he⟩
    have hi : a.2 = b.2 := congrArg Prod.fst he
    have hm : a.1 - b.1 ∈ (auxiliaryPeriodMap S).range := by
      rw [← InterfaceMatchingSector.periodLattice_eq_periodHom_range]
      exact QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd he)
    obtain ⟨t, ht⟩ := hm
    have hbase : b.1 + auxiliaryPeriodMap S t = a.1 := by
      rw [ht]
      abel
    have htop : (b.1 + TiltedIsing.unitVec b.2) + auxiliaryPeriodMap S t =
        a.1 + TiltedIsing.unitVec a.2 := by
      rw [← hbase, hi]
      abel
    have h₁ := hσ t b.1
    have h₂ := hσ t (b.1 + TiltedIsing.unitVec b.2)
    rw [hbase] at h₁
    rw [htop] at h₂
    change σ a.1 ≠ σ (a.1 + TiltedIsing.unitVec a.2) at ha
    rwa [h₁, h₂] at ha
  · intro hb
    exact ⟨b, hb, rfl⟩

/-- Distinct expanded blocks have disjoint sets of changed plaquette orbits in the matching
cylinder. Thus any label-carrier plaquette can account for at most one block. -/
theorem auxiliaryRestrictedInterface_changes_disjoint {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S)
    {K K' : Finset (AuxiliaryHistoryBaseComponent X)}
    (hK : K ∈ auxiliaryHistoryExpandedComponents X)
    (hK' : K' ∈ auxiliaryHistoryExpandedComponents X) (hne : K ≠ K') :
    Disjoint
      (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
        auxiliaryInterfacePlaquettes S (auxiliaryReference S))
      (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history (· ∈ K')) ∆
        auxiliaryInterfacePlaquettes S (auxiliaryReference S)) := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  rw [← interfaceCylinderPlaquetteProjection_liftOne S p] at hp hp'
  let b := InterfaceCylinderPlaquette.liftOne S p
  have hchange (J : Finset (AuxiliaryHistoryBaseComponent X))
      (h : interfaceCylinderPlaquetteProjection S b ∈
        (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history (· ∈ J)) ∆
          auxiliaryInterfacePlaquettes S (auxiliaryReference S))) :
      ¬ (IsReferencePlaquette (cylInterfaceRestrictedInterface X.history (· ∈ J)) b ↔
        IsReferencePlaquette (auxiliaryReference S) b) := by
    intro he
    have he' := (auxiliaryInterfacePlaquettes_mem_projection_iff
      (auxiliaryRestrictedInterface_periodic X (· ∈ J)) b).trans
      (he.trans (auxiliaryInterfacePlaquettes_mem_projection_iff (auxiliaryReference_periodic S) b).symm)
    rcases h with h | h
    · exact h.2 (he'.mp h.1)
    · exact h.2 (he'.mpr h.1)
  exact hne (auxiliaryRestrictedInterface_plaquetteChange_unique_block X b hK hK'
    (hchange K hp) (hchange K' hp'))

end
end TiltedIsing.Impl.Interface

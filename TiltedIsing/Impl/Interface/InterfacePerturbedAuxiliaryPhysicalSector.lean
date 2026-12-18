-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRangeTransport
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
public import TiltedIsing.Impl.Interface.HistoryContactCarrier
public import TiltedIsing.Impl.Lozenge.TorusExactSector

/-! # The auxiliary histories of a physical-sector matching are the physical histories

Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "on `M_Γ` they give exactly the original interface
histories"; and the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "Finite modifications on the cylinder preserve the ends of each active sorting fiber. The charges, local inclusion constraints and first-exit tests are those of `prop:periodic-fiber,lem:sos-inner-gas,prop:interface-first-fiber`".

For a matching `M` of the physical sector `M_Γ` (`M ∈ gammaCompatible n Θ₁ Θ₂`), all three
orientation counts are positive (`exactSector_orientationCounts`), so no sorting step is inactive,
and the period map `g_M` of the sector has the range of the physical period map. We prove that the
physical complete histories over the lifted surface of `M` are in weight-preserving bijection with
the auxiliary histories `AuxiliaryInterfaceHistory` of the sector; in particular the two end-test
clauses of the carrier `AuxiliaryInterfaceHistory` are satisfied by every physical
history, so the restriction costs nothing at the physical sector. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- A physical-sector matching has the physical monodromy in the form used by the exact-sector
characterization. -/
theorem isGammaCompatibleTorusMatching_of_mem (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) : IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M := by
  intro p
  have h := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) (hM p)
  change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p) = _ at h
  refine h.trans ?_
  simp only [physicalPeriods, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  ring

/-- In the physical sector every orientation count is positive: no sorting step is inactive. -/
theorem lozengeCount_ne_zero_of_mem (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (i : Fin 3) : lozengeCount n Θ₁ Θ₂ M i ≠ 0 := by
  rw [(exactSector_orientationCounts n Θ₁ Θ₂ M).mp
    (isGammaCompatibleTorusMatching_of_mem M hM) i]
  fin_cases i <;> simp [physicalTorusOrientationCounts]

variable (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
include hM

/-- The auxiliary period map of a physical-sector matching has the range of the physical period
map. -/
theorem physicalSector_range :
    (physicalPeriods n Θ₁ Θ₂).range =
      (auxiliaryPeriodMap (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)).range := by
  have h1 := InterfaceMatchingSector.periodLattice_eq_periodHom_range
    (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have h2 := interfacePhysicalSector_periodLattice hn M hM
  rw [interface_quotientPhysicalPeriods] at h2
  exact h2.symm.trans h1

/-- The lifted surface of a physical-sector matching is periodic for the physical periods and has
vertical ends: it is a physical reference surface. -/
theorem physicalSector_reference_cylSurface :
    CylSurface (physicalPeriods n Θ₁ Θ₂)
      (auxiliaryReference (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)) := by
  refine ⟨(cylPeriodic_congr (physicalSector_range hn M hM) _).mpr
    (auxiliaryReference_periodic _), ?_⟩
  intro x
  exact auxiliaryReference_hasFiberEnds (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M) 2
    (lozengeCount_ne_zero_of_mem M hM 2) (x.1, x.2, 0)

/-- The lifted stepped surface of a physical-sector matching as a physical reference surface. -/
abbrev physicalSectorReference : PeriodicTorusSurface n Θ₁ Θ₂ :=
  ⟨auxiliaryReference (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M),
    (cylSurface_physical_iff n Θ₁ Θ₂ _).mp (physicalSector_reference_cylSurface hn M hM)⟩

theorem physicalSectorReference_val :
    (physicalSectorReference hn M hM).1 =
      matchingSurface (physicalMatchingEquiv n Θ₁ Θ₂ M) := rfl

end
end TiltedIsing.Impl.Interface
end

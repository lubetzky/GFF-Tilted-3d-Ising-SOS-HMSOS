-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicFiberGas

/-! # Configuration-to-support identity in the physical periodic sector

§4.1.1 [`sec:canonical-extension`]. Retained insertion/deletion on the full quotient fiber
identifies the actual configuration sum with the constrained support gas.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance fiberPartitionSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Actual configuration weights factor over all compatible connected
quotient supports, including wrapped and whole-torus supports. -/
theorem physicalPartition_eq_supportGas (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ) :
    physicalPartition φ β = hmsosSupportGas φ β Set.univ := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  have hbase : PeriodicFiberRetained (fun _ _ => True) (sosSpin φ.quotientHeight.val) := by
    rw [φ.quotientHeight_spin]
    have hh := hmsosLocalMonotonicity_of_monotone3 φ.sortSpin φ.sortSpin_monotone
    exact ⟨hh.1,hh.2,fun _ => trivial⟩
  rw [physicalPartition_eq_retained,periodicFiber_retainedGas _ _ _ hbase β]
  let e : {F : Finset (Finset (TransverseQuotientSites Q)) //
      F ∈ quotientFiberHardCoreFamilies Q} ≃
      AvailableDefectFamily (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) Set.univ :=
    { toFun := fun F => ⟨F.val,(family_mem_fiberGas_iff F.val).mp F.property,fun _ _ => trivial⟩
      invFun := fun F => ⟨F.val,(family_mem_fiberGas_iff F.val).mpr F.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change _ = ∑' F : AvailableDefectFamily (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) Set.univ,
    ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D
  rw [← e.tsum_eq]
  apply tsum_congr
  intro F
  trans ∏ i : Fin (Fintype.card {D // D ∈ F.val}),
    periodicHmsosDefectActivity φ β (quotientSupportFamilyEnum Q F.val i)
  · apply Finset.prod_congr rfl
    intro i hi
    exact retainedActivity_eq φ β _
  · change (∏ i : Fin (Fintype.card {D // D ∈ F.val}),
        periodicHmsosDefectActivity φ β (quotientSupportFamilyEnum Q F.val i)) =
          ∏ D ∈ F.val, periodicHmsosDefectActivity φ β D
    have hh := Fintype.prod_equiv (Fintype.equivFin {D // D ∈ F.val}).symm
      (fun i => periodicHmsosDefectActivity φ β (quotientSupportFamilyEnum Q F.val i))
      (fun D => periodicHmsosDefectActivity φ β D.val) (fun _ => rfl)
    exact hh.trans (Finset.prod_coe_sort F.val (periodicHmsosDefectActivity φ β))

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas

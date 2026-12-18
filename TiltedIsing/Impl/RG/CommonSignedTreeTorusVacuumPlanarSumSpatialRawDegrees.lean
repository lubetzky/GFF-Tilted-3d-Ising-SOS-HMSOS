-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
import Mathlib.Tactic

/-! # Complete degrees in the ordered spatial polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The finite polynomial sums the ordinary factorial-normalized
ordered words separately at each complete even degree. -/
theorem vacuumPlanarSpatial_rawPolynomial_eq_degreeSum
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) :
    vacuumPlanarSpatial_rawPolynomial V cut ix U =
      ∑ n ∈ Finset.range (cut+1), if 2 ≤ n ∧ Even n then
        (n.factorial : ℂ)⁻¹ • ∑ y : Fin n → JetLeg × V,
          U n (fun j => (y j).1) (fun j => (y j).2.val) •
            ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix (y j))
      else 0 := by
  classical
  unfold vacuumPlanarSpatial_rawPolynomial VacuumPlanarSpatialJetWord
  rw [Fintype.sum_sigma, ← Finset.sum_filter]
  refine Eq.trans ?_ (Finset.sum_coe_sort _ _)
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [ExteriorAlgebra.ιMulti_apply, List.map_ofFn, smul_smul]
  rfl

/-- The ordered polynomial is linear in its finite raw coordinates. -/
theorem vacuumPlanarSpatial_rawPolynomial_add
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U B : Raw) :
    vacuumPlanarSpatial_rawPolynomial V cut ix (sourceRGRawAdd U B) =
      vacuumPlanarSpatial_rawPolynomial V cut ix U + vacuumPlanarSpatial_rawPolynomial V cut ix B := by
  unfold vacuumPlanarSpatial_rawPolynomial
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun y _ => by simp only [sourceRGRawAdd, mul_add, add_smul])

/-- The original local quadratic word contributes precisely its one
degree-two interaction at any complete cutoff containing degree two. -/
theorem vacuumPlanarSpatial_rawPolynomial_eq_quadratic
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw)
    (hcut : 2 ≤ cut) (hU : ∀ n (α : Fin n → JetLeg) (x : Fin n → Pt), n ≠ 2 → U n α x = 0) :
    vacuumPlanarSpatial_rawPolynomial V cut ix U =
      ((2 : ℕ).factorial : ℂ)⁻¹ • ∑ α : Fin 2 → JetLeg, ∑ x : Fin 2 → V,
        U 2 α (fun i => (x i).val) •
          ExteriorAlgebra.ιMulti ℂ 2 (fun i => vacuumPlanarSpatial_jetGenerator ix (α i,x i)) := by
  classical
  rw [vacuumPlanarSpatial_rawPolynomial_eq_degreeSum]
  rw [Finset.sum_eq_single_of_mem 2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hcut))]
  · rw [ite_eq_left ⟨le_rfl, by decide⟩]
    apply congrArg (((2 : ℕ).factorial : ℂ)⁻¹ • ·)
    let E := Equiv.arrowProdEquivProdArrow (Fin 2) (fun _ => JetLeg) (fun _ => ↥V)
    rw [← E.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  · intro n _ hn
    simp only [hU n _ _ hn, zero_smul, Finset.sum_const_zero, smul_zero, ite_self]

end TiltedIsing.Impl.RG.Packet3


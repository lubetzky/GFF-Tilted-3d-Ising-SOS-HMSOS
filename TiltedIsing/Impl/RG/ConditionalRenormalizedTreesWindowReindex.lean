-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection
import Mathlib.Tactic

/-! # Arbitrary physical output-window inclusions

These inclusions need not preserve the site order.
All comparisons take place in the fixed physical exterior algebra.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

theorem initialEndpoint_outputIndex_injective {d e : ℕ}
    (f : Fin d → Fin e) (hf : Function.Injective f) :
    Function.Injective (firstTreeOutputIndex f) := by
  intro i j hij
  by_cases hi : i.val < d <;> by_cases hj : j.val < d
  · simp only [firstTreeOutputIndex, dif_pos hi, dif_pos hj, Fin.mk.injEq] at hij
    have h := hf (Fin.ext hij)
    exact Fin.ext (congrArg (fun k : Fin d => k.val) h)
  · simp only [firstTreeOutputIndex, dif_pos hi, dif_neg hj, Fin.mk.injEq] at hij
    have h := (f ⟨i.val,hi⟩).isLt
    omega
  · simp only [firstTreeOutputIndex, dif_neg hi, dif_pos hj, Fin.mk.injEq] at hij
    have h := (f ⟨j.val,hj⟩).isLt
    omega
  · simp only [firstTreeOutputIndex, dif_neg hi, dif_neg hj, Fin.mk.injEq] at hij
    have h := hf (Fin.ext (Nat.add_left_cancel hij))
    have h' := congrArg Fin.val h
    apply Fin.ext
    dsimp at h'
    omega

/-- A site inclusion preserves physical occurrences without requiring
an increasing enumeration. -/
theorem initialEndpoint_output_inclusion
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hsite : ∀ i, sites' (f i).val = sites i.val) (j : Fin (2*d)) :
    firstTreeWindowOutput sites' e (firstTreeOutputIndex f j) =
      firstTreeWindowOutput sites d j := by
  by_cases h : j.val < d
  · simp [firstTreeOutputIndex, firstTreeWindowOutput, h, (f ⟨j.val,h⟩).isLt, hsite]
  · have hn : ¬ e + (f ⟨j.val-d,by omega⟩).val < e := by omega
    simp [firstTreeOutputIndex, firstTreeWindowOutput, h, hn, hsite]

/-- Restricting the finite coordinates and then embedding physically is
exactly projection of the large interaction onto the smaller window. -/
theorem initialEndpoint_windowGenerator_restrict
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hf : Function.Injective f) (hsite : ∀ i, sites' (f i).val = sites i.val) :
    (initialEndpoint_windowGeneratorMap sites d).comp (firstTreeOutputRestriction f) =
      (initialEndpoint_supportProjection (firstTreeWindowSupport sites d)).comp
        (initialEndpoint_windowGeneratorMap sites' e) := by
  apply (Pi.basisFun ℂ (Fin (2*e))).ext
  intro j
  simp only [LinearMap.comp_apply, initialEndpoint_windowGeneratorMap,
    Module.Basis.constr_basis]
  rw [Module.Basis.constr_apply_fintype]
  simp only [Pi.basisFun_equivFun, firstTreeOutputRestriction,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
  by_cases hj : ∃ i, firstTreeOutputIndex f i = j
  · obtain ⟨i,rfl⟩ := hj
    have hinj := initialEndpoint_outputIndex_injective f hf
    have hout := initialEndpoint_output_inclusion sites sites' f hsite i
    have hm : firstTreeWindowOutput sites d i ∈ firstTreeWindowSupport sites d :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [hout, initialEndpoint_supportProjection_single, if_pos hm]
    simp [hinj.eq_iff]
  · have hnot : firstTreeWindowOutput sites' e j ∉ firstTreeWindowSupport sites d := by
      rintro h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
      apply hj
      exact ⟨i, firstTreeWindowOutput_injective sites' e
        ((initialEndpoint_output_inclusion sites sites' f hsite i).trans hi)⟩
    rw [initialEndpoint_supportProjection_single, if_neg hnot]
    apply Finset.sum_eq_zero
    intro i _
    have hne : firstTreeOutputIndex f i ≠ j := fun h => hj ⟨i,h⟩
    simp [hne, Ne.symm hne]

/-- Equality of the actual complex finite interactions after projection,
including the sign of every nonincreasing site inclusion. -/
theorem initialEndpoint_windowInteraction_restrict
    (sites sites' : ℕ ≃ (ℤ × ℤ)) {d e : ℕ} (f : Fin d → Fin e)
    (hf : Function.Injective f) (hsite : ∀ i, sites' (f i).val = sites i.val)
    (z : Algebra e) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites d)
      (ExteriorAlgebra.map (firstTreeOutputRestriction f) z) =
      ExteriorAlgebra.map (initialEndpoint_supportProjection (firstTreeWindowSupport sites d))
        (ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites' e) z) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    initialEndpoint_windowGenerator_restrict sites sites' f hf hsite,
    ← ExteriorAlgebra.map_comp_map]
  rfl

end TiltedIsing.Impl.RG

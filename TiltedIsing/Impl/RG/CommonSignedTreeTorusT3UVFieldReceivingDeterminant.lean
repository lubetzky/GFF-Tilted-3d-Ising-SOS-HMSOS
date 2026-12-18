-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingDual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingAlternation
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! # Determinant extraction of the signed native receiving fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Test an exterior polynomial at one ordered word of native site
coordinates. The test is a determinant on the word's own degree. -/
@[expose] noncomputable def physicalT3UVFieldReceivingTest
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {d : ℕ} (z : Fin d → Fin 4 × Q[T]) : Algebra G.modes →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.liftAlternating (fun n =>
    if h : n = d then Matrix.detRowAlternating.compLinearMap
      (LinearMap.pi (fun i : Fin n => physicalT3UVAssignedSiteFunctional G (z (Fin.cast h i))))
    else 0)

/-- The ordered receiving test vanishes on all other exterior degrees. -/
theorem physicalT3_uvFieldReceivingTest_word_of_ne
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) {d n : ℕ}
    (z : Fin d → Fin 4 × Q[T]) (v : Fin n → GeneratorSpace G.modes) (h : n ≠ d) :
    physicalT3UVFieldReceivingTest G z (ExteriorAlgebra.ιMulti ℂ n v) = 0 := by
  rw [physicalT3UVFieldReceivingTest, ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg h]
  rfl

/-- On its own degree the ordered receiving test is the determinant of
the matrix of the individual dual site coefficients. -/
theorem physicalT3_uvFieldReceivingTest_word
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) {d : ℕ}
    (z : Fin d → Fin 4 × Q[T]) (v : Fin d → GeneratorSpace G.modes) :
    physicalT3UVFieldReceivingTest G z (ExteriorAlgebra.ιMulti ℂ d v) =
      (Matrix.of fun j i => physicalT3UVAssignedSiteFunctional G (z i) (v j)).det := by
  rw [physicalT3UVFieldReceivingTest, ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_pos rfl]
  rfl

private theorem uvReceivingDeterminant_sum
    {A : Type*} [Fintype A] [DecidableEq A] {d : ℕ} (z : Fin d → A) (c : (Fin d → A) → ℂ) :
    (∑ y : Fin d → A, c y * (Matrix.of (fun j i => if z i = y j then (1 : ℂ) else 0)).det) =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * c (z ∘ σ) := by
  have hprod (σ : Equiv.Perm (Fin d)) (y : Fin d → A) :
      (∏ i, if z i = y (σ i) then (1 : ℂ) else 0) =
        if y = z ∘ σ.symm then 1 else 0 := by
    by_cases h : y = z ∘ σ.symm
    · subst y
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ite_true, Finset.prod_const_one]
    · have hne : ∃ i, z i ≠ y (σ i) := by
        by_contra! hh
        apply h
        funext i
        simpa only [Equiv.apply_symm_apply, Function.comp_apply] using (hh (σ.symm i)).symm
      obtain ⟨i, hi⟩ := hne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), ite_eq_right h]
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.mul_sum, hprod]
  rw [Finset.sum_comm]
  calc
    _ = ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * c (z ∘ σ.symm) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_comm _ _
    _ = _ := by
      rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))]
      simp only [Equiv.inv_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.Perm.sign_symm]

/-- A complete receiving-word sum tested at a fixed ordered coordinate
recovers its signed permutation sum, with exactly the exterior
factorial multiplying the averaged coefficient. -/
theorem physicalT3_uvFieldReceivingTest_imageWords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    {d : ℕ} (z : Fin d → Fin 4 × Q[T]) (c : (Fin d → Fin 4 × Q[T]) → ℂ) :
    physicalT3UVFieldReceivingTest G z
      (∑ y : Fin d → Fin 4 × Q[T], c y • ExteriorAlgebra.ιMulti ℂ d (fun i =>
          physicalT3SiteGenerator G D (((y i).1, JetMultiIndex.zero), (y i).2))) =
      (d.factorial : ℂ) * physicalT3UVFieldAlternatingImageFibre c z := by
  simp only [map_sum, map_smul, physicalT3_uvFieldReceivingTest_word,
    physicalT3_uvAssignedSiteFunctional_site, smul_eq_mul]
  refine (uvReceivingDeterminant_sum z c).trans ?_
  rw [physicalT3UVFieldAlternatingImageFibre,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

end TiltedIsing.Impl.RG.Packet3

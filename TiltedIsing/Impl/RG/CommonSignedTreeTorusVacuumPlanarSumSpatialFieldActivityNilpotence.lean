-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledMap
public import TiltedIsing.Impl.Grassmann.Berezin
public import Mathlib.RingTheory.PowerSeries.Basic
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Nilpotence of the labelled exterior augmentation in activity series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries Reference.ExteriorNilpotent
open scoped RightActions

private theorem fieldActivityExterior_isNilpotent
    {n : ℕ} (q : PowerSeries (Algebra n))
    (h : ∀ i, ExteriorAlgebra.algebraMapInv (coeff i q) = (0 : ℂ)) : IsNilpotent q := by
  have hMem (r i : ℕ) : coeff i (q^r) ∈ augmentationFiltration ℂ (GeneratorSpace n) r := by
    induction r generalizing i with
    | zero =>
      by_cases hi : i = 0
      · subst i
        simpa only [pow_zero, coeff_zero_eq_constantCoeff, map_one] using
          (one_mem_augmentationFiltration_zero (K := ℂ) (M := GeneratorSpace n))
      · simp [pow_zero,coeff_one,hi]
    | succ r ih =>
      rw [pow_succ,coeff_mul]
      apply Submodule.sum_mem
      intro p _
      exact augmentationFiltration_mul_le r 1
        (Submodule.mul_mem_mul (ih p.1) (mem_augmentationFiltration_one (h p.2)))
  refine ⟨Module.finrank ℂ (GeneratorSpace n)+1, ?_⟩
  ext i
  have hi := hMem (Module.finrank ℂ (GeneratorSpace n)+1) i
  rw [augmentationFiltration_eq_bot (by omega), Submodule.mem_bot] at hi
  simpa only [map_zero] using hi

private theorem fieldActivity_isNilpotent_of_fst
    {B : Type*} [Ring B] [Algebra ℂ B] (q : PowerSeries (TrivSqZeroExt B B))
    (h : IsNilpotent (PowerSeries.map (TrivSqZeroExt.fstHom ℂ B B).toRingHom q)) :
    IsNilpotent q := by
  obtain ⟨r,hr⟩ := h
  have hq (i : ℕ) : (coeff i (q^r)).fst = 0 := by
    have he : PowerSeries.map (TrivSqZeroExt.fstHom ℂ B B).toRingHom (q^r) = 0 := by
      rw [map_pow]
      exact hr
    simpa only [coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.fstHom_apply] using congrArg (coeff i) he
  refine ⟨r*2, ?_⟩
  rw [pow_mul, pow_two]
  apply PowerSeries.ext
  intro i
  rw [coeff_mul,map_zero]
  apply Finset.sum_eq_zero
  intro p _
  apply TrivSqZeroExt.ext <;> simp [hq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

/-- An activity series whose labelled exterior augmentation vanishes has
a nilpotent power. Its coefficients may have arbitrary activity orders. -/
theorem vacuumPlanarSpatial_labelledActivity_isNilpotent_of_augmentationZero
    {n : ℕ} (q : PowerSeries (VacuumPlanarSpatialLabelledJet (Algebra n)))
    (h : PowerSeries.map (vacuumPlanarSpatial_labelledAlgMap
      (ExteriorAlgebra.algebraMapInv : Algebra n →ₐ[ℂ] ℂ)).toRingHom q = 0) :
    IsNilpotent q := by
  apply fieldActivity_isNilpotent_of_fst
  apply fieldActivity_isNilpotent_of_fst
  apply fieldActivityExterior_isNilpotent
  intro i
  have hi := congrArg (fun p : PowerSeries (VacuumPlanarSpatialLabelledJet ℂ) =>
    (coeff i p).fst.fst) h
  simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, TrivSqZeroExt.fstHom_apply] at hi ⊢
  change ExteriorAlgebra.algebraMapInv (coeff i q).fst.fst = (0 : ℂ) at hi ⊢
  exact hi

end TiltedIsing.Impl.RG.Packet3


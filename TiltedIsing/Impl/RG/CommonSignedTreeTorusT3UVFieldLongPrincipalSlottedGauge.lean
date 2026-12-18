-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPhysicalReceiver
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionSlottedIdentity

/-! # Reciprocal field units on the two ordered receiving columns -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- On a slotted emitter, scaling the exterior lifts by reciprocal constants
commutes with the two Gaussian maps and leaves a single scalar on its column. -/
theorem uvFieldSection_slottedReceive_eq_of_reciprocalUnits
    {d n m : ℕ} (B₀ W₀ : Fin d → Fin n → ℂ) (B W : Fin n → Fin m → ℂ)
    (R : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) (u : ℂ) (p : Fin d × Fin 2) :
    let f := firstStepGaussianLinearGeneratorMap B₀ W₀
    let L := firstStepGaussianLinearGeneratorMap B W
    let L' := firstStepGaussianLinearGeneratorMap (fun i j => u * B i j) (fun i j => u⁻¹ * W i j)
    (R.comp L').comp f (physicalTorusOuterWordVector p) =
      (if p.2 = 0 then u⁻¹ else u) • (R.comp L).comp f (physicalTorusOuterWordVector p) := by
  intro f L L'
  by_cases hp : p.2 = 0
  · simp only [LinearMap.comp_apply, physicalTorusOuterWordVector, hp, ite_true, f, L, L',
      firstStepGaussianLinearGeneratorMap_white, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]
  · simp only [LinearMap.comp_apply, physicalTorusOuterWordVector, hp, ite_false, f, L, L',
      firstStepGaussianLinearGeneratorMap_black, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]

/-- The reciprocal gauge removes the physical exterior field units from
the masked slotted receiver, with the same inverse and same emitters. -/
theorem uvFieldSection_gaugedSlottedReceive_eq_of_liftWeights
    {d n m : ℕ} {V : Finset Pt} (ix : Fin m ≃ JetLeg × V)
    (pF : Fin 2 → ℝ × ℝ) (B₀ W₀ : Fin d → Fin n → ℂ)
    (bulkB bulkW : Fin n → V → ℂ) (R : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)
    (u : ℂ) (hu : u ≠ 0) (p : Fin d × Fin 2) (q : Fin (2*m))
    (active : Prop) [Decidable active] :
    let B v := vacuumPlanarSpatial_sectionLiftWeights V ix pF 0 (fun i z => v * bulkB i z)
    let W v := vacuumPlanarSpatial_sectionLiftWeights V ix pF 1 (fun i z => v * bulkW i z)
    let f := firstStepGaussianLinearGeneratorMap B₀ W₀
    let recv v w := ((R.comp (firstStepGaussianLinearGeneratorMap (B v) (W w))).comp f)
      (physicalTorusOuterWordVector p) q
    (if p.2 = 0 then u else u⁻¹) * (if active then recv u u⁻¹ else 0) =
      if active then recv 1 1 else 0 := by
  intro B W f recv
  have hB (v : ℂ) (i : Fin n) (j : Fin m) : B v i j = v * B 1 i j := by
    simp only [B, vacuumPlanarSpatial_sectionLiftWeights, one_mul, Finset.mul_sum,
      mul_ite, mul_zero, mul_assoc]
  have hW (v : ℂ) (i : Fin n) (j : Fin m) : W v i j = v * W 1 i j := by
    simp only [W, vacuumPlanarSpatial_sectionLiftWeights, one_mul, Finset.mul_sum,
      mul_ite, mul_zero, mul_assoc]
  have h : recv u u⁻¹ = (if p.2 = 0 then u⁻¹ else u) * recv 1 1 := by
    simpa only [recv, f, funext (fun i => funext (hB u i)),
      funext (fun i => funext (hW u⁻¹ i)), Pi.smul_apply, smul_eq_mul] using
      congrFun (uvFieldSection_slottedReceive_eq_of_reciprocalUnits B₀ W₀ (B 1) (W 1) R u p) q
  by_cases ha : active
  · simp only [ite_eq_left ha, h, ← mul_assoc]
    by_cases hp : p.2 = 0
    · simp only [ite_eq_left hp, mul_inv_cancel₀ hu, one_mul]
    · simp only [ite_eq_right hp, inv_mul_cancel₀ hu, one_mul]
  · simp only [ite_eq_right ha, mul_zero]

end TiltedIsing.Impl.RG.Packet3

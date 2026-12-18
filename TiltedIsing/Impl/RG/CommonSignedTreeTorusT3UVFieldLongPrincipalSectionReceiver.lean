-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionReceivingFactors
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldExteriorWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalSectionInverse
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionReceivingFactors
import Mathlib.Tactic

/-! # Coordinates of the actual ordered slotted section receiver -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer

/-- Read the slotted principal receiver on all jet labels as the two colour-specific
matrix products. The outer gauge is included through the two embedding matrices. -/
theorem uvFieldSection_slottedReceiver_eq_colourProducts
    {V : Finset Pt} {d n m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (B₀ W₀ : Matrix (Fin d) (Fin n) ℂ) (B W : Matrix (Fin n) (Fin m) ℂ)
    (RB RW : Matrix (Fin m) (Fin m) ℂ) (p : Fin d × Fin 2) (u : JetLeg × V) :
    let f := firstStepGaussianLinearGeneratorMap B₀ W₀
    let L := firstStepGaussianLinearGeneratorMap B W
    let R := firstStepGaussianLinearGeneratorMap RB RW
    ((R.comp L).comp f) (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u) =
      if (p.2 = 0 ↔ u.1.1.val % 2 ≠ 0) then
        if p.2 = 0 then (W₀ * W * RW) p.1 (ix.symm u)
        else (B₀ * B * RB) p.1 (ix.symm u)
      else 0 := by
  classical
  intro f L R
  have hLf : L.comp f = firstStepGaussianLinearGeneratorMap (B₀ * B) (W₀ * W) :=
    vacuumPlanarSpatial_emittedColourMap_comp B₀ W₀ B W
  have hcomp : (R.comp L).comp f = R.comp (L.comp f) := LinearMap.comp_assoc _ _ _
  rw [hcomp, hLf]
  simpa only [LinearMap.comp_apply, Matrix.mul_apply, R] using
    uvFieldSection_colourMap_coordinate ix u (B₀ * B) (W₀ * W) RB RW p

/-- The ordered receiver preserves a weighted row budget through section absorption.
The jet diagonal in the outgoing readout is the one used to normalize the inverse. -/
theorem uvFieldSection_slottedReceiver_weightedRow_le_of_lift_and_inverse
    {V : Finset Pt} {d n m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (B₀ W₀ : Matrix (Fin d) (Fin n) ℂ) (B W : Matrix (Fin n) (Fin m) ℂ)
    (AB AW : Matrix (Fin m) (Fin m) ℂ)
    (z : Fin d → Pt) (diag : Fin m → ℂ) (hd : ∀ j, diag j ≠ 0)
    {a M N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N)
    (hB : ∀ i j, (B₀ * B) i j ≠ 0 → diag j = 1)
    (hW : ∀ i j, (W₀ * W) i j ≠ 0 → diag j = 1) :
    let D := Matrix.diagonal diag
    let D' := Matrix.diagonal (fun j => (diag j)⁻¹)
    let place j := (ix j).2.val
    let w := firstIntegrationSpatialWeight a
    (∀ i, ∑ j, w (z i - place j) * ‖(B₀ * B) i j‖ ≤ M) →
    (∀ i, ∑ j, w (z i - place j) * ‖(W₀ * W) i j‖ ≤ M) →
    (∀ i, ∑ j, w (place i - place j) * ‖(D' * AB * D)⁻¹ i j‖ ≤ N) →
    (∀ i, ∑ j, w (place i - place j) * ‖(D' * AW * D)⁻¹ i j‖ ≤ N) →
    let f := firstStepGaussianLinearGeneratorMap B₀ W₀
    let L := firstStepGaussianLinearGeneratorMap B W
    let R := firstStepGaussianLinearGeneratorMap
      (AB⁻¹ : Matrix (Fin m) (Fin m) ℂ) (AW⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    ∀ p : Fin d × Fin 2, ∑ j,
      w (z p.1 - place j) *
        (‖((R.comp L).comp f) (physicalTorusOuterWordVector p)
          (uvResidualSectionSlot ix (ix j))‖ * ‖diag j‖) ≤ M * N := by
  classical
  intro D D' place w hBM hWM hBN hWN f L R p
  have hCases (A : Matrix (Fin m) (Fin m) ℂ) (E : Matrix (Fin d) (Fin m) ℂ)
      (hE : ∀ i j, E i j ≠ 0 → diag j = 1)
      (hEM : ∀ i, ∑ j, w (z i - place j) * ‖E i j‖ ≤ M)
      (hEN : ∀ i, ∑ j, w (place i - place j) * ‖(D' * A * D)⁻¹ i j‖ ≤ N) :
      ∑ j, w (z p.1 - place j) * (‖(E * A⁻¹) p.1 j‖ * ‖diag j‖) ≤ M * N := by
    have hprod : E * A⁻¹ * D = E * (D' * A * D)⁻¹ :=
      uvSection_lift_mul_inverse_mul_diagonal diag hd A E hE
    calc
      _ = ∑ j, w (z p.1 - place j) * ‖(E * A⁻¹ * D) p.1 j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : (E * A⁻¹ * D) p.1 j = (E * A⁻¹) p.1 j * diag j :=
          Matrix.mul_diagonal diag (E * A⁻¹) p.1 j
        rw [he, norm_mul]
      _ ≤ _ := by
        rw [hprod]
        exact (uvSection_weightedMul_row_le z place place E (D' * A * D)⁻¹ ha hEN p.1).trans
          (mul_le_mul_of_nonneg_right (hEM p.1) hN)
  have hcoord (j : Fin m) :
      ((R.comp L).comp f) (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix (ix j)) =
        if (p.2 = 0 ↔ (ix j).1.1.val % 2 ≠ 0) then
          if p.2 = 0 then (W₀ * W * AW⁻¹) p.1 j else (B₀ * B * AB⁻¹) p.1 j
        else 0 := by
    simpa only [Equiv.symm_apply_apply] using
      uvFieldSection_slottedReceiver_eq_colourProducts ix B₀ W₀ B W AB⁻¹ AW⁻¹ p (ix j)
  by_cases hp : p.2 = 0
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hCases AW (W₀ * W) hW hWM hWN)
    rw [hcoord j, ite_eq_left hp]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, zero_mul, mul_zero]
      exact mul_nonneg (firstIntegrationSpatialWeight_pos _ _).le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hCases AB (B₀ * B) hB hBM hBN)
    rw [hcoord j, ite_eq_right hp]
    split_ifs
    · exact le_rfl
    · simp only [norm_zero, zero_mul, mul_zero]
      exact mul_nonneg (firstIntegrationSpatialWeight_pos _ _).le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatColumn
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant

/-! # Weighted rows for the transformed moving columns

All retained stencils, including exceptional and identity columns, use
a three-shift bound in the shortest quotient distance (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem movingWeightedNorm_translate_le
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (a : ℝ) (ha : 0 ≤ a) (f : (HexCoord ⧸ Γ) → ℂ) (b : HexCoord) :
    firstStepTorusWeightedNorm Γ a (fun x => f (x + (b : HexCoord ⧸ Γ))) ≤
      firstIntegrationSpatialWeight a (-b) * firstStepTorusWeightedNorm Γ a f := by
  let π := QuotientAddGroup.mk' Γ
  let weight (x : HexCoord ⧸ Γ) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ x))
  have hweight (x : HexCoord ⧸ Γ) :
      weight x ≤ firstIntegrationSpatialWeight a (-b) * weight (x + π b) := by
    obtain ⟨z, hz, hr⟩ := infraredTorusDistance_attained Γ (x + π b)
    have hpre : π (z + -b) = x := by
      change π z = x + π b at hz
      simp only [map_add, map_neg, hz, add_neg_cancel_right]
    have hd := infraredTorusDistance_le_lift Γ (z + -b)
    change infraredTorusDistance Γ (π (z + -b)) ≤ _ at hd
    rw [hpre] at hd
    calc
      weight x ≤ firstIntegrationSpatialWeight a (z + -b) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) ha)
      _ ≤ firstIntegrationSpatialWeight a z * firstIntegrationSpatialWeight a (-b) :=
        firstIntegrationSpatialWeight_add_le a ha z (-b)
      _ = _ := by unfold weight firstIntegrationSpatialWeight; rw [hr, mul_comm]
  change (∑ x, weight x * ‖f (x + π b)‖) ≤ firstIntegrationSpatialWeight a (-b) * ∑ x, weight x * ‖f x‖
  calc
    _ ≤ ∑ x, firstIntegrationSpatialWeight a (-b) * (weight (x + π b) * ‖f (x + π b)‖) := by
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hweight x) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      apply Fintype.sum_equiv (Equiv.addRight (π b))
      intro x
      rfl

/-- The moving weighted column is bounded by three translates of its
underlying moving row. The same estimate applies to the fast and
external multipliers. -/
theorem torusFirstTrees_movingFatPatchColumn_weightedMass_le
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (j : Fin n) (m : ℝ × ℝ → ℂ) (a : ℝ) (ha : 0 ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let M := torusFirstStepModeQuotientEquiv T
    let z := torusFirstTreesFatColumnCentre S j
    let A := torusEntropyPatches_actualBerezinPatchKernel T w y
    let row := torusFirstStepMovingPeriodicRow T y m
    firstStepTorusWeightedNorm Γ a (fun x => ∑ i, rgTorusPatchMatrix S A i j *
      (torusFirstStepModeGauge y * row (x + M z - M (S.black i).val.1))) ≤
      3 * Real.exp a * firstStepTorusWeightedNorm Γ a row := by
  classical
  intro Γ M z A row
  let weight (x : HexCoord ⧸ Γ) := Real.exp (a * Real.sqrt (infraredTorusDistance Γ x))
  let b (d : Fin 3) := torusFirstStepModeCoordinates (honeycombOffset d)
  let π := QuotientAddGroup.mk' Γ
  have hshift (d : Fin 3) : M (honeycombOffset d : HexCoord ⧸ rgPeriodLattice T.basis) = π (b d) :=
    torusFirstStepModeQuotientEquiv_mk T _
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hrow (x : HexCoord ⧸ Γ) :
      ‖∑ i, rgTorusPatchMatrix S A i j *
        (torusFirstStepModeGauge y * row (x + M z - M (S.black i).val.1))‖ ≤
        ∑ d : Fin 3, ‖row (x + π (b d))‖ := by
    have h := torusFirstTrees_fatPatchColumn_norm_le_displacementStencil S w y hy
      (fun q => torusFirstStepModeGauge y * row (M q)) (M.symm x + z) j
    simpa only [A, z, map_add, map_sub, AddEquiv.apply_symm_apply, add_sub_cancel_right,
      norm_mul, hg, one_mul, hshift] using h
  have hsize (d : Fin 3) : firstIntegrationSpatialWeight a (-b d) ≤ Real.exp a := by
    fin_cases d <;>
      simp [b, torusFirstStepModeCoordinates, honeycombOffset, firstIntegrationSpatialWeight,
        momentumNorm, ha]
  have hmass : 0 ≤ firstStepTorusWeightedNorm Γ a row := by
    unfold firstStepTorusWeightedNorm
    exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ x, weight x * ∑ d : Fin 3, ‖row (x + π (b d))‖ := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (hrow x) (Real.exp_nonneg _)
    _ = ∑ d : Fin 3, firstStepTorusWeightedNorm Γ a (fun x => row (x + π (b d))) := by
      simp only [firstStepTorusWeightedNorm, weight, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _d : Fin 3, Real.exp a * firstStepTorusWeightedNorm Γ a row := by
      apply Finset.sum_le_sum
      intro d _
      exact (movingWeightedNorm_translate_le Γ a ha row (b d)).trans
        (mul_le_mul_of_nonneg_right (hsize d) hmass)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

end TiltedIsing.Impl.RG

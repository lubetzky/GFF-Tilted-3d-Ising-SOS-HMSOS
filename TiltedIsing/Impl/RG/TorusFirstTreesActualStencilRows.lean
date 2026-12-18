-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
public import TiltedIsing.Impl.RG.TorusFirstTreesFatStencil
import Mathlib.Tactic

/-! # Common contraction row for selected torus columns

An active black column is based at a white position. The same
symmetric row therefore pays both geometrical colours at each endpoint
and all three incoming offsets (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- One padded displacement term in the contraction row. -/
noncomputable def torusFirstTreesStencilDisplacement (Γ : AddSubgroup HexCoord)
    (a : ℝ) (g : HexCoord ⧸ Γ → ℂ) (u q : HexCoord ⧸ Γ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (a * torusFirstTreesQuotientEdgeCost Γ q 0) * ‖g (q + u)‖)

/-- Symmetric common row for both ordinary and selected contraction
endpoints, including two geometrically white centres. -/
noncomputable def torusFirstTreesStencilEdge (Γ : AddSubgroup HexCoord)
    (a : ℝ) (g : HexCoord ⧸ Γ → ℂ) (x y : QuotientHexVertex Γ) : ℝ≥0∞ :=
  ∑ r : Fin 3,
    (torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r) (x.1 - y.1) +
      torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r) (y.1 - x.1))

theorem torusFirstTrees_stencilEdge_comm (Γ : AddSubgroup HexCoord)
    (a : ℝ) (g : HexCoord ⧸ Γ → ℂ) (x y : QuotientHexVertex Γ) :
    torusFirstTreesStencilEdge Γ a g x y = torusFirstTreesStencilEdge Γ a g y x := by
  simp only [torusFirstTreesStencilEdge, add_comm]

private theorem displacement_row_le (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (a : ℝ) (ha : 0 ≤ a) (g : HexCoord ⧸ Γ → ℂ) (u : HexCoord ⧸ Γ)
    (hu : infraredTorusDistance Γ u ≤ 1) :
    (∑ q, torusFirstTreesStencilDisplacement Γ a g u q) ≤
      ENNReal.ofReal (Real.exp (a * Real.sqrt 2) * firstStepTorusWeightedNorm Γ a g) := by
  unfold torusFirstTreesStencilDisplacement firstStepTorusWeightedNorm
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [← Equiv.sum_comp (Equiv.addRight u) (fun q =>
    Real.exp (a * Real.sqrt 2) * (Real.exp (a * Real.sqrt (infraredTorusDistance Γ q)) * ‖g q‖))]
  apply Finset.sum_le_sum
  intro q _
  change Real.exp (a * torusFirstTreesQuotientEdgeCost Γ q 0) * ‖g (q + u)‖ ≤ _
  have hd := torusFirstTrees_quotientDistance_add_le Γ (q + u) (-u)
  rw [add_neg_cancel_right, torusFirstTrees_quotientDistance_neg] at hd
  have hdist : torusFirstTreesQuotientEdgeCost Γ q 0 ≤
      Real.sqrt 2 + Real.sqrt (infraredTorusDistance Γ (q + u)) := by
    unfold torusFirstTreesQuotientEdgeCost
    rw [sub_zero]
    have hn := infraredTorusDistance_nonneg Γ (q + u)
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hn,
      mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (infraredTorusDistance Γ (q + u)))]
  rw [← mul_assoc, ← Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist ha))
    (norm_nonneg _)

private theorem direction_distance_le_one (Γ : AddSubgroup HexCoord) (r : Fin 3) :
    infraredTorusDistance Γ (honeycombOffset r : HexCoord ⧸ Γ) ≤ 1 := by
  refine (infraredTorusDistance_le_lift Γ (honeycombOffset r)).trans ?_
  fin_cases r <;> norm_num [honeycombOffset, momentumNorm]

/-- The symmetric row has a finite fixed multiple of the ordinary
covariance norm, uniformly in the torus and its phases. -/
theorem torusFirstTrees_stencilEdge_row_le (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (a : ℝ) (ha : 0 ≤ a) (g : HexCoord ⧸ Γ → ℂ) (x : QuotientHexVertex Γ) :
    (∑' y, torusFirstTreesStencilEdge Γ a g x y) ≤
      12 * ENNReal.ofReal (Real.exp (a * Real.sqrt 2) * firstStepTorusWeightedNorm Γ a g) := by
  rw [tsum_fintype]
  unfold torusFirstTreesStencilEdge
  rw [Finset.sum_comm]
  have hrow (r : Fin 3) :
      (∑ y : QuotientHexVertex Γ,
        (torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r) (x.1 - y.1) +
          torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r) (y.1 - x.1))) =
      4 * ∑ q, torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r) q := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    let f := torusFirstTreesStencilDisplacement Γ a g (honeycombOffset r)
    have h₁ : (∑ i, f (x.1 - i)) = ∑ q, f q := Equiv.sum_comp (Equiv.subLeft x.1) f
    have h₂ : (∑ i, f (i - x.1)) = ∑ q, f q := Equiv.sum_comp (Equiv.subRight x.1) f
    change 2 * (∑ i, f (x.1 - i)) + 2 * (∑ i, f (i - x.1)) = 4 * ∑ q, f q
    rw [h₁, h₂]
    ring
  simp_rw [hrow]
  calc
    _ ≤ ∑ _r : Fin 3, 4 * ENNReal.ofReal
        (Real.exp (a * Real.sqrt 2) * firstStepTorusWeightedNorm Γ a g) := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left (displacement_row_le Γ a ha g (honeycombOffset r)
        (direction_distance_le_one Γ r)) bot_le
    _ = _ := by norm_num [nsmul_eq_mul, ← mul_assoc]

/-- The physical absolute selected entry pays the source geometric
weight in the fixed symmetric row. -/
theorem torusFirstTrees_selectedContraction_le_stencilEdge
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (hy : ∀ r, ‖twist r‖ = 1)
    (g : HexCoord ⧸ rgPeriodLattice T.basis → ℂ)
    (a : ℝ) (x y : QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin n) (hypos : y.1 = torusFirstTreesFatColumnCentre S j) :
    ENNReal.ofReal (Real.exp (a * torusFirstTreesQuotientEdgeCost (rgPeriodLattice T.basis) x.1 y.1) *
      ‖∑ i, rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w twist) i j *
        g (x.1 - (S.black i).val.1)‖) ≤
      torusFirstTreesStencilEdge (rgPeriodLattice T.basis) a g x y := by
  have h := torusFirstTrees_fatPatchColumn_norm_le_displacementStencil S w twist hy g x.1 j
  rw [← hypos] at h
  apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)).trans
  unfold torusFirstTreesStencilEdge torusFirstTreesStencilDisplacement
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply Finset.sum_le_sum
  intro r _
  unfold torusFirstTreesQuotientEdgeCost
  rw [sub_zero]
  exact le_self_add

/-- A fixed planar bound pays the actual fast contraction after
selected-column transformation, uniformly in the finite quotient and
the physical orientation phases. -/
theorem torusFirstTrees_actualStencilEdge_row_le {T : RGTorusShape}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x : HexCoord => firstIntegrationSpatialWeight a x *
      ‖firstIntegrationFastKernel D.cutoff x‖))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' z, torusFirstTreesStencilEdge (rgPeriodLattice T.basis) a
      (torusFirstStepActualFastPhysicalValue D.cutoff y) x z) ≤
      12 * ENNReal.ofReal (Real.exp (a * Real.sqrt 2)) *
        ENNReal.ofReal (firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff)) := by
  let Γ := rgPeriodLattice T.basis
  let g := torusFirstStepActualFastPhysicalValue (T := T) D.cutoff y
  have h := torusFirstStep_actualFastPhysical_row_le (T := T) D y a ha hf x
  rw [torusFirstTrees_kernelEdge_row_eq] at h
  unfold torusFirstTreesKernelDisplacementWeight at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
  change ENNReal.ofReal (firstStepTorusWeightedNorm Γ a g) ≤ _ at h
  apply (torusFirstTrees_stencilEdge_row_le Γ a ha g x).trans
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h bot_le

end TiltedIsing.Impl.RG

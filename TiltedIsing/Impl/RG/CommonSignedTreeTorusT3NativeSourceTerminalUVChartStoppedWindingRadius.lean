-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRooted
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! # Shrinking the signed winding bound on the source disc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped BigOperators

private theorem rootedSource_differentiableOn_radial
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {R b : ℝ} (hR : 0 ≤ R) (Y : CoefficientRgFiniteSource E) (hY : ‖Y‖ ≤ R)
    (row : PhysicalT3RootedSourceIndex E I → B)
    (hBudget : PhysicalT3RootedSourceBudget R b row) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' i, physicalT3RootedSourceTerm row (z • Y) i)
      (Metric.ball 0 1) := by
  have hSum : Summable (fun i : PhysicalT3RootedSourceIndex E I => R ^ (i.1 + 1) * ‖row i‖) :=
    summable_of_sum_le (fun _ => mul_nonneg (pow_nonneg hR _) (norm_nonneg _)) hBudget
  refine Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => physicalT3RootedSourceTerm row (z • Y) i) hSum ?_ Metric.isOpen_ball ?_
  · intro i
    have h (z : ℂ) : physicalT3RootedSourceTerm row (z • Y) i =
        (∏ p, z * Y (i.2.1 p)) • row i := rfl
    simp only [h]
    exact ((Differentiable.fun_finsetProd fun p _ => differentiable_id.mul
      (differentiable_const (Y (i.2.1 p)))).smul (differentiable_const (row i))).differentiableOn
  · intro i z hz
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hAmp : ‖z • Y‖ ≤ R := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz'.le).trans hY
    exact physicalT3_rootedSourceTerm_norm_weight row hAmp i

/-- Shrinking the amplitude disc reduces the signed winding estimate by
the same factor. Each rooted series starts in positive order, so the
complex radial difference vanishes at the centre of the disc. -/
theorem physicalT3_rootedSource_winding_shrink_of_disc
    {E : Finset CoefficientRgEdge}
    {I J : (m : ℕ) → (Fin (m + 1) → E) → Type*}
    {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {R b₁ b₂ D θ : ℝ} (hR : 0 ≤ R) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (t : PhysicalT3RootedSourceIndex E I → B) (p : PhysicalT3RootedSourceIndex E J → B)
    (L : B →L[ℂ] V)
    (ht : PhysicalT3RootedSourceBudget R b₁ t) (hp : PhysicalT3RootedSourceBudget R b₂ p)
    (hDefect : ∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ R →
      ‖L (∑' i, physicalT3RootedSourceTerm t Y i) -
        L (∑' i, physicalT3RootedSourceTerm p Y i)‖ ≤ D)
    (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ θ * R) :
    ‖L (∑' i, physicalT3RootedSourceTerm t X i) -
      L (∑' i, physicalT3RootedSourceTerm p X i)‖ ≤ θ * D := by
  let z₀ : ℂ := θ
  let Y : CoefficientRgFiniteSource E := z₀⁻¹ • X
  have hz₀ : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hz : ‖z₀‖ = θ := by simp [z₀, abs_of_pos hθ]
  have hY : ‖Y‖ ≤ R := by
    rw [show Y = z₀⁻¹ • X from rfl, norm_smul, norm_inv, hz]
    exact (inv_mul_le_iff₀ hθ).mpr hX
  let f (z : ℂ) :=
    L (∑' i, physicalT3RootedSourceTerm t (z • Y) i) -
      L (∑' i, physicalT3RootedSourceTerm p (z • Y) i)
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (L.differentiable.comp_differentiableOn
      (rootedSource_differentiableOn_radial hR Y hY t ht)).sub
    (L.differentiable.comp_differentiableOn
      (rootedSource_differentiableOn_radial hR Y hY p hp))
  have ht₀ (i : PhysicalT3RootedSourceIndex E I) : physicalT3RootedSourceTerm t 0 i = 0 := by
    simp [physicalT3RootedSourceTerm, Finset.prod_const, zero_pow (Nat.succ_ne_zero _)]
  have hp₀ (i : PhysicalT3RootedSourceIndex E J) : physicalT3RootedSourceTerm p 0 i = 0 := by
    simp [physicalT3RootedSourceTerm, Finset.prod_const, zero_pow (Nat.succ_ne_zero _)]
  have hf₀ : f 0 = 0 := by simp only [f, zero_smul, ht₀, hp₀, tsum_zero, map_zero, sub_zero]
  have hMaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) D) := by
    intro z hz
    rw [hf₀, mem_closedBall_zero_iff]
    apply hDefect
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hz).le).trans hY
  have hzBall : z₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz.trans_lt hθ₁)
  have hRhs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hMaps hzBall
  have hCenter : z₀ • Y = X := smul_inv_smul₀ hz₀ X
  simpa only [hf₀, dist_zero_right, div_one, hz, f, hCenter, mul_comm D θ] using hRhs

end TiltedIsing.Impl.RG.Packet3

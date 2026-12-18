-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
import TiltedIsing.Impl.RG.ReferencePlanarSampledRow
import Mathlib.Tactic

/-! # Pinned mass of a sampled prepared word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

private def unpinSampledWord (n : ℕ) : Position × (Fin n → Position) ≃ (Fin (n + 1) → Position) where
  toFun p i := Fin.cons (α := fun _ => Position) 0 p.2 i - p.1
  invFun x := (-x 0, fun i => x i.succ - x 0)
  left_inv := by
    rintro ⟨t, x⟩
    apply Prod.ext
    · simp
    · funext i
      simp
  right_inv := by
    intro x
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- At a fixed valence, the absolutely summed mass of the pinned
zero-jet interpolation of one ordered word costs one sampling row
per occurrence. The word may have fractional cell sites and their
locations do not affect this bound. -/
theorem printedPreparedSampledWord_pinnedMass :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j n : ℕ)
      (y : Fin (n + 1) → Momentum),
      (∑' p : Position × (Fin n → Position),
        ∏ i, ‖shellInverseFourierInterpolation
          (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
          (y i + rgIntegerDisplacement p.1 -
            rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 p.2 i))‖ₑ) ≤
        ENNReal.ofReal C ^ (n + 1) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := jetCircularSampling_row_bound
  refine ⟨C, hC, ?_⟩
  intro D j n y
  let d := chartCellSamplingRadius D j
  let f (i : Fin (n + 1)) (x : Position) :=
    ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
      (y i - rgIntegerDisplacement x)‖ₑ
  have hf (i : Fin (n + 1)) : (∑' x, f i x) ≤ ENNReal.ofReal C := by
    simpa only [f, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using
      hrow 0 d le_rfl (chartCellSamplingRadius_pos D j).le
        (chartCellSamplingRadius_pos D j) (chartCellSamplingRadius_lt D j).le
        0 le_rfl hc.le (y i)
  have h := referencePlanar_tsum_pi_prod_le (n + 1) f (fun _ => ENNReal.ofReal C) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← (unpinSampledWord n).tsum_eq (fun x : Fin (n + 1) → Position => ∏ i, f i (x i))] at h
  refine le_trans (le_of_eq (tsum_congr fun p => ?_)) h
  apply Finset.prod_congr rfl
  intro i _
  have he :
      y i + rgIntegerDisplacement p.1 - rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 p.2 i) =
        y i - rgIntegerDisplacement ((unpinSampledWord n) p i) := by
    apply Prod.ext <;>
      simp [rgIntegerDisplacement, unpinSampledWord] <;> ring
  change ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d) _‖ₑ = f i _
  rw [he]

/-- An absolutely summable family of placed point words of a fixed
degree keeps finite mass after pinning their independently sampled
cell positions. The original position and word coefficient are retained
on one index. -/
theorem printedPreparedSampledPoints_pinnedMass_of_pointMass
    {P : Type*} (D : InfraredShellData) (j n : ℕ)
    (y : P → Fin (n + 1) → Momentum) (c : P → ℂ)
    (hc : Summable fun p => ‖c p‖) :
    (∑' v : P × (Position × (Fin n → Position)), ‖c v.1‖ₑ *
      ∏ i, ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius D j))
        (y v.1 i + rgIntegerDisplacement v.2.1 -
          rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 v.2.2 i))‖ₑ) < ⊤ := by
  obtain ⟨C, _, hrow⟩ := printedPreparedSampledWord_pinnedMass
  rw [ENNReal.tsum_prod']
  simp only [ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum fun p => mul_le_mul' le_rfl (hrow D j n (y p))).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  apply ENNReal.mul_lt_top ?_ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  simp only [← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun p => norm_nonneg (c p)) hc]
  exact ENNReal.ofReal_lt_top

/-- The pinned sampled rows of an actual prepared child have finite
joint mass at each incoming valence. The inherited placements and point
choices use the original D4 majorant. -/
theorem printedPreparedSampledChild_pinnedMass
    (D : InfraredShellData) (a : ℝ) (j d : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (z : ℝ) (x : Position) (α : Fin (2 * (d + 1)) → Fin 4) :
    let F (p : τ.Positions j) := (τ.words a j s x p).flatMap (prepareWord z)
    let N := 2 * d + 1
    let P := {p : (Σ p, TreeWordPointIndex (F p)) // ((F p.1).get p.2.1).1 = d}
    let leg (p : P) (i : Fin (N + 1)) : Leg :=
      (p.val.2.2 (Fin.cast (by have h := p.property; dsimp only [N]; omega) i)).val
    let y (p : P) (i : Fin (N + 1)) := chartChargeCoordinate
      (α (Fin.cast (by dsimp only [N]; omega) i)) (leg p i).1
    (∑' v : P × (Position × (Fin N → Position)), ‖v.1.val.2.coefficient‖ₑ *
      ∏ i, ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff (chartCellSamplingRadius D (j + 1)))
        (y v.1 i + rgIntegerDisplacement v.2.1 -
          rgIntegerDisplacement (Fin.cons (α := fun _ => Position) 0 v.2.2 i))‖ₑ) < ⊤ := by
  intro F N P leg y
  let c (p : P) := p.val.2.coefficient
  have hc : Summable (fun p : P => ‖c p‖) :=
    (τ.preparedPointCoefficient_summable a j s hZ hD z x).comp_injective Subtype.val_injective
  exact printedPreparedSampledPoints_pinnedMass_of_pointMass D (j + 1) N y c hc

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedFatThresholds
import Mathlib.Tactic

/-! # Numerical reserves for the marked first-step estimate -/

public section
namespace TiltedIsing.Impl.Transfer

open Filter TiltedIsing.Impl.RG
open scoped Topology

/-- For a fixed positive pressure and chart radius, the marked fat entropy and
traversal losses fit inside the pressure margin at large temperature and torus
scale. The constants are selected before temperature and torus. -/
theorem witnessMarked_numericalMargins {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (p radius : ℝ) (hp : 0 < p) (hr : 0 < radius) :
    ∃ s u a : ℝ, 0 < s ∧ 0 < u ∧ 0 < a ∧ 2 * s ≤ radius ∧
      u + 6 * s ≤ p / 16 ∧
      ∀ᶠ β : ℝ in atTop, marked.epsilonMarked β ≤ p / 16 ∧
        ∃ N : ℕ, ∀ T : RGTorusShape, N ≤ T.scale →
          Real.exp (marked.epsilonMarked β + D.shapeConstant / (T.scale : ℝ)) *
            Real.exp (-(p / 2) + 12 * s + 2 * u) ≤ Real.exp (-2 * a) := by
  let t := min radius p / 1024
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t ≤ radius / 1024 := by dsimp [t]; gcongr; exact min_le_left _ _
  have htp : t ≤ p / 1024 := by dsimp [t]; gcongr; exact min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (D.shapeConstant / (p / 16))
  refine ⟨t, t, t, ht, ht, ht, ?_, ?_, ?_⟩
  · linarith
  · linarith
  filter_upwards [(tendsto_order.1 marked.epsilonMarked_tendsto_zero).2 (p / 16) (by positivity)] with β hε
  refine ⟨hε.le, N, ?_⟩
  intro T hT
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hlarge : D.shapeConstant / (p / 16) < (T.scale : ℝ) :=
    hN.trans_le (by exact_mod_cast hT)
  have hshape : D.shapeConstant / (T.scale : ℝ) < p / 16 := by
    apply (div_lt_iff₀ hscale).2
    have h := (div_lt_iff₀ (show 0 < p / 16 by positivity)).1 hlarge
    nlinarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith


/-- The marked thin-node geometric ratio tends to zero for any fixed
activity and traversal constants. -/
theorem witnessMarked_thinMargin_eventually {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (L s u a : ℝ) :
    ∀ᶠ β : ℝ in atTop,
      D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
        Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a) := by
  have hlim : Tendsto (fun β : ℝ => Real.exp (-D.c₀ * Real.rpow β (3 / 10))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul_atTop D.c₀_pos)
    convert h using 1 <;> ext β <;> simp [Function.comp_def]
  have hlim' : Tendsto (fun β : ℝ =>
      D.C₀ * (Real.exp (-D.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
        Real.exp (12 * s + 2 * u))) atTop (𝓝 0) := by
    simpa using ((hlim.mul_const (L ^ 2)).mul_const (Real.exp (12 * s + 2 * u))).const_mul D.C₀
  filter_upwards [(tendsto_order.1 hlim').2 (Real.exp (-2 * a)) (Real.exp_pos _)] with β hβ
  exact hβ.le

end TiltedIsing.Impl.Transfer

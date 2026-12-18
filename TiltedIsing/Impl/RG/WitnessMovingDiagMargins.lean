-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedNumericalMargins
public import TiltedIsing.Impl.Transfer.WitnessMarkedFatThresholds
public import TiltedIsing.Impl.RG.CoefficientRgMarkedEnvelopeStatement
import Mathlib.Tactic

/-! # Marked margins on the diagonal slices (ports of `witnessMarked_numericalMargins`,
`witnessMarked_thinMargin_eventually`, `witnessMarkedFatness_eventually`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical

/-- `witnessMarked_numericalMargins` on the diagonal slices: the constants and the threshold `N`
precede `β`, the family shape constant replaces the slice shape constant, and the marked rate is
that of `(m.slice β)`. -/
theorem witnessMarked_numericalMargins_diag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (m : CoefficientRgMarkedEnvelopeFamily F)
    (p radius : ℝ) (hp : 0 < p) (hr : 0 < radius) :
    ∃ s u a : ℝ, 0 < s ∧ 0 < u ∧ 0 < a ∧ 2 * s ≤ radius ∧
      u + 6 * s ≤ p / 16 ∧
      ∃ N : ℕ, ∀ᶠ β : ℝ in atTop, (m.slice β).epsilonMarked β ≤ p / 16 ∧
        ∀ T : RGTorusShape, N ≤ T.scale →
          Real.exp ((m.slice β).epsilonMarked β + F.shapeConstant / (T.scale : ℝ)) *
            Real.exp (-(p / 2) + 12 * s + 2 * u) ≤ Real.exp (-2 * a) := by
  let t := min radius p / 1024
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t ≤ radius / 1024 := by dsimp [t]; gcongr; exact min_le_left _ _
  have htp : t ≤ p / 1024 := by dsimp [t]; gcongr; exact min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (F.shapeConstant / (p / 16))
  refine ⟨t, t, t, ht, ht, ht, ?_, ?_, N, ?_⟩
  · linarith
  · linarith
  filter_upwards [(tendsto_order.1 m.epsilonMarked_tendsto_zero).2 (p / 16) (by positivity)] with β hε
  refine ⟨hε.le, ?_⟩
  intro T hT
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hlarge : F.shapeConstant / (p / 16) < (T.scale : ℝ) :=
    hN.trans_le (by exact_mod_cast hT)
  have hshape : F.shapeConstant / (T.scale : ℝ) < p / 16 := by
    apply (div_lt_iff₀ hscale).2
    have h := (div_lt_iff₀ (show 0 < p / 16 by positivity)).1 hlarge
    nlinarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- `witnessMarked_thinMargin_eventually` on the diagonal slices, with the family constants
`F.C₀, F.c₀`. -/
theorem witnessMarked_thinMargin_eventually_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (L s u a : ℝ) :
    ∀ᶠ β : ℝ in atTop,
      F.C₀ * (Real.exp (-F.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
        Real.exp (12 * s + 2 * u)) ≤ Real.exp (-2 * a) := by
  have hlim : Tendsto (fun β : ℝ => Real.exp (-F.c₀ * Real.rpow β (3 / 10))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul_atTop F.c₀_pos)
    convert h using 1 <;> ext β <;> simp [Function.comp_def]
  have hlim' : Tendsto (fun β : ℝ =>
      F.C₀ * (Real.exp (-F.c₀ * Real.rpow β (3 / 10)) * L ^ 2 *
        Real.exp (12 * s + 2 * u))) atTop (𝓝 0) := by
    simpa using ((hlim.mul_const (L ^ 2)).mul_const (Real.exp (12 * s + 2 * u))).const_mul F.C₀
  filter_upwards [(tendsto_order.1 hlim').2 (Real.exp (-2 * a)) (Real.exp_pos _)] with β hβ
  exact hβ.le

/-- `witnessMarkedFatness_eventually` on the diagonal slices. -/
theorem witnessMarkedFatness_eventually_diag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (m : CoefficientRgMarkedEnvelopeFamily F)
    (ε₀ R₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∀ᶠ β : ℝ in atTop, (m.slice β).epsilonMarked β ≤ ε₀ ∧ R₀ ≤ (m.slice β).markedRadius β := by
  filter_upwards [(tendsto_order.1 m.epsilonMarked_tendsto_zero).2 ε₀ hε₀,
    m.markedRadius_tendsto_top.eventually_ge_atTop R₀] with β hε hR
  exact ⟨hε.le, hR⟩

end TiltedIsing.Impl.RG.Weak51

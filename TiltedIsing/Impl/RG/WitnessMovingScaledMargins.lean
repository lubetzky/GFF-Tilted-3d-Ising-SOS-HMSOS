-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertionNode
import Mathlib.Tactic

/-! # Marked insertion margins with the exponent recorded

Copy of `generalFamilyIndexedMarkedMargins`
(`TiltedIsing/Impl/RG/GeneralFamilyIndexedMarkedMargins.lean`) whose proof sets
`a = min radius p / 1024`; the equation is added to the conclusion. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge
open scoped Topology

/-- At a common positive pressure floor and chart-radius bound, the
thin support count, fat support entropy and marked-fat radius are
controlled on the actual temperature slice with shared constants. -/
theorem generalFamilyIndexedMarkedMargins_scaled
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (p radius L : ℝ) (hp : 0 < p) (hr : 0 < radius)
    (epsilonCap radiusFloor : ℝ) (heps : 0 < epsilonCap) :
    ∃ s u a : ℝ, 0 < s ∧ 0 < u ∧ 0 < a ∧ s = min radius p / 1024 ∧ a = min radius p / 1024 ∧ 2*s ≤ radius ∧ u+6*s ≤ p/16 ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange,
        (m.slice β).epsilonMarked β ≤ min epsilonCap (p/16) ∧
        radiusFloor ≤ (m.slice β).markedRadius β ∧
        (F.D.slice β).C₀ * (Real.exp (-(F.D.slice β).c₀ * Real.rpow β (3/10)) *
          L^2 * Real.exp (12*s+2*u)) ≤ Real.exp (-2*a) ∧
        ∃ N : ℕ, ∀ T : RGTorusShape, N ≤ T.scale →
          Real.exp ((m.slice β).epsilonMarked β + (F.D.slice β).shapeConstant / (T.scale : ℝ)) *
            Real.exp (-(p/2)+12*s+2*u) ≤ Real.exp (-2*a) := by
  let t := min radius p / 1024
  have ht : 0 < t := by dsimp [t]; positivity
  have htr : t ≤ radius / 1024 := by dsimp [t]; gcongr; exact min_le_left _ _
  have htp : t ≤ p / 1024 := by dsimp [t]; gcongr; exact min_le_right _ _
  obtain ⟨N,hN⟩ := exists_nat_gt (F.D.shapeConstant / (p/16))
  let rate (β : ℝ) := Real.exp (-F.D.c₀ * Real.rpow β (3/10))
  have hlim : Tendsto rate atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/10)).const_mul_atTop F.D.c₀_pos)
    simpa [rate,Function.comp_def,neg_mul] using h
  have hK : Tendsto (fun β => max 1 F.D.C₀ * (rate β * L^2 * Real.exp (12*t+2*t)))
      atTop (𝓝 0) := by
    simpa using ((hlim.mul_const (L^2)).mul_const (Real.exp (12*t+2*t))).const_mul (max 1 F.D.C₀)
  have hsmall := (tendsto_order.1 hK).2 (Real.exp (-2*t)) (Real.exp_pos _)
  have hε := (tendsto_order.1 m.epsilonMarked_tendsto_zero).2
    (min epsilonCap (p/16)) (lt_min heps (by positivity))
  have hR := tendsto_atTop.1 m.markedRadius_tendsto_top radiusFloor
  refine ⟨t,t,t,ht,ht,ht,rfl,rfl,by linarith,by linarith,?_⟩
  filter_upwards [hsmall,hε,hR,eventually_ge_atTop (0 : ℝ)] with β hβsmall hβε hβR hβnonneg
  intro hβ
  refine ⟨hβε.le,hβR,?_,N,?_⟩
  · have hrpow : 0 ≤ Real.rpow β (3/10) := Real.rpow_nonneg hβnonneg _
    have hrate : Real.exp (-(F.D.slice β).c₀ * Real.rpow β (3/10)) ≤ rate β := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (F.D.c₀_bound β hβ)) hrpow
    have hfactor : 0 ≤ Real.exp (-(F.D.slice β).c₀ * Real.rpow β (3/10)) *
        L^2 * Real.exp (12*t+2*t) := by positivity
    calc
      _ ≤ max 1 F.D.C₀ * (Real.exp (-(F.D.slice β).c₀ * Real.rpow β (3/10)) *
          L^2 * Real.exp (12*t+2*t)) :=
        mul_le_mul_of_nonneg_right ((F.D.C₀_bound β hβ).trans (le_max_right _ _)) hfactor
      _ ≤ max 1 F.D.C₀ * (rate β * L^2 * Real.exp (12*t+2*t)) := by gcongr
      _ ≤ _ := hβsmall.le
  · intro T hT
    have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hlarge : F.D.shapeConstant / (p/16) < (T.scale : ℝ) :=
      hN.trans_le (by exact_mod_cast hT)
    have hshape : (F.D.slice β).shapeConstant / (T.scale : ℝ) < p/16 := by
      apply (div_lt_iff₀ hscale).2
      have h := (div_lt_iff₀ (show 0 < p/16 by positivity)).1 hlarge
      have hbound := F.D.shapeConstant_bound β hβ
      nlinarith
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [hβε.le.trans (min_le_right epsilonCap (p/16))]

end TiltedIsing.Impl.RG.Weak51


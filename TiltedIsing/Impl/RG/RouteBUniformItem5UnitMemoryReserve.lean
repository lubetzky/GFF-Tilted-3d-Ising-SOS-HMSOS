-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMemory

import Mathlib.Tactic

/-! # Uniform reserve for the two unit memory constants -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A bound on the memory coefficient fixes the activity radius before the
allocation mass and birth constants. Those constants enter only the two
majorants propagated by the recurrence. -/
theorem item5UnitMemory_reserve_at_uniform_cap_of_unary
    {T K : ENNReal} (hT : T < ⊤) (hK : K < ⊤)
    {cΓ b lam U S Tcap : ℝ} (hcΓ : 0 ≤ cΓ) (hlam : 0 ≤ lam)
    (hU : 0 ≤ U) (hS : 0 ≤ S) (hTcap : T.toReal ≤ Tcap)
    (hUnary : T.toReal * ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) ≤
      ((2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 4) :
    let gap := (2 : ℝ) ^ (-(3 / 4 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ))
    let ε := gap / (4 * (1 + Tcap * (2 * lam * U)))
    0 < ε ∧ ∃ E ET : ℝ, S ≤ E ∧ S ≤ ET ∧
      ∀ δ, 0 ≤ δ → δ ≤ ε → ∀ tag : Bool,
        let cap := ENNReal.ofReal (if tag then ET else E)
        ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap +
          T * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) * cap +
            ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
              else ENNReal.ofReal (2 * lam * (U * δ) * E)) +
              K ^ 3 * item5SourceAllocationCount lam 0)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * cap := by
  intro gap ε
  have hTcap₀ := ENNReal.toReal_nonneg.trans hTcap
  have hSlope := mul_le_mul_of_nonneg_right hTcap (by positivity : 0 ≤ 2 * lam * U)
  let slopeCap := Tcap * (2 * lam * U)
  have hSlopeCap : 0 ≤ slopeCap := by unfold slopeCap; positivity
  let unary := (2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b
  let slope := T.toReal * (2 * lam * U)
  let forcing := (K ^ 3 * item5SourceAllocationCount lam 0).toReal
  have hgap : 0 < gap := sub_pos.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have hu : 0 ≤ unary := mul_nonneg (by norm_num) (item5SourceUnaryCost_nonneg hcΓ)
  have hs : 0 ≤ slope := by unfold slope; positivity
  have hf : 0 ≤ forcing := ENNReal.toReal_nonneg
  let E := max S (2 * T.toReal * forcing / gap)
  let ET := max S (2 * T.toReal * (2 * lam * E + forcing) / gap)
  have hE : 0 ≤ E := hS.trans (le_max_left ..)
  have hET : 0 ≤ ET := hS.trans (le_max_left ..)
  refine ⟨by change 0 < gap / (4 * (1 + slopeCap)); positivity,
    E, ET, le_max_left .., le_max_left .., ?_⟩
  intro δ hδ hδε tag cap
  have hdiag : T.toReal * (unary + 2 * lam * U * δ) ≤ gap / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (1 + slopeCap))).mp
      (show δ ≤ gap / (4 * (1 + slopeCap)) from hδε)
    have h' := mul_le_mul_of_nonneg_right (show slope ≤ slopeCap from hSlope) hδ
    change T.toReal * unary ≤ gap / 4 at hUnary
    rw [mul_add, ← mul_assoc T.toReal (2 * lam * U) δ]
    change T.toReal * unary + slope * δ ≤ gap / 2
    nlinarith only [h, h', hUnary, hδ]
  have hF (tag : Bool) : T.toReal * ((if tag then 2 * lam * E else 0) + forcing) ≤
      gap * (if tag then ET else E) / 2 := by
    cases tag
    · simp only [Bool.false_eq_true, ite_false, zero_add]
      have h := (div_le_iff₀ hgap).mp (show 2 * T.toReal * forcing / gap ≤ E from le_max_right ..)
      linarith only [h, mul_comm E gap]
    · simp only [ite_true]
      have h := (div_le_iff₀ hgap).mp
        (show 2 * T.toReal * (2 * lam * E + forcing) / gap ≤ ET from le_max_right ..)
      linarith only [h, mul_comm ET gap]
  let V := if tag then ET else E
  let branch := if tag then 2 * lam * (U * δ * ET + E) else 2 * lam * (U * δ) * E
  have hV : 0 ≤ V := by cases tag <;> assumption
  have hb : 0 ≤ branch := by cases tag <;> simp only [branch, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hforcing : K ^ 3 * item5SourceAllocationCount lam 0 < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top hK) (item5SourceAllocationCount_lt_top _ _)
  have hbranch : (if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
      else ENNReal.ofReal (2 * lam * (U * δ) * E)) = ENNReal.ofReal branch := by cases tag <;> rfl
  rw [hbranch, ← ENNReal.ofReal_toReal hforcing.ne, ← ENNReal.ofReal_toReal hT.ne]
  change ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * ENNReal.ofReal V +
    ENNReal.ofReal T.toReal * (ENNReal.ofReal unary * ENNReal.ofReal V +
      (ENNReal.ofReal branch + ENNReal.ofReal forcing)) ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ))),
    ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_add hb hf,
    ← ENNReal.ofReal_add (mul_nonneg hu hV) (add_nonneg hb hf),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show cap = ENNReal.ofReal V from rfl,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)))]
  apply ENNReal.ofReal_le_ofReal
  have he : unary * V + (branch + forcing) =
      (unary + 2 * lam * U * δ) * V + ((if tag then 2 * lam * E else 0) + forcing) := by
    cases tag <;> simp only [branch, V, Bool.false_eq_true, ite_false, ite_true, zero_add] <;> ring
  rw [he, mul_add, ← mul_assoc T.toReal]
  have hd := mul_le_mul_of_nonneg_right hdiag hV
  have hfv := hF tag
  change T.toReal * ((if tag then 2 * lam * E else 0) + forcing) ≤ gap * V / 2 at hfv
  unfold gap at *
  linarith only [hd, hfv]

end TiltedIsing.Impl.RG.Packet3

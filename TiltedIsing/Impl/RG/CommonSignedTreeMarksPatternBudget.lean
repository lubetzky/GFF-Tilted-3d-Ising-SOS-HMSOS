-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootedSelection
import Mathlib.Tactic

/-! # Linear smallness of the actual pattern activity -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3 Weak51 Filter
open scoped BigOperators ENNReal NNReal

private theorem parameterNorm_le_physical (y : PhysicalChartParameter) :
    ‖y‖ ≤ physicalChartParameterNorm y := by
  have h (v a b : ℝ) (hv : 0 ≤ v) : v ≤ Real.sqrt (v^2 + a^2 + b^2) :=
    (Real.sqrt_sq hv).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b]))
  simp only [Prod.norm_def, max_le_iff, physicalChartParameterNorm]
  exact ⟨h _ _ _ (norm_nonneg _),
    by simpa only [add_comm, add_left_comm, add_assoc] using
      h ‖y.2.1‖ ‖y.1‖ ‖y.2.2‖ (norm_nonneg _),
    by simpa only [add_comm, add_left_comm, add_assoc] using
      h ‖y.2.2‖ ‖y.1‖ ‖y.2.1‖ (norm_nonneg _)⟩

/-- On the selected trajectory the pattern activity is simultaneously
linear in temperature activity and source radius, and uniformly small
on a common positive subdisc. -/
theorem correctionPattern_smallActivity_of_packet4
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {support κF : Pos}
    (S : Selection F W support) {R : ℝ≥0} (hR : 0 < R) (hPacket : Packet4 S κF R)
    (a c X : Pos) (ha : a.val ≤ S.a.val) (hc : 2 * c.val * Real.exp 1 ≤ 16 / S.ε.val)
    (hs : S.s.val ≤ 1) :
    ∃ (A : Pos) (r : ℝ≥0), 0 < r ∧ r ≤ R ∧
      Along S fun d T => ∀ ρ : ℝ≥0, ρ ≤ r →
        A.val * (d + (ρ : ℝ)) ≤ X.val ∧ ∀ root : FieldOccurrence,
          (∑' p : CorrectionPattern, if root ∈ correctionPatternSupport p then
            correctionPatternActivity T a c ρ p *
              rootedTreeExpWeight (ENNReal.ofReal 1) (correctionPatternSupport p) else 0) ≤
            ENNReal.ofReal (A.val * (d + (ρ : ℝ))) := by
  obtain ⟨M, _, _, _, hm⟩ := hPacket.2
  let L : ℝ := (∑ n ∈ Finset.range 5, ((Fintype.card JetLeg : ℝ) * c.val)^n) *
    Real.exp (4 * (a.val + 1)) * 6
  have hL : 0 ≤ L := by dsimp [L]; positivity [c.property]
  let A : Pos := ⟨2 + L * M.val + S.B.val * Real.exp 2,
    by positivity [M.property, S.B.property]⟩
  let sourceFactor : ℝ≥0 := ⟨Real.exp 2, Real.exp_nonneg 2⟩
  have hsourceFactor : 0 < sourceFactor := Real.exp_pos 2
  have hsourceFactor₁ : 1 ≤ sourceFactor := Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
  let rX : ℝ≥0 := ⟨X.val / (2 * A.val), by positivity [X.property, A.property]⟩
  have hrX : 0 < rX := div_pos X.property (mul_pos (by norm_num) A.property)
  let r := min (R / sourceFactor) rX
  have hr : 0 < r := lt_min (div_pos hR hsourceFactor) hrX
  have hrR : r ≤ R := (min_le_left _ _).trans (div_le_self (zero_le : 0 ≤ R) hsourceFactor₁)
  refine ⟨A, r, hr, hrR, ?_⟩
  have hcold := (tendsto_order.1 (firstBulkRate_tendsto_zero S.B.val S.q.val S.q.property)).2
    rX.val (by exact_mod_cast hrX)
  filter_upwards [hm, hcold] with β hM hCold
  intro ht t i sites ρ hρ
  let T := run S β ht t i sites
  let d := coefficientRgMovingScale S.B.val S.q.val β
  have hd : 0 ≤ d := mul_nonneg S.B.property.le (Real.exp_nonneg _)
  have hsmall (v : ℝ) (hv : v ≤ rX.val) : A.val * v ≤ X.val / 2 := by
    change v ≤ X.val / (2 * A.val) at hv
    have h := (le_div_iff₀ (mul_pos (by norm_num) A.property)).mp hv
    linarith only [h]
  have hρX : (ρ : ℝ) ≤ rX.val := by exact_mod_cast (hρ.trans (min_le_right _ _))
  refine ⟨by linarith only [hsmall d hCold.le, hsmall (ρ : ℝ) hρX], fun root => ?_⟩
  let ρWide := ρ * sourceFactor
  have hwide : ρWide ≤ R := (le_div_iff₀ hsourceFactor).mp (hρ.trans (min_le_left _ _))
  have hseed := (hM ht t i sites).2.2.2.2.2.1 R le_rfl
  have hy := (parameterNorm_le_physical T.parameter.val).trans (hM ht t i sites).2.1
  have hscale : T.outer.shell.dStar.val = S.s.val :=
    congrArg Subtype.val (S.P.chart i T.parameter).1
  have hnorm := correctionPattern_rootedActivity_le_of_reserve T a c
    (by norm_num : (0 : ℝ) ≤ 1) ha hc (ρ := ρ) (ρWide := ρWide) hR hwide
    (by change _ ≤ (ρ : ℝ) * Real.exp 2; norm_num) root
  refine hnorm.trans ?_
  have hcomp : ((∑ n ∈ Finset.range 5, ((Fintype.card JetLeg : ℝ) * c.val)^n) *
      Real.exp (4 * (a.val + 1)) * (2 * T.outer.shell.dStar.val + 4)) * ‖T.parameter.val‖ ≤
        L * (M.val * d) := by
    refine mul_le_mul ?_ hy (norm_nonneg _) hL
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs]) (by positivity [c.property])
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hwide' : (ρWide : ℝ) ≤ R := by exact_mod_cast hwide
  have hratio : (ρWide : ℝ) / R ≤ 1 := (div_le_one hR').mpr hwide'
  refine (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hcomp))
    (mul_le_mul_of_nonneg_left hseed bot_le)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (ρWide : ℝ) / R),
    ← ENNReal.ofReal_add hd (by positivity [M.property]),
    ← ENNReal.ofReal_add (by positivity [M.property]) (by positivity [S.B.property])]
  apply ENNReal.ofReal_le_ofReal
  have hmD := mul_le_mul_of_nonneg_right hratio hd
  have he : ((ρWide : ℝ) / R) * (S.B.val * R) = S.B.val * (ρ : ℝ) * Real.exp 2 := by
    change ((ρ : ℝ) * Real.exp 2 / R.val) * (S.B.val * R.val) = _
    field_simp [hR'.ne']
  rw [mul_add, he]
  change d + L * (M.val * d) + ((ρWide : ℝ) / R * d +
    S.B.val * (ρ : ℝ) * Real.exp 2) ≤ A.val * (d + (ρ : ℝ))
  have hratioD : (ρWide : ℝ) / R * d ≤ d := by simpa only [one_mul] using hmD
  refine (add_le_add le_rfl (add_le_add hratioD le_rfl)).trans ?_
  have hsum :
      (d + L * (M.val * d) + (d + S.B.val * (ρ : ℝ) * Real.exp 2)) +
          ((2 + L * M.val) * (ρ : ℝ) + (S.B.val * Real.exp 2) * d) =
        A.val * (d + (ρ : ℝ)) := by
    dsimp only [A]
    generalize (ρ : ℝ) = x
    ring
  rw [← hsum]
  exact le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (by positivity [M.property]) (NNReal.coe_nonneg ρ))
    (mul_nonneg (mul_nonneg S.B.property.le (Real.exp_nonneg 2)) hd))

end TiltedIsing.Impl.RG.P188

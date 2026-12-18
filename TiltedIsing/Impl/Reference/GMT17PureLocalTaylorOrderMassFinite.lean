-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderReadoutLimit
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPrefixBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderVacuumMass
import Mathlib.Tactic

/-! # Absolute mixed-order summability of the actual correction-free restart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The positive-scale mass required by the signed regrouping is finite
on one small coupling interval, uniformly over terminal scales and
admissible periods. The hypothesis on the pure-local ratios is the
one supplied by the construction induction. -/
theorem taylorCorrectionFreeMixedOrderMassFinite_of_smallRatios
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a → ∀ k : ℕ, ∀ {L : ℝ},
      (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N → L ≤ N*(Real.pi/c0) →
      (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      P.TaylorCorrectionFreeMixedOrderMassFinite c0 t L N k := by
  obtain ⟨κmax,hκmax,hpre⟩ := P.orderedTaylorHistoryOrder_prefix_mass_of_smallRatios c0 hc
  let κ := κmax/2
  have hκ : κ ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax,(half_lt_self hκmax).le⟩
  obtain ⟨ρ₁,hρ₁,hpre⟩ := hpre κ hκ
  obtain ⟨ρ₂,ε,hρ₂,hε,hsum⟩ := P.summable_taylorJet_mixedLog_of_supportMass c0 hc
  let ρ := max ρ₁ ρ₂
  have hρ : 0 < ρ := zero_lt_one.trans_le (hρ₁.trans (le_max_left _ _))
  obtain ⟨a₀,D,ha₀,hD,hpre⟩ := hpre ρ (le_max_left _ _)
  let a := min a₀ (min 1 (ε/(D+ρ^4)))
  have ha : 0 < a := lt_min ha₀ (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨a,ha,?_⟩
  intro t ht k L hL N hN hm hz
  let z := P.pureLocalScalarRatio c0 t
  let δ := D*t^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have ht₁ : |t| ≤ 1 := ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htε : |t| * (D+ρ^4) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (ht.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : δ + |t| * ρ^4 ≤ ε := by
    have ht₂ : t^2 ≤ |t| := by
      nlinarith only [sq_abs t, mul_le_mul_of_nonneg_left ht₁ (abs_nonneg t)]
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_left ht₂ hD.le,htε]
  intro j hj _ S
  have hLj : (2 : ℝ)^j ≤ L := (pow_le_pow_right₀ (by norm_num) hj).trans hL
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^j).trans_le hLj
  have hP := hpre t (ht.trans_le (min_le_left _ _)) j hLj hN hm z
    (fun i hi => hz i (hi.trans hj))
  obtain ⟨M,hM0,hMe,hM,hMb⟩ := P.orderedTaylorHistoryOrder_input_supportMass c0 L N j z t δ hδ hκ.1.le hρ hP
  refine hsum ρ (le_max_right _ _) κ hκ.1.le (z j) ((hz j hj).trans (by norm_num))
    j hLp hN hm _ M hM0 hMe (fun U => (hM U).le) ?_ S
  intro g
  exact (hMb g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)))

end TiltedIsing.Impl.Reference.GMT20Parameters

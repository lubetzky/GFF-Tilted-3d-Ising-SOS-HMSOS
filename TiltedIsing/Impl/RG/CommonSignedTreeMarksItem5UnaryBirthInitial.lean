-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceInitial

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Complete shell-zero unary birth on the original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- For the initial unary birth the two incoming divisors are both one.
The residual-entry birth uses the same paid endpoint cutoff, with zero
mass if an untouched ordinary endpoint is required. -/
theorem sourceWickUnary_initialBirth_env_of_admissible
    {b ρ Cend c₁ cΓ M : ℝ} (hb : 0 < b) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide Cz Cs δ η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide → b ≤ bWide → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
      let A := X.sourceWickAddresses Y 0 true
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (item5RelativeOccurrenceRow A (T.wick X Y 0 true m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b (infraredScale D.shell 0)
        (infraredScale D.shell 1)) (if tag then 0 else ENNReal.ofReal (Cₘ * a 0)) := by
  let S := ENNReal.ofReal (32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)
  let E := ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ (m + 1))
  let cap := ENNReal.ofReal (193 / 96) * S * E
  have hE : E < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))
  have hcap : cap < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hE
  refine ⟨cap.toReal + 1, by positivity, ?_⟩
  intro D P Q J F tags κ κWide τ bWide Cz Cs δ η aIn a hκ hτ hwide hbb hsmall hP hQ hPQ
    X Y A T keep tag
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let s := infraredScale D.shell 0
  have hX : (X.history 0).2 = 0 := hP.1
  have hY : (Y.history 0).2 = 0 := hQ.1
  have hκWide : κ ≤ κWide := by linarith
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hEP : item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b s ρ ≤
      ENNReal.ofReal Cend :=
    (sourceEndpoint_le_of_degree _ hb.le hbb hs).trans hQ.2.2.2.2.2.1
  have hPred := X.initialSourceOccurrence_env_of_endpointMass hQ.2.2.2.2.1 hκ hb.le hρ hτ
    hwide m F (keep tag) hEP
  have hpaired : X.paired 0 = P.oldPair 0 := by
    have h : X.paired 0 = rescalePairing (P.oldPair 0) (1 + (P.history 0).2) := rfl
    simpa only [hP.1, add_zero, item5_rescalePairing_one] using h
  have hPrim : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    have h := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using h
  obtain ⟨G⟩ := hPrim
  have hControl : JetKernelTreeShellControl (X.paired 0) κ s c₁ (‖1 + (X.history 0).2‖ * cΓ) := by
    rw [hpaired, hX, add_zero, norm_one, one_mul]
    exact G.lowerRate hκ hκWide
  have hres : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b) ≤ 4 / 5 := by
    have hr : (25 / 18 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hi : 1 / Real.sqrt 2 ≤ (18 / 25 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hX, add_zero, norm_one, mul_one]
    linarith only [hi, hdegree]
  have hRatio := Item5PrimitivePrefix.sourceWickUnary_ratio_env_of_shellControl
    P.toPrimitive Q.toPrimitive 0 m F w hκ hb
    (by change _ ≤ ‖1 + (X.history 0).2‖; rw [hX, add_zero, norm_one]; norm_num)
    (by change _ ≤ ‖1 + (Y.history 0).2‖; rw [hY, add_zero, norm_one]; norm_num)
    (by change ‖1 + (X.history 0).2‖ ≤ _; rw [hX, add_zero, norm_one]; norm_num)
    hres hControl hPred
  have hzero : ‖(Y.history 0).2 - (X.history 0).2‖ = 0 := by rw [hX, hY, sub_zero, norm_zero]
  have hRatio₀ := hRatio.of_le (cap := 0) (fun _ _ => le_rfl) (by
    change ENNReal.ofReal (18 * ‖(Y.history 0).2 - (X.history 0).2‖) * _ ≤ 0
    simp only [hzero, mul_zero, ENNReal.ofReal_zero, zero_mul, le_refl])
  have hCov := sourceWickUnary_covariance_initial_env_of_admissible P Q m J F tags hκ hτ hwide
    hb hbb hΓ hM hρ hdegree hsmall hP hQ hPQ tag
  refine (hRatio₀.add hCov).of_le (fun u i => ?_) ?_
  · let child := X.sourceWickMarkKind Y 0 true (i.1.atAnchor 0) i.2 = .child
    let row := item5RelativeOccurrenceRow A (T.wick X Y 0 true m) F w κ b s (infraredScale D.shell 1) u i
    change row ≤ (if child then row else 0) + (if ¬child then row else 0)
    by_cases h : child <;> simp [h]
  · cases tag with
    | true => simp
    | false =>
      change 0 + ENNReal.ofReal ((193 / 96) * a 0) * S * E ≤ ENNReal.ofReal ((cap.toReal + 1) * a 0)
      rw [zero_add, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 193 / 96)]
      have he : ENNReal.ofReal (193 / 96) * ENNReal.ofReal (a 0) * S * E = cap * ENNReal.ofReal (a 0) := by
        unfold cap
        ac_rfl
      rw [he, ENNReal.ofReal_mul (by positivity : 0 ≤ cap.toReal + 1)]
      apply mul_le_mul_left
      exact (le_of_eq (ENNReal.ofReal_toReal hcap.ne).symm).trans
        (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

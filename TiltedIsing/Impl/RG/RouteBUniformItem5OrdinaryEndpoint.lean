-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointWickSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryEstimate
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInheritedStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5Trim

/-! # The ordinary initial endpoint switch through the first fixed trim -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The actual ordinary endpoint switch at the original cutoff, through
the first fixed sampler. The tagged carry and unary mass vanish, and
the branching part retains the required untouched endpoint activity. -/
theorem physical_addressRemainderChange_ordinary_initialEndpoint_le_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ℝ, 0 < C ∧ ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ)
        (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ η q aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → κ + 12 * τ ≤ κWide →
        (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → 0 ≤ q →
        D.sampler.Valid D.shell 1 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let X := P.toPrimitive
        let Y := X.replaceBefore Q.toPrimitive 0
        let t := infraredScale D.shell 1
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        ∀ tag : Bool, Item5OrdinaryRow.mass
          (fun r => (X.addressRemainderChange Y 1 r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b t t ≤
          ENNReal.ofReal (C * (if tag then q else 1) * aIn) := by
  obtain ⟨cap, hcap, htrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk b c₁ cΓ M hb h₁ hΓ hM hdegree
  obtain ⟨T, hT, htrim⟩ := htrim κ hκ hk
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let B := 2 * (c₁ / cΓ)
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨T * (4 + U + B), by positivity, ?_⟩
  intro A D P Q J F tags κWide τ bWide ρ Cend Cz Cs δ η q aIn a hτ hwide hrate hbb
    hδ hδ₁ hsmall hq hvalid hP hQ hPQ hPT hQT X Y t keep tag
  let s := infraredScale D.shell 0
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let R (r : Item5OrdinaryRow) := (X.addressRemainderChange Y 0 r.slot).cutoffMass F w
  let W (r : Item5OrdinaryRow) :=
    (X.addressFieldMarks Y 0 r.slot (X.addressRemainder 0) (Y.addressRemainder 0)
      (X.addressRemainderChange Y 0)).cutoffMass F w
  let act := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hact' : (if tag then q else δ) ≤ act := by cases tag <;> simp [act, hδ₁]
  have ha := hPQ.1
  have hb₀ := zero_le_one.trans hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hh : X.history 0 = Y.history 0 := by simp [Y, Item5PrimitivePrefix.replaceBefore]
  have hp : X.paired 0 = Y.paired 0 := by simp [Y, Item5PrimitivePrefix.replaceBefore]
  have hy : (Y.history 0).2 = 0 := (congrArg Prod.snd hh.symm).trans hP.1
  have hfirst : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    have h := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
    cases hl : D.loc <;> simpa only [KernelChart.item5ShellControl, hl] using h
  obtain ⟨S⟩ := hfirst
  have hκW : κ ≤ κWide := (le_add_of_nonneg_right (by positivity : 0 ≤ 12 * τ)).trans hwide
  have hself : 1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 :=
    jetKernelOneStep_history_self_reserve _ _ (by rw [show (X.history 0).2 = 0 from hP.1]; norm_num) hdegree
  have hbranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hsqrt : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hDiff : wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn := by
    have he : Y.ordinary.add (X.ordinary.smul (-1)) =
        (X.ordinary.add (Y.ordinary.smul (-1))).smul (-1) := by
      apply JetKernel.ext_value
      funext n l x
      simp only [JetKernel.add, JetKernel.smul, neg_one_mul, neg_add_rev, neg_neg]
    rw [he, wickJoinedNormAt_neg]
    exact (joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.1
  have hR₀ : Item5OrdinaryRow.mass R κ b s s ≤ ENNReal.ofReal (act * aIn) := by
    refine (X.addressRemainderChange_zero_ordinary_mass_le Y F (b := b) (keep tag) hτ hwide).trans ?_
    cases tag
    · simpa only [keep, act, Bool.false_eq_true, false_implies, ite_true, ite_false, one_mul, s] using hDiff
    · simp [keep, act]
  have hR : Item5OrdinaryRow.mass R κ b s t ≤ ENNReal.ofReal (4 * act * aIn) := by
    have hweight (r : Item5OrdinaryRow) : r.weight κ b s t ≤ 4 * r.weight κ b s s := by
      rw [show t = s / 2 from infraredScale_succ D.shell 0]
      refine (r.weight_halve_carry hb₀ hs).trans (mul_le_mul_left ?_ _)
      rw [show (4 : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ (2 : ℝ)) by norm_num]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (Nat.cast_nonneg _)))
    have hh : Item5OrdinaryRow.mass R κ b s t ≤ 4 * Item5OrdinaryRow.mass R κ b s s := by
      unfold Item5OrdinaryRow.mass
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro r
      split_ifs
      · simp
      · rw [← mul_assoc]
        exact mul_le_mul_left (hweight r) _
    refine hh.trans ((mul_le_mul_right hR₀ _).trans_eq ?_)
    rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hu := X.ordinaryWickMarkMass_unary_le_of_shellControl Y F 0 hκ.le
    (zero_lt_one.trans_le hb) τ (keep tag) hh hp (P.oldPair 0) (S.lowerRate hκ.le hκW)
    rfl (by rw [show (X.history 0).2 = 0 from hP.1, add_zero]; exact one_ne_zero) hself
  have hUbound : X.ordinaryWickMarkMass Y F 0 true κ b τ (keep tag) ≤
      ENNReal.ofReal (U * act * aIn) := by
    refine hu.trans ((mul_le_mul_right hR₀ _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hU]
    congr 1
    exact (mul_assoc U act aIn).symm
  have hBr := P.ordinaryWickMarkMass_initialEndpoint_branch_le_of_admissible Q J F tags
    hκ.le hτ hwide hrate hb hbb h₁ hΓ hM hδ hq hsmall hbranchReserve hP hQ hPQ hPT hQT tag
  have hBbound : X.ordinaryWickMarkMass Y F 0 false κ b τ (keep tag) ≤
      ENNReal.ofReal (B * act * aIn) :=
    hBr.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hact' hB) ha))
  have hfield (r : Item5OrdinaryRow) :
      (X.addressFieldChange Y 0 r.slot (X.addressRemainder 0) (Y.addressRemainder 0)
        (X.addressRemainderChange Y 0)).cutoffMass F w = R r + W r := by
    rw [ordinaryFieldChange_inherited_cutoffMass X Y 0 r F w hh]
    simp only [hy, add_zero, inv_one, one_pow, Item5AddressFamily.cutoffMass_scale,
      enorm_one, one_mul, R, W]
  change Item5OrdinaryRow.mass (fun r => (X.addressRemainderChange Y 1 r.slot).cutoffMass F w)
    κ b t t ≤ _
  simp_rw [X.addressRemainderChange_succ_ordinary_cutoffMass Y, hfield]
  refine (htrim A b hb 0 F.1 (fun r => R r + W r)).trans ?_
  rw [Item5OrdinaryRow.mass_add, ← X.ordinaryWickMarkMass_add_eq Y F 0 κ b τ (keep tag)]
  refine (mul_le_mul_right (add_le_add hR (add_le_add hUbound hBbound)) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hT.le]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

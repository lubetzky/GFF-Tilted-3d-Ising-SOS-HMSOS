-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import Mathlib.Tactic

/-! # The unary covariance envelope on consecutive admissible cursors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem cofactor_reserve_of_ratio {b cΓ r : ℝ} (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hr : 95 / 96 ≤ r) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    (97 / 96 : ℝ) * cΓ / r ≤ 2 * cΓ ∧
    1 / Real.sqrt (2 * r) + Real.sqrt (4 * ((97 / 96 : ℝ) * cΓ / r)) / b ≤ 4 / 5 := by
  have hr₀ : 0 < r := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hr
  have hc : (97 / 96 : ℝ) * cΓ / r ≤ 2 * cΓ := by
    apply (div_le_iff₀ hr₀).2
    nlinarith [mul_nonneg hΓ (sub_nonneg.mpr hr)]
  refine ⟨hc, ?_⟩
  have hs : (25 / 18 : ℝ) ≤ Real.sqrt (2 * r) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hs₀ : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.2 (by positivity)
  have hq : 1 / Real.sqrt (2 * r) ≤ (18 / 25 : ℝ) := by
    apply (div_le_iff₀ hs₀).2
    linarith
  have hg : Real.sqrt (4 * ((97 / 96 : ℝ) * cΓ / r)) ≤ 3 * Real.sqrt cΓ := by
    calc
      _ ≤ Real.sqrt (9 * cΓ) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]
  have hdiv : Real.sqrt (4 * ((97 / 96 : ℝ) * cΓ / r)) / b ≤ 3 * (Real.sqrt cΓ / b) :=
    (div_le_div_of_nonneg_right hg hb.le).trans_eq (mul_div_assoc _ _ _)
  linarith only [hq, hdiv, hdegree]

/-- At the visited birth shell the two chronological cursors supply the
ordinary and relative shell budgets. The cap prefactor is fixed before
the source order, histories and cutoff. -/
theorem sourceWickUnary_covariance_env_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j m J : ℕ) (hj : j ≤ J)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J) {cap : ENNReal} :
    open Classical in
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let A := old.sourceWickAddresses new j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    Env (item5RelativeOccurrenceRow (new.addressRemainder j) (T.remainder new j m) F w κ b s s) cap →
    Env (fun u (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
      if old.sourceWickMarkKind new j true (v.1.atAnchor 0) v.2 ≠ .child then
        item5RelativeOccurrenceRow A (T.wick old new j true m)
          F w κ b s (infraredScale D.shell (j + 1)) u v else 0)
      (ENNReal.ofReal ((193 / 96) * a j) *
        ENNReal.ofReal (32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) * cap) := by
  classical
  intro old new A T s h
  let P := X.replaceBefore Y j
  let Q := X.replaceBefore Y (j + 1)
  have hP : P.toPrimitive = old := X.toPrimitive_replaceBefore Y j
  have hQ : Q.toPrimitive = new := X.toPrimitive_replaceBefore Y (j + 1)
  have hPJ : P.history j = X.history j := ite_eq_right (Nat.lt_irrefl j)
  have hQJ : Q.history j = Y.history j := ite_eq_left (Nat.lt_succ_self j)
  have hPX : P.oldPair j = X.oldPair j := ite_eq_right (Nat.lt_irrefl j)
  have hQY : Q.oldPair j = Y.oldPair j := ite_eq_left (Nat.lt_succ_self j)
  obtain ⟨hx, hy, hrel, hζX, hζY, ha, hratio, hprice⟩ :=
    X.covarianceBirth_ratioPrice_le_of_admissible Y hX hY hXY hsmall hj
  have rate (t : ℕ) (g : JetKernelOneStepPairingData D.p)
      (hg : D.item5ShellControl t g κWide c₁ cΓ M) : D.item5ShellControl t g κ c₁ cΓ M := by
    cases t with
    | zero => exact KernelChart.item5ShellControl_initial_lowerRate hκ hκWide hg
    | succ t => exact KernelChart.item5ShellControl_positive_lowerRate t hκ hκWide hg
  have hPcap : D.item5ShellControl j (P.oldPair j) κ c₁ cΓ M := by
    rw [hPX]
    exact rate j _ hx
  have hQcap : D.item5ShellControl j (Q.oldPair j) κ c₁ cΓ M := by
    rw [hQY]
    exact rate j _ hy
  have hPQ : P.RelativePairing Q j κ c₁ cΓ M (a j) := by
    simpa only [RelativePairing, hPX, hQY] using RelativePairing.lowerRate hκWide hrel
  have hr := (ratio_norm_bounds ((hY.2.2.2.2.2.2 j hj).2.1.trans hsmall)).1
  obtain ⟨hc, hreserve⟩ := cofactor_reserve_of_ratio hb hΓ.le hr hdegree
  have hstep := P.sourceWickUnary_covariance_env_of_budget Q j m F w (cap := cap)
    (activity := (193 / 96) * a j) hκ hb hPcap hQcap hPQ
    (by rw [hPJ]; exact hζX) (by rw [hQJ]; exact hζY) ha hM hΓ (by norm_num : (1 : ℝ) ≤ 97 / 96)
    (by rw [hPJ]; exact (le_max_left ..).trans hratio)
    (by rw [hQJ]; exact (le_max_right ..).trans hratio)
    (by rw [hPJ, hQJ]; exact hprice) (by rw [hQJ]; exact hreserve)
  dsimp only at hstep
  rw [hP, hQ, hQJ] at hstep
  refine (hstep h).of_le (fun _ _ => le_rfl)
    (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _)
  have hC : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hc₀ : 0 ≤ (97 / 96 : ℝ) * cΓ / ‖1 + (Y.history j).2‖ := by positivity
  have hpow : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 1 * (4 * jetKernelOneStepSelfConstant * (4 * ((97 / 96 : ℝ) * cΓ / ‖1 + (Y.history j).2‖)) / b ^ 2) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hc hC]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

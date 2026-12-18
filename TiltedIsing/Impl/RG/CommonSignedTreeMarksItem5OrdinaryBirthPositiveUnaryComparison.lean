-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnarySplit

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedWick
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimAddress
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # Positive-shell ordinary unary covariance mass from admissibility -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The full original positive-shell unary birth is bounded by its
selected-child placements and the relative covariance cost. The latter
keeps the endpoint activity at either tag choice. -/
theorem ordinaryWickMarkMass_unary_le_selected_add_covariance_of_admissible
    {D : KernelChart} {b c₁ cΓ B M : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ τ κWide bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → κ ≤ κWide → 0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      ∀ tag : Bool, Item5OrdinaryRow.mass
        (fun u => (new.addressRemainder t u.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤
        ENNReal.ofReal (B * (if tag then q else δ)) →
      old.ordinaryWickMarkMass new F t true κ b τ (keep tag) ≤
        ordinaryUnarySelectedPlacementMass old new t F κ b τ (keep tag) +
          ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  classical
  let L : ℝ := 95 / 96
  let U : ℝ := 97 / 96
  let G := U / L * cΓ
  let K := 16 * jetKernelOneStepSelfConstant * G / b ^ 2
  let C₀ := D.item5OrdinaryBranchLocalConstant b M
  have hL : 0 < L := by norm_num [L]
  have hU : 1 ≤ U := by norm_num [U]
  have hG : 0 < G := by unfold G U; positivity
  have hK : 0 ≤ K := by unfold K; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hC₀ := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hBC : 0 ≤ B + C₀ := add_nonneg hB hC₀
  refine ⟨(193 / 96) * K * (B + C₀), by positivity, ?_⟩
  intro P Q j J hj F tags κ τ κWide bWide ρ Cend Cz Cs δ q η aIn a
    hκ hκW hδ hδ₁ hq hsmall hP hQ hPQ hTags t old new s keep tag hPred
  let impact := (193 / 96 : ℝ) * a t
  let act := if tag then q else δ
  let ζ := 1 + (Q.history t).2
  let lam := Real.sqrt (4 * (U * cΓ / ‖ζ‖)) / b
  let H : Hist t := fun i => new.history i.val
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨hSP, hSQ, hrel, hnP, hnQ, ha, hratio, hprice⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hPQ hsmall hj
  have hlow : L ≤ ‖ζ‖ := (ratio_norm_bounds ((hQ.2.2.2.2.2.2 t hj).2.1.trans hsmall)).1
  have hpos := hL.trans_le hlow
  have hact : 0 ≤ act := by cases tag <;> assumption
  have himpact : 0 ≤ impact := by unfold impact; positivity
  have hG' : U * cΓ / ‖ζ‖ ≤ G := by
    calc
      _ ≤ U * cΓ / L :=
        div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hU) hΓ.le) hL hlow
      _ = G := by unfold G; ring
  have hR : (4 / 3 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    apply Real.le_sqrt_of_sq_le
    unfold L at hlow
    linarith
  have hα : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (3 / 4 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hSQRT : Real.sqrt (4 * G) / b ≤ 1 / 20 := by
    have hscale : Real.sqrt (4 * (U / L)) ≤ (20 / 9 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num [U, L]⟩
    unfold G
    rw [← mul_assoc, Real.sqrt_mul (by unfold U L; positivity), mul_div_assoc]
    have hR₀ : Real.sqrt (4 * (U / L)) * (Real.sqrt cΓ / b) ≤
        (20 / 9) * (Real.sqrt cΓ / b) :=
      mul_le_mul_of_nonneg_right hscale (div_nonneg (Real.sqrt_nonneg cΓ) hb₀.le)
    linarith
  have hlam : lam ≤ (1 / 20 : ℝ) :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG' (by norm_num)))
      hb₀.le).trans hSQRT
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + lam ≤ 4 / 5 := by linarith
  have hK' : 4 * jetKernelOneStepSelfConstant * lam ^ 2 ≤ K := by
    unfold lam K
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = (16 * jetKernelOneStepSelfConstant * (U * cΓ / ‖ζ‖)) / b ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG' (by positivity [jetKernelOneStepSelfConstant_nonneg]))
        (sq_nonneg b)
  have hnew : new.history t = Q.history t := ite_eq_left (Nat.lt_succ_self _)
  have hNorm : ‖1 + KernelChart.z H‖ ≤ 2 := by
    change ‖1 + (new.history t).2‖ ≤ 2
    rw [hnew]
    exact (le_max_right ..).trans (hratio.trans (by norm_num [U]))
  have hLocal :
      (if keep tag [some t] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0) ≤
        ENNReal.ofReal (C₀ * act) := by
    by_cases hk : keep tag [some t]
    · rw [ite_eq_left hk]
      refine (item5OrdinaryUnaryOldLocal_joined_le D H κ b M hNorm).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC₀
      change ‖(new.history t).1‖ ≤ act
      rw [hnew]
      cases htag : tag
      · simpa only [act, htag, Bool.false_eq_true, ite_false] using (hQ.2.2.2.2.2.2 t hj).1
      · obtain ⟨u, hu, hmem⟩ := hk htag
        have hbudget := hTags.2 t hj (List.mem_singleton.mp hu ▸ hmem)
        simpa only [act, htag, ite_true] using (le_add_of_nonneg_right (norm_nonneg _)).trans hbudget
    · rw [ite_eq_right hk]
      exact bot_le
  have hmass : Item5OrdinaryRow.mass
      (fun r => new.ordinaryUnchangedUnaryInput t F τ (keep tag) (r.1 + 1) r.2.1 r.2.2.val) κ b s s ≤
      ENNReal.ofReal ((B + C₀) * act) := by
    let R (r : Item5OrdinaryRow) := (new.addressRemainder t r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag))
    let A (r : Item5OrdinaryRow) := if keep tag [some t] then ‖r.read (D.item5OrdinaryUnaryOldLocal H)‖ₑ else 0
    have hA : Item5OrdinaryRow.mass A κ b s s =
        if keep tag [some t] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0 := by
      by_cases hk : keep tag [some t]
      · simpa only [A, hk, ite_true] using Item5OrdinaryRow.mass_read D.p (D.item5OrdinaryUnaryOldLocal H) κ b s
      · simp [A, hk, Item5OrdinaryRow.mass]
    have hrow (r : Item5OrdinaryRow) :
        new.ordinaryUnchangedUnaryInput t F τ (keep tag) (r.1 + 1) r.2.1 r.2.2.val = R r + A r := by
      unfold Item5PrimitivePrefix.ordinaryUnchangedUnaryInput R A Item5OrdinaryRow.read Item5OrdinaryRow.slot
      by_cases hk : keep tag [some t]
      · simp only [H, hk, ite_true]
      · simp only [hk, ite_false]
    simp_rw [hrow]
    rw [Item5OrdinaryRow.mass_add, hA, add_mul, ENNReal.ofReal_add (mul_nonneg hB hact) (mul_nonneg hC₀ hact)]
    exact add_le_add hPred hLocal
  have hCov := P.ordinaryUnaryCovariancePlacementMass_le_of_shell Q t (Nat.succ_ne_zero j)
    hκ hb₀ (D.item5ShellControl_positive_lowerRate j hκ hκW hSP)
    (D.item5ShellControl_positive_lowerRate j hκ hκW hSQ) (hrel.lowerRate hκW) hnP hnQ ha hM hΓ hU
    ((le_max_left ..).trans hratio) ((le_max_right ..).trans hratio) hprice F τ (keep tag) hreserve
  refine (ordinaryWickMarkMass_unary_le_selected_add_covariance old new t F κ b τ hb₀ (keep tag)).trans
    (add_le_add le_rfl (hCov.trans ?_))
  refine (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hK')) hmass).trans ?_
  rw [← ENNReal.ofReal_mul himpact, ← ENNReal.ofReal_mul (mul_nonneg himpact hK)]
  apply ENNReal.ofReal_le_ofReal
  have hact' : act ≤ if tag then q else 1 := by cases tag <;> simp [act, hδ₁]
  calc
    impact * K * ((B + C₀) * act) ≤ impact * K * ((B + C₀) * (if tag then q else 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hact' hBC) (mul_nonneg himpact hK)
    _ = _ := by unfold impact; ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

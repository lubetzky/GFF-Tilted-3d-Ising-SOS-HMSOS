-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedLocalBound

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget
import Mathlib.Tactic

/-! # Whole ordinary Wick mass at an arbitrary chronological cursor -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5OrdinaryUnaryOldLocal_joined_le (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (κ b M : ℝ) (hζ : ‖1 + KernelChart.z H‖ ≤ 2) :
    wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b (infraredScale D.shell (j + 1)) ≤
      ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * ‖(H (Fin.last (j + 1))).1‖) := by
  cases hD : D.loc with
  | taylor =>
    simpa only [KernelChart.item5OrdinaryUnaryOldLocal, KernelChart.item5OrdinaryBranchLocalConstant, hD]
      using D.item5TaylorOldLocal_joined_le hD H κ b hζ
  | sine =>
    let ζ := 1 + KernelChart.z H
    let c := (H (Fin.last (j + 1))).1
    have hs : 0 < infraredScale D.shell (j + 1) := div_pos D.shell.dStar.property (by positivity)
    have h₄ : 4 * b ^ 4 ≤ D.item5OrdinaryBranchLocalConstant b M := by
      simp only [KernelChart.item5OrdinaryBranchLocalConstant, hD]
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (le_max_left 1 M))
      have hsum : 0 ≤ ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖ := by positivity
      exact mul_comm 4 (b ^ 4) ▸ mul_le_mul_of_nonneg_left (by linarith only [hsum]) (by positivity)
    have hnorm : ‖ζ ^ 2 * c.2.2‖ ≤ 4 * ‖c‖ := by
      rw [norm_mul, norm_pow]
      have hc : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg ζ) hζ 2) hc (norm_nonneg _) (by norm_num)).trans_eq
        (by norm_num)
    simp only [KernelChart.item5OrdinaryUnaryOldLocal, hD]
    refine (wickJoinedNormAt_jetLocalQuartic_le D.p _ κ b _ hs).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ b ^ 4 * (4 * ‖c‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (4 * b ^ 4) * ‖c‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)

namespace Item5PrescribedExpansion

/-- The unchanged unary and branching masses on the actual mixed
cutoff satisfy the same estimate with and without an endpoint tag.
The coefficient of the selected activity depends on the ordinary
predecessor cap and the primitive constants. -/
theorem ordinaryMixedWickMass_le_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (tags : Set (Option ℕ))
    (hTX : X.OrdinaryEndpointBudget κWide bWide J tags q)
    (hTY : Y.OrdinaryEndpointBudget κWide bWide J tags q)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hc₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (cursor : ℕ) (F : Item5Cutoff) (j : ℕ) (hj : j + 1 ≤ J) :
    let Z := X.toPrimitive.replaceBefore Y.toPrimitive cursor
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun r => (Z.addressRemainder (j + 1) r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    let C := D.item5OrdinaryBranchLocalConstant b M
    let lam := c₁ / cΓ
    let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
    lam * ((B + C) * δ) ≤ 1 →
    N all ≤ ENNReal.ofReal (B * δ) → N tagged ≤ ENNReal.ofReal (B * q) →
    ∀ tag : Bool,
      let keep := if tag then tagged else all
      Item5OrdinaryRow.mass (fun r =>
        (Z.addressFieldRows (j + 1) r.slot (Z.addressRemainder (j + 1))).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s t ≤
        ENNReal.ofReal ((U * (B + C) + 2 * lam * (B + C) ^ 2 * δ) * (if tag then q else δ)) := by
  classical
  intro Z s t all tagged N C lam U hSmallBranch hAll hTagged tag keep
  let P := X.replaceBefore Y cursor
  have he : P.toPrimitive = Z := X.toPrimitive_replaceBefore Y cursor
  have hP := admissible_replaceBefore hX hY cursor
  obtain ⟨hc, hz, _, _, hShell⟩ := hP.2.2.2.2.2.2 (j + 1) hj
  let H : Hist (j + 1) := fun u => Z.history u.val
  let ζ := 1 + (Z.history (j + 1)).2
  have hpair : Z.paired (j + 1) = rescalePairing (P.oldPair (j + 1)) ζ := by rw [← he]; rfl
  have hz₀ : (Z.history 0).2 = 0 := he ▸ hP.1
  have hcZ : ‖(Z.history (j + 1)).1‖ ≤ δ := he ▸ hc
  have hzZ : ‖(Z.history (j + 1)).2‖ ≤ Cz * δ ^ 2 := he ▸ hz
  have hTracks (ht : some (j + 1) ∈ tags) :
      ‖(Z.history (j + 1)).1‖ + ‖(Z.history (j + 1)).2‖ ≤ q := by
    change ‖(if j + 1 < cursor then Y.history (j + 1) else X.history (j + 1)).1‖ +
      ‖(if j + 1 < cursor then Y.history (j + 1) else X.history (j + 1)).2‖ ≤ q
    by_cases h : j + 1 < cursor
    · simpa only [ite_eq_left h] using hTY.2 _ hj ht
    · simpa only [ite_eq_right h] using hTX.2 _ hj ht
  have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_le ζ ((Z.history (j + 1)).2)
    rw [show ζ - (Z.history (j + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at h
    linarith only [h, hzZ.trans hsmall]
  have hζhi : ‖ζ‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) (Z.history (j + 1)).2
    rw [norm_one] at h
    dsimp only [ζ]
    linarith only [h, hzZ.trans hsmall]
  have hζ : ζ ≠ 0 := norm_ne_zero_iff.mp
    (((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo).ne')
  have hres := jetKernelOneStep_history_self_reserve _ _ hζlo hdegree
  have hresB : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hθ : 0 ≤ Real.sqrt cΓ / b := by positivity
    linarith only [hres, hdegree, hθ]
  have hκle : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ hτ)
      (show (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) from Real.le_sqrt_of_sq_le (by simp))).trans hwide)
  have hPrim : Nonempty (JetKernelTreeShellControl (P.oldPair (j + 1)) κ s c₁ cΓ) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl (P.oldPair (j + 1)) κWide s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hD] using hShell
      exact ⟨S.lowerRate hκ hκle⟩
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl (P.oldPair (j + 1)) κWide s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hD] using hShell
      have hwide' : κ ≤ κWide * Real.sqrt (Real.sqrt 2) :=
        hκle.trans (le_mul_of_one_le_right (hκ.trans hκle) (Real.le_sqrt_of_sq_le (by simp)))
      exact ⟨S.shell.lowerRate hκ hwide'⟩
  obtain ⟨S⟩ := hPrim
  have hBranch := Z.ordinaryUnchangedWickMass_branch_le_of_oldUnitControl F j hz₀ (P.oldPair (j + 1))
    tags hκ hτ hwide hb hΓ hδ hδ₁ hq (mul_nonneg hB hδ) (mul_nonneg hB hq) hShell hpair hζ hζhi hresB
    hcZ (hzZ.trans hzδ) (fun ht => ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (hTracks ht),
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hTracks ht)⟩)
    (by rw [← add_mul]; exact hSmallBranch) hAll hTagged
  have hUnary := Z.ordinaryUnchangedWickMassAtArity_zero_le_of_shellControl F (j + 1) (j.succ_ne_zero)
    hκ (zero_lt_one.trans_le hb) τ keep (P.oldPair (j + 1)) S hpair hζ hres
  have hC : 0 ≤ C := D.item5OrdinaryBranchLocalConstant_nonneg b M
  have hU : 0 ≤ U := by
    have ht := jetKernelOneStep_le_self_constant 0
    norm_num at ht
    have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [ht]
    dsimp only [U]
    positivity
  let e := if tag then q else δ
  have he₀ : 0 ≤ e := by cases tag <;> assumption
  have hN : N keep ≤ ENNReal.ofReal (B * e) := by cases tag <;> assumption
  have hLocal : (if keep [some (j + 1)] then wickJoinedNormAt (D.item5OrdinaryUnaryOldLocal H) κ b s else 0) ≤
      ENNReal.ofReal (C * e) := by
    split
    · rename_i ht
      refine (item5OrdinaryUnaryOldLocal_joined_le D H κ b M hζhi).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ hC
      cases tag
      · exact hcZ
      · change ∃ u ∈ [some (j + 1)], u ∈ tags at ht
        obtain ⟨u, hu, hmem⟩ := ht
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hTracks (List.mem_singleton.mp hu ▸ hmem))
    · exact bot_le
  have hu : Z.ordinaryUnchangedWickMassAtArity F (j + 1) 0 κ b τ keep ≤
      ENNReal.ofReal (U * (B + C) * e) := by
    refine hUnary.trans ?_
    have heq : U * (B + C) * e = U * (B * e + C * e) := by ring
    rw [heq, ENNReal.ofReal_mul hU, ENNReal.ofReal_add (mul_nonneg hB he₀) (mul_nonneg hC he₀)]
    exact mul_le_mul_right (add_le_add hN hLocal) _
  have hbnd : (∑' r, Z.ordinaryUnchangedWickMassAtArity F (j + 1) (r + 1) κ b τ keep) ≤
      ENNReal.ofReal ((2 * lam * (B + C) ^ 2 * δ) * e) := by
    cases tag
    · refine hBranch.1.trans_eq ?_
      apply congrArg ENNReal.ofReal
      change 2 * lam * (B * δ + C * δ) * (B * δ + C * δ) = (2 * lam * (B + C) ^ 2 * δ) * δ
      ring
    · refine hBranch.2.trans_eq ?_
      apply congrArg ENNReal.ofReal
      change 2 * lam * (B * δ + C * δ) * (B * q + C * q) = (2 * lam * (B + C) ^ 2 * δ) * q
      ring
  rw [Z.ordinaryUnchangedWickMass_eq_tsum_arity F (j + 1) κ b τ keep, tsum_eq_zero_add' ENNReal.summable]
  change _ ≤ ENNReal.ofReal ((U * (B + C) + 2 * lam * (B + C) ^ 2 * δ) * e)
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hΓ.le
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hu hbnd

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3

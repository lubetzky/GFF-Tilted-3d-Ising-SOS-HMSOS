-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCursor

import Mathlib.Tactic

/-! # The ordinary inherited Wick bounds at the chronological prefixes -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The two ordinary Wick estimates on an actual chronological
comparison after the birth shell. The only recursive inputs are the
ordinary predecessor masses on the common cutoff. -/
theorem ordinaryWickMarkMass_inherited_le_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B E Etag : ℝ} {J : ℕ}
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (tags : Set (Option ℕ)) (hTags : X.OrdinaryEndpointBudget κWide bWide J tags q)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hκWide : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hc₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hEtag : 0 ≤ Etag)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (F : Item5Cutoff) (j : ℕ) (hj : 0 < j) (hJ : j ≤ J) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let old := birth.elim P (fun k => P.replaceBefore Q k)
    let new := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell j
    let Cb := 8 * (c₁ / cΓ) * (B + D.item5OrdinaryBranchLocalConstant b M)
    let Cu := 4 * jetKernelOneStepSelfConstant
    let all := fun _ : List (Option ℕ) => True
    let tagged := fun ts : List (Option ℕ) => ∃ u ∈ ts, u ∈ tags
    let N (V : Item5PrimitivePrefix D) (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun r => (V.addressRemainder j r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    let Nmark (keep : List (Option ℕ) → Prop) :=
      Item5OrdinaryRow.mass (fun r => (old.addressRemainderChange new j r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s
    Cb * δ ≤ 1 →
    (N old all ≤ ENNReal.ofReal (B * δ) ∧ N new all ≤ ENNReal.ofReal (B * δ)) →
    (N old tagged ≤ ENNReal.ofReal (B * q) ∧ N new tagged ≤ ENNReal.ofReal (B * q)) →
    Nmark all ≤ ENNReal.ofReal E → Nmark tagged ≤ ENNReal.ofReal Etag →
    old.ordinaryWickMarkMass new F j true κ b τ all ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * E) ∧
    old.ordinaryWickMarkMass new F j false κ b τ all ≤ ENNReal.ofReal (Cb * δ * E) ∧
    old.ordinaryWickMarkMass new F j true κ b τ tagged ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * Etag) ∧
    old.ordinaryWickMarkMass new F j false κ b τ tagged ≤
      ENNReal.ofReal (Cb * δ * Etag + Cb * q * E) := by
  intro P Q old new s Cb Cu all tagged N Nmark hCb hOr hOrTag hMark hMarkTag
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hn₁ : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simpa using (Real.le_sqrt_of_sq_le (by norm_num) : (1 : ℝ) ≤ Real.sqrt 2))
  have hκle : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ hτ) hn₁).trans hκWide)
  have hCu : 0 ≤ Cu * cΓ / b ^ 2 := by
    have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      linarith only [h]
    unfold Cu
    positivity
  have hUnary (keep : List (Option ℕ) → Prop) {U : ℝ}
      (hU : Nmark keep ≤ ENNReal.ofReal U) :
      old.ordinaryWickMarkMass new F j true κ b τ keep ≤ ENNReal.ofReal (Cu * cΓ / b ^ 2 * U) := by
    rw [ENNReal.ofReal_mul hCu]
    exact (X.ordinaryWickMarkMass_unary_le_of_admissible Y hX hκ hκle hb₀ hsmall hdegree
      F τ keep j hj hJ birth hbirth).trans (mul_le_mul_right hU _)
  have hBranch :
      old.ordinaryWickMarkMass new F j false κ b τ all ≤ ENNReal.ofReal (Cb * δ * E) ∧
      old.ordinaryWickMarkMass new F j false κ b τ tagged ≤
        ENNReal.ofReal (Cb * δ * Etag + Cb * q * E) := by
    have hcursor : birth.elim 0 Nat.succ ≤ j := by
      cases birth with
      | none => exact Nat.zero_le _
      | some k => exact Nat.succ_le_of_lt (hbirth k rfl)
    have hcur : ¬ j < birth.elim 0 Nat.succ := Nat.not_lt.mpr hcursor
    have hOld : old.history j = X.history j ∧
        old.paired j = rescalePairing (X.oldPair j) (1 + (X.history j).2) := by
      cases birth with
      | none => exact ⟨rfl, rfl⟩
      | some k =>
        have hk := Nat.not_lt.mpr (hbirth k rfl).le
        simp only [old, Option.elim, Item5PrimitivePrefix.replaceBefore, hk, ite_false, P, toPrimitive,
          eq_self, and_self]
    have hNew : new.history j = X.history j ∧
        new.paired j = rescalePairing (X.oldPair j) (1 + (X.history j).2) := by
      simp only [new, Item5PrimitivePrefix.replaceBefore, hcur, ite_false, P, toPrimitive, eq_self, and_self]
    have hOld₀ : (old.history 0).2 = 0 := by
      cases birth with
      | none => exact hX.1
      | some k =>
        change (if 0 < k then Y.history 0 else X.history 0).2 = 0
        split <;> first | exact hY.1 | exact hX.1
    have hNew₀ : (new.history 0).2 = 0 := by
      change (if 0 < birth.elim 0 Nat.succ then Y.history 0 else X.history 0).2 = 0
      split <;> first | exact hY.1 | exact hX.1
    obtain ⟨hc, hz, _, _, hShell⟩ := hX.2.2.2.2.2.2 j hJ
    have hz₁ : ‖(X.history j).2‖ ≤ 1 / 96 := hz.trans hsmall
    let ζ := 1 + (old.history j).2
    have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
      have hh := norm_sub_le ζ ((old.history j).2)
      have he : ζ - (old.history j).2 = 1 := add_sub_cancel_right ..
      rw [he, norm_one, hOld.1] at hh
      linarith only [hh, hz₁]
    have hζhi : ‖ζ‖ ≤ 2 := by
      unfold ζ
      rw [hOld.1]
      have hh := norm_add_le (1 : ℂ) (X.history j).2
      rw [norm_one] at hh
      linarith only [hh, hz₁]
    have hζ : ζ ≠ 0 := norm_ne_zero_iff.mp
      (((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo).ne')
    have hres : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
      have h := jetKernelOneStep_history_self_reserve _ _ hζlo hdegree
      have hθ : 0 ≤ Real.sqrt cΓ / b := by positivity
      linarith only [h, hdegree, hθ]
    let C := D.item5OrdinaryBranchLocalConstant b M
    let lam := c₁ / cΓ
    have hsmallX : lam * (4 * (B * δ + C * δ)) ≤ 1 := by
      change (8 * lam * (B + C)) * δ ≤ 1 at hCb
      nlinarith only [hCb, show 0 ≤ lam * (B * δ + C * δ) by
        have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
        positivity]
    have hSame : ∀ V : Item5PrimitivePrefix D, V = old ∨ V = new →
        N V all ≤ ENNReal.ofReal (B * δ) ∧ N V tagged ≤ ENNReal.ofReal (B * q) := by
      rintro V (rfl | rfl)
      · exact ⟨hOr.1, hOrTag.1⟩
      · exact ⟨hOr.2, hOrTag.2⟩
    have hPair : old.paired j = rescalePairing (X.oldPair j) ζ := by
      dsimp only [ζ]
      rw [hOld.1, hOld.2]
    have hct : some j ∈ tags → ‖(old.history j).1‖ + ‖(old.history j).2‖ ≤ q := by
      rw [hOld.1]
      exact hTags.2 j hJ
    have hc' : ‖(old.history j).1‖ ≤ δ := hOld.1.symm ▸ hc
    have hz' : ‖(old.history j).2‖ ≤ δ := hOld.1.symm ▸ hz.trans hzδ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have h := old.ordinaryWickMarkMass_branch_le_of_oldUnitControl new F k
      (hOld.1.trans hNew.1.symm) (hOld.2.trans hNew.2.symm) hOld₀ hNew₀ (X.oldPair (k + 1))
      tags hκ hτ hκWide hb hc₁ hΓ hδ hδ₁ hq (mul_nonneg hB hδ) (mul_nonneg hB hq)
      hE hEtag hShell hPair hζ hζhi hres hc' hz' hct hsmallX hSame hMark hMarkTag
    have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
    constructor
    · apply h.1.trans
      apply ENNReal.ofReal_le_ofReal
      change 8 * lam * (B * δ + C * δ) * E ≤ (8 * lam * (B + C)) * δ * E
      ring_nf
      exact le_rfl
    · apply h.2.trans
      apply ENNReal.ofReal_le_ofReal
      change 2 * lam * (B * δ + C * δ) * Etag + 2 * lam * E * (B * q + C * q) ≤
        (8 * lam * (B + C)) * δ * Etag + (8 * lam * (B + C)) * q * E
      nlinarith only [show 0 ≤ lam * (B + C) * δ * Etag by positivity,
        show 0 ≤ lam * (B + C) * q * E by positivity]
  exact ⟨hUnary all hMark, hBranch.1, hUnary tagged hMarkTag, hBranch.2⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

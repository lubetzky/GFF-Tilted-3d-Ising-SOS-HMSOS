-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceStep
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshUnaryCovariance

import Mathlib.Tactic
import all TiltedIsing.Impl.RG.RouteBSuccessorCarry

/-! # Both tested covariance channels of the fresh successor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The original unary cofactor and the original branching covariance
columns are bounded together by the same unmarked child caps. -/
theorem packet9_freshCovarianceRows_le_of_subwordCaps :
    ∃ Kcov : ℝ, 0 < Kcov ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
      (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
      (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
      (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
      {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
      (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
        D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
      (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
      (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
      (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
        (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
      (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀) (ha₀ : 0 ≤ a₀)
      (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
      (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
      (hΓold : 0 < cΓ) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
      {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
      (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
      (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
      (side : ℕ → ℝ) (K L₀ C N : ℝ)
      (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hC : 0 ≤ C)
      (hside : ∀ q, 0 ≤ side q) (hLower : ∀ q < rest.length + 1, side q + L₀ ≤ K)
      (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N),
    let d := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d + 1)
    let s := infraredScale D.shell d
    let t := s / 2
    let won q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let wmark q := packet9RouteBSubwordWeight D.shell θ J q none * decay (1 / 4) ^ l
    let n := rest.length + 2
    let m := n - 1
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let lam := c₁' / cΓ'
    let a := a₀ * decay (1 / 32) ^ d
    let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let cov (unary : Bool) :=
      ∑' (u : Pt) (v : Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y d unary (p.atAnchor 0)).Ix),
        if X.sourceWickMarkKind Y d unary (v.1.atAnchor 0) v.2 = .child then 0 else
          item5RelativeOccurrenceRow (X.sourceWickAddresses Y d unary)
            (D.item5PositiveAddressTransport.wick X Y d unary m) F weight κ b s t u v *
            packet9RelativeSourceTest A u v.1
    let Kself := 8 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
    (∀ e v w, ‖Y.source d e v w‖ ≤ C) →
    D.item5ShellControl d (P.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (P.toPrimitive.paired d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.toPrimitive.paired d) κWide c₁' cΓ' M →
    P.RelativePairing Q d κWide c₁' cΓ' M a →
    (17 / 16 : ℝ) ^ 2 * (1 / Real.sqrt (2 * ‖1 + (Q.history d).2‖) +
      4 * (Real.sqrt (cΓ' / ‖1 + (Q.history d).2‖) / b)) ≤ 1 →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin n),
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some (d + 2)) ≤
        ENNReal.ofReal (won q * side q)) →
    ENNReal.ofReal (t ^ (2 - (n : ℝ))) * (cov true + cov false) ≤
      ENNReal.ofReal ((193 / 96) * a₀ * Kself) * ENNReal.ofReal (wmark m * side m) +
      ENNReal.ofReal ((193 / 96) * a₀ * Kcov) *
        (ENNReal.ofReal (wmark m * side m) * ENNReal.ofReal (lam * δo / 2) +
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n) *
            (ENNReal.ofReal (wmark m * K ^ n) * (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
              ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨Kcov, hKcov, hBranch⟩ := packet9_freshCovarianceBranch_le_of_subwordCaps
  refine ⟨Kcov, hKcov, ?_⟩
  intro D P Q J l j hj first second rest A F pivot κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ
    hCommon hP hQ hD hδ hδε hB₀ ha₀ hκ hb hτ hM hsmall hΓold hdegree c₁' cΓ' h₁ hΓ hRate hWide hθ hθ₂
    side K L₀ C N hK hL₀ hC hside hLower hA d X Y s t won wmark n m δo lam a weight cov Kself
    hΓsrc hOldP hOldQ hScaledP hScaledQ hPair hReserve hδo hsmallOrd hLocal hIn
  have hbranch := hBranch P Q J l j hj first second rest A F pivot
    hCommon hP hQ hD hδ hδε hB₀ ha₀ hκ hb hτ hM hsmall h₁ hΓ hRate hWide hθ hθ₂
    side K L₀ C N hK hL₀ hC hside hLower hA hΓsrc hOldP hOldQ hScaledP hScaledQ hPair hReserve
    hδo hsmallOrd hLocal hIn
  rw [mul_add]
  refine add_le_add ?_ hbranch
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hroot : 1 ≤ Real.sqrt (Real.sqrt 2) := by
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
  have hκwide : κ ≤ κWide := calc
    _ ≤ κ + τ := le_add_of_nonneg_right hτ
    _ ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := le_mul_of_one_le_right (add_nonneg hκ hτ) hroot
    _ ≤ θ * κWide := hRate
    _ ≤ _ := mul_le_of_le_one_left hWide hθ'
  have hrow := packet9_testedFreshUnaryCovarianceRows_le_of_admissible P Q d d le_rfl F A τ
    hκ hκwide (zero_lt_one.trans_le hb) hΓold hM hdegree hsmall hP hQ hD
  have hunary : ENNReal.ofReal (t ^ (2 - (n : ℝ))) * cov true ≤
      ENNReal.ofReal (((193 / 96) * a) * Kself) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
          (Y.addressRemainder d)) A κ b s := by
    have ht : infraredScale D.shell (d + 1) = t := infraredScale_succ D.shell d
    rw [ht] at hrow
    have hn : n = m + 1 := by unfold m n; omega
    rw [hn]
    exact hrow
  let slots := (OrderIso.refl (Fin n)).toOrderEmbedding
  have hAeq : A ∘ slots = A := rfl
  have hinput := hIn m slots
  rw [hAeq] at hinput
  have htested : packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
      (Y.addressRemainder d)) A κ b s ≤ ENNReal.ofReal (won m * side m) := by
    have hread : Y.addressRemainder d =
        (P.toPrimitive.replaceBefore Q.toPrimitive d).addressRemainder d :=
      incomingRemainder_eq_of_visited P.toPrimitive Q.toPrimitive d _ _ (by omega) le_rfl
    rw [hread]
    change packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
      ((P.toPrimitive.replaceBefore Q.toPrimitive (min (d + 1) d)).addressRemainder d)) A κ b s ≤ _ at hinput
    rw [Nat.min_eq_right (Nat.le_succ d)] at hinput
    exact hinput
  let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hg : 0 ≤ g := by unfold g; positivity
  have htime : decay (1 / 32) ^ d ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (J : ℝ) ≤ d := by exact_mod_cast (show J ≤ d by rw [show d = J + l from hj]; omega)
    linarith only [hh]
  have hself : 0 ≤ Kself := by unfold Kself; positivity [jetKernelOneStepSelfConstant_nonneg]
  let Cself := (193 / 96 : ℝ) * a₀ * Kself
  have hAct : ((193 / 96) * a) * Kself ≤ Cself * g := by
    unfold Cself a
    calc
      _ ≤ ((193 / 96 : ℝ) * (a₀ * g)) * Kself :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htime ha₀) (by norm_num)) hself
      _ = _ := by ring
  have hw : g * won m = wmark m := by
    unfold g won wmark packet9RouteBSubwordWeight
    simp only [Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ite_true, ite_false, mul_one]
    ring
  refine hunary.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hAct) htested).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by unfold Cself; positivity), mul_assoc,
    ← ENNReal.ofReal_mul hg, ← mul_assoc, hw]

end TiltedIsing.Impl.RG.Weak51
end

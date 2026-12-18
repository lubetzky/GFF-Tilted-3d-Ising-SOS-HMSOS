-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildExit
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovariance
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitInputs

import TiltedIsing.Impl.RG.RouteBRecurrenceFreshOrdinaryInput
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import Mathlib.Tactic

/-! # The last-switch scalar exit of the tested recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The final chronological switch pays one gain in each child, line
and cofactor contribution. The bound uses the original ordered tests
and is uniform over all cutoffs. -/
theorem packet9_lastVacuumExit_le_of_subwordCaps
    {D : KernelChart} (m : ℕ)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hCz : Cz * δ ^ 2 ≤ 1 / 96)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128)
    (side : ℕ → ℝ) (K L₀ L₁ Csrc Cmark μ : ℝ)
    (hK : 1 ≤ K) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hCsrc : 0 ≤ Csrc)
    (hside : ∀ q, 0 ≤ side q)
    (hCaps : ∀ q ≤ m, side q + L₀ ≤ K ∧ 18 * a₀ * side q + L₁ ≤ K)
    (hδo : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1)
    (hsmall : (c₁' / cΓ') * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1)
    (hCmark : (193 / 96 : ℝ) * a₀ ≤ max 1 Cmark) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j+1 = J+l)
      (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ) {N : ℝ},
    let d := j+1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive d
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (d+1)
    let ζ := 1 + (P.history d).2
    let ξ := 1 + (Q.history d).2
    let s := infraredScale D.shell d
    let a := a₀ * decay (1 / 32) ^ d
    let z := ((m+1).factorial : ℂ) * (((μ ^ (m+1))⁻¹ : ℝ) : ℂ)
    P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 d →
    Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 d →
    P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) d →
    D.item5ShellControl d (X.paired d) κWide c₁' cΓ' M →
    D.item5ShellControl d (P.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.oldPair d) κWide c₁' cΓ' M →
    D.item5ShellControl d (P.toPrimitive.paired d) κWide c₁' cΓ' M →
    D.item5ShellControl d (Q.toPrimitive.paired d) κWide c₁' cΓ' M →
    P.RelativePairing Q d κWide c₁' cΓ' M a →
    4 * ((17 / 16 : ℝ) * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 / 2 →
    4 * (Real.sqrt ((max 1 (max ‖ζ‖ ‖ξ‖) * cΓ') / ‖ξ‖) / b) ≤ 1 / 4 →
    (∀ V, (V = X ∨ V = Y) → ∀ e v w, ‖V.source d e v w‖ ≤ Csrc) →
    (∀ i, Summable (fun e => ‖A i e‖) ∧ (∑' e, ‖A i e‖) ≤ N) →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * Csrc * N) ≤ L₀ * decay (1 / 4) ^ l →
    (Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * s * a₀ * N ≤ L₁ * decay (1 / 4) ^ l →
    ((Item5CenteredState.selection D d []).card : ℝ) *
      ((2 * (6 * b ^ 2 + 5 * b ^ 4) +
        2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) + 18 * (B₀ * δ)) * a₀) ≤ max 1 Cmark →
    (∀ q (slots : Fin (q+1) ↪o Fin (m+1)) p,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ d (some p) ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l * side q)) →
    ‖z‖ₑ * packet9RouteBWeightedRootedVacuumMass P Q A κ τ d F (some (Fin.last d)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l / 2) := by
  let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
  have hδo₀ : 0 ≤ δo := mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨Cchild, hCchild, hChild⟩ := packet9_vacuumChildExit_le_of_subwordCaps
    (κ := κ) (τ := τ) (Cmark := Cmark) D m hb' (add_nonneg hκ hτ) hRate hWide hθ hθ' hθ₂
    hθm h₁ hΓ hM hδo₀ hδo hsmall hK
  obtain ⟨Ccov, hCcov, hCov⟩ := packet9_vacuumCovarianceExit_le_of_subwordCaps
    (κ := κ) (τ := τ) (Cmark := Cmark) D m hb' (add_nonneg hκ hτ) hRate hWide hθ hθ' hθ₂
    hθm h₁ hΓ hM hδo₀ hδo hsmall hK
  let z : ℂ := ((m+1).factorial : ℂ) * (((μ ^ (m+1))⁻¹ : ℝ) : ℂ)
  refine ⟨2 * ‖z‖ * (Cchild + Ccov), by positivity, ?_⟩
  intro P Q J l j hj F A N d X Y ζ ξ s a z' hP hQ hDif hScaled hOldP hOldQ hScaledP hScaledQ hPair
    hReserveChild hReserveCov hSource hA hLocal hBirthLocal hOrdCost hIn
  have ha : 0 ≤ a := mul_nonneg ha₀ (pow_nonneg (decay_pos _).le _)
  let H (T : Item5PrimitivePrefix D) : Hist d := fun i => T.history i.val
  have hx : 1 + KernelChart.z (H X) = ζ := by
    change 1 + (if d < d then Q.history d else P.history d).2 = _
    rw [ite_eq_right (Nat.lt_irrefl d)]
  have hy : 1 + KernelChart.z (H Y) = ξ := by
    change 1 + (if d < d+1 then Q.history d else P.history d).2 = _
    rw [ite_eq_left (Nat.lt_succ_self d)]
  obtain ⟨_, hpSmall, _, _, _⟩ := hP.2.2.2.2.2.2 d le_rfl
  obtain ⟨_, hqSmall, _, _, _⟩ := hQ.2.2.2.2.2.2 d le_rfl
  obtain ⟨hζlo, hζhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hpSmall.trans hCz)
  obtain ⟨hξlo, hξhi⟩ := Item5PrescribedExpansion.ratio_norm_bounds (hqSmall.trans hCz)
  obtain ⟨_, _, _, hζnz, hξnz, _, _, hact⟩ :=
    P.covarianceBirth_ratioPrice_le_of_admissible Q hP hQ hDif hCz (le_rfl : d ≤ j+1)
  let g := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hg : 0 ≤ g := by unfold g; positivity
  have htime : decay (1 / 32) ^ d ≤ g := by
    rw [decay_pow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hh : (J : ℝ) ≤ d := by exact_mod_cast (show J ≤ d by rw [show d = J+l from hj]; omega)
    linarith only [hh]
  have haG : a ≤ a₀ * g := mul_le_mul_of_nonneg_left htime ha₀
  have hGain : ‖ξ‖ * a + ‖(Q.history d).2 - (P.history d).2‖ ≤ max 1 Cmark * g :=
    hact.trans (by
      calc
        _ ≤ (193 / 96 : ℝ) * (a₀ * g) := mul_le_mul_of_nonneg_left haG (by norm_num)
        _ = ((193 / 96 : ℝ) * a₀) * g := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCmark hg)
  let Z {r : ℕ} (k i : Fin (r+1)) := if i < k then Y else X
  have hBounds r (k i : Fin (r+1)) :=
    packet9_freshOrdinaryInputs_le_of_commonPredecessors k i hCommon P Q j F
      hδ hδε hb hM ha₀ hB₀ hP hQ hDif
  have hDiag r (k i : Fin (r+1)) (hi : i ≠ k) :
      inheritedEmptyChildBudget (Z k i) (Z k i) j F κ τ b (M*s) (fun _ => True) k i ≤ ENNReal.ofReal δo := by
    have hX := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
      P Q j (d+1) F hδ hδε hb hM hB₀ hP hQ hDif
    have hY := packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon
      P Q j (d+2) F hδ hδε hb hM hB₀ hP hQ hDif
    unfold Z
    split
    · simpa only [Nat.min_self, Y, d, s, δo] using hY
    · simpa only [min_eq_left (Nat.le_succ d), X, d, s, δo] using hX
  have hChild := hChild P Q J l j hj F A hScaled
    (by change (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z (H X)‖; rw [hx]; exact hζlo)
    (by change (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z (H Y)‖; rw [hy]; exact hξlo)
    (by change ‖1 + KernelChart.z (H X)‖ ≤ (97 / 96 : ℝ); rw [hx]; exact hζhi)
    (by
      change 4 * ((17 / 16 : ℝ) * (Real.sqrt (cΓ' / ‖1 + KernelChart.z (H X)‖) / b)) ≤ 1 / 2
      rw [hx]
      exact hReserveChild)
  have hSelFin : Item5OrdinaryRow.mass (emptyBirthPredecessorRows X d F τ (fun _ => True))
      κ b s s < ⊤ := by
    have he := hBounds 0 0 0
    dsimp only at he
    rw [ite_eq_left rfl] at he
    exact he.1
  have hChild := hChild hSelFin
    (fun r k i hi => (packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget (Z k i) (Z k i)
      j F κ τ b M k i ((hDiag r k i hi).trans_lt ENNReal.ofReal_lt_top)).1)
    (fun r k i hi => (packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget (Z k i) (Z k i)
      j F κ τ b M k i ((hDiag r k i hi).trans_lt ENNReal.ofReal_lt_top)).2)
  have hChild := hChild (by
    intro r k i
    have he := hBounds r k i
    dsimp only at he
    by_cases hi : i = k
    · simp only [hi, ite_true] at he ⊢
      refine he.2.trans (ENNReal.ofReal_le_ofReal ?_)
      let V := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
        2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) + 18 * (B₀ * δ)
      change ((Item5CenteredState.selection D d []).card : ℝ) * (V * a) ≤ max 1 Cmark * g
      calc
        _ ≤ ((Item5CenteredState.selection D d []).card : ℝ) * (V * (a₀ * g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haG (by unfold V; positivity)) (by positivity)
        _ = (((Item5CenteredState.selection D d []).card : ℝ) * (V * a₀)) * g := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hOrdCost hg
    · simpa only [hi, ite_false] using (ite_eq_right hi ▸ he).2)
  have hChild := hChild (by
    intro r owner k i hi
    exact packet9_vacuumBirthAllocatedSource_le_of_subwordCaps P Q J l j hj F A owner k i hi
      hκ hb'.le hCsrc ha₀ hL₀ hL₁ side hside hCaps hDif hA
      (hSource (Z k i) (by unfold Z; split <;> simp))
      (by
        change ‖1 + KernelChart.z (H (Z k i))‖ ≤ 2
        by_cases hi : i < k
        · rw [show Z k i = Y from ite_eq_left hi, hy]
          exact hξhi.trans (by norm_num)
        · rw [show Z k i = X from ite_eq_right hi, hx]
          exact hζhi.trans (by norm_num))
      hLocal hBirthLocal hIn)
  have hCov := hCov P Q J l j hj F A ha hOldP hOldQ hScaledP hScaledQ hPair hζnz hξnz hReserveCov
    (by
      intro r owner i hi
      have hn : i ≠ owner 0 := fun he => hi ⟨0, he.symm⟩
      have h := packet9_untouchedOrdinaryChild_le_of_commonPredecessors (owner 0) i hn hCommon
        P Q j (d+2) F hδ hδε hb hM hB₀ hP hQ hDif
      simpa only [Nat.min_self, Y, d, s, δo] using h)
    (by
      intro r owner i hi
      exact packet9_vacuumBirthCovarianceSource_le_of_subwordCaps P Q J l j F A owner i hi
        hκ hb'.le hCsrc hL₀ side hside (fun q hq => (hCaps q hq).1) hA
        (hSource Y (Or.inr rfl))
        (by change ‖1 + KernelChart.z (H Y)‖ ≤ 2; rw [hy]; exact hξhi.trans (by norm_num)) hLocal
        (fun q slots => hIn q slots (d+2))) hGain
  rw [packet9_lastVacuumMass_eq_add_byMark]
  apply (mul_le_mul_right (add_le_add hChild hCov) _).trans_eq
  change ‖z‖ₑ * _ = _
  have hcv : 0 ≤ Cchild * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l :=
    mul_nonneg (mul_nonneg hCchild (Real.rpow_nonneg (by norm_num) _)) (pow_nonneg (decay_pos _).le _)
  have hco : 0 ≤ Ccov * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l :=
    mul_nonneg (mul_nonneg hCcov (Real.rpow_nonneg (by norm_num) _)) (pow_nonneg (decay_pos _).le _)
  rw [← ENNReal.ofReal_add hcv hco, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg z)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51
end

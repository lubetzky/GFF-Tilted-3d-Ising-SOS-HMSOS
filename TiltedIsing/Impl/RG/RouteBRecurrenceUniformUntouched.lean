-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceSuccessorAdmissible
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedFee
public import TiltedIsing.Impl.RG.RouteBRecurrenceUniformActivity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Untouched successor fees at the uniform tested prices -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- In an untouched channel the cursor selects the physical or the
reference shell control. The local source price comes from the same
observation-scale bound at every tail depth. -/
theorem packet9RouteB_untouchedFee_of_admissible
    {D : KernelChart} (Y P : Item5PrescribedExpansion D)
    (J l p : ℕ) (hJ : 0 < J)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
    (hY : Y.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l))
    (hPY : P.DifferenceBudget Y κWide (2*b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1/32)^i) (J+l))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hRate : (κ+τ) * Real.sqrt (Real.sqrt 2) ≤ θ*κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2*θ ≤ 1/4)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9/100) (hsmall : Cz*δ^2 ≤ 1/96)
    (side : ℕ → ℝ) {B k K : ℝ} (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hside : ∀ q, 0 ≤ side q)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ B*k)
    (hObs : k * infraredScale D.shell J < 2) :
    let n := rest.length + 2
    let m := rest.length + 1
    let lam := c₁/cΓ
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M)*δ
    let L₀ := 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs) * (2*B)
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ)+2)^(n+2) * (1/2 : ℝ)^r)
    let w q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1/4)^l
    (∀ q < m, side q + L₀ ≤ K) →
    δo ≤ 1 → lam*δo ≤ 1 → lam*δo/2 ≤ (decay (1/4)-decay (3/4))/16 →
    (2 : ℝ)^((n : ℝ)-2) * (max 1 (cΓ/c₁))^n * K^n *
      ((max 1 lam)^(n+1) * arity.toReal) ≤ (decay (1/4)-decay (3/4))/8 * side m →
    (∀ q (slots : Fin (q+1) ↪o Fin n),
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (J+l) (some p) ≤
        ENNReal.ofReal (w q * side q)) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (J+l) (some p) ≤
      ENNReal.ofReal ((decay (1/4)-decay (3/4)) * (w m * side m) / 2) := by
  intro n m lam δo L₀ arity w hLower hδo hlam hGap hForce hIn
  let d := J+l
  let j := d-1
  have hj : j+1 = J+l := by dsimp [j, d]; omega
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hκWide : κ ≤ κWide := calc
    _ ≤ κ + τ := le_add_of_nonneg_right hτ
    _ ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right (by positivity)
        (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))
    _ ≤ θ * κWide := hRate
    _ ≤ _ := mul_le_of_le_one_left hWide (by linarith only [hθ₂])
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hLoc : 2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 *
      infraredScale D.shell (J+l) * Cs * (B*k)) ≤ L₀ * decay (1/4)^l := by
    have h := packet9_observationLocalPrice_le D.shell J l hB (le_rfl : B*k ≤ B*k) hObs
    calc
      _ = (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b^2 * Cs)) *
          (infraredScale D.shell (J+l) * (B*k)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp [L₀]; ring)
  let X := match p with
    | 0 => P.toPrimitive
    | r+1 => P.toPrimitive.replaceBefore Y.toPrimitive (min r (j+2))
  have hSelect : ∃ Z : Item5PrescribedExpansion D,
      Z.Admissible κWide (2*b) ρ Cend Cz Cs c₁ cΓ M δ 0 (J+l) ∧
      X.history (j+1) = Z.history (J+l) ∧ X.source (j+1) = Z.source (J+l) ∧
      X.paired (j+1) = Z.toPrimitive.paired (J+l) := by
    cases p with
    | zero => exact ⟨P, hP, by rw [← hj]; rfl, by rw [← hj]; rfl, by rw [← hj]⟩
    | succ p =>
      by_cases hp : j+1 < min p (j+2)
      · exact ⟨Y, hY, by change (if j+1 < min p (j+2) then Y.history (j+1) else P.history (j+1)) = _
                         rw [if_pos hp, hj],
          by change (if j+1 < min p (j+2) then Y.source (j+1) else P.source (j+1)) = _
             rw [if_pos hp, hj],
          by change (if j+1 < min p (j+2) then Y.toPrimitive.paired (j+1) else P.toPrimitive.paired (j+1)) = _
             rw [if_pos hp, hj]⟩
      · exact ⟨P, hP, by change (if j+1 < min p (j+2) then Y.history (j+1) else P.history (j+1)) = _
                         rw [if_neg hp, hj],
          by change (if j+1 < min p (j+2) then Y.source (j+1) else P.source (j+1)) = _
             rw [if_neg hp, hj],
          by change (if j+1 < min p (j+2) then Y.toPrimitive.paired (j+1) else P.toPrimitive.paired (j+1)) = _
             rw [if_neg hp, hj]⟩
  obtain ⟨Z, hZ, hHist, hSource, hPair⟩ := hSelect
  obtain ⟨hSrc, _, hHi, hNZ, hUnary, hBranch, ⟨hOld⟩, hPaired⟩ :=
    packet9RouteB_successorShell_of_admissible Z (J+l) hZ hκ hκWide hb' hΓ.le hdegree hsmall
  have hOld' : JetKernelTreeShellControl (Z.oldPair (J+l)) κ
      (infraredScale D.shell (j+1)) c₁ cΓ := by rwa [hj]
  have hRatio : (2*c₁)/(2*cΓ) = lam := by dsimp [lam]; field_simp
  have hRatio' : (2*cΓ)/(2*c₁) = cΓ/c₁ := by field_simp
  have hSelf := packet9_uniformSelfFee hb' hΓ.le hdegree hGap
  have h := packet9_untouchedOldChannel_le_twoCapFee_of_subwordCaps Y P J l j p hj first second rest
    A F (fun _ c => c.pivot) hCommon (by rwa [hj]) (by rwa [hj]) (by rwa [hj])
    hδ hδε hB₀ hκ hb hτ hM (c₁' := 2*c₁) (cΓ' := 2*cΓ) (by positivity) (by positivity)
    hRate hWide hθ hθ₂ side K L₀ Cs (B*k) hK hL₀ hCs hside hLower hA
    (decay (3/4)) hΓ.le hOld'
  dsimp only at h
  have hm : rest.length + 2 - 1 = rest.length + 1 := by omega
  rw [hRatio, hRatio'] at h
  simp only [hm] at h
  have hr : X.paired (j+1) = rescalePairing (Z.oldPair (J+l)) (1 + (X.history (j+1)).2) := by
    rw [hHist]
    exact hPair
  have hu : 1 / Real.sqrt (2 * ‖1 + (X.history (j+1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hHist]
    exact hUnary
  have hz : 1 + (X.history (j+1)).2 ≠ 0 ∧ ‖1 + (X.history (j+1)).2‖ ≤ 2 ∧
      1 / Real.sqrt (2 * ‖1 + (X.history (j+1)).2‖) +
        4 * (Real.sqrt ((2*cΓ) / ‖1 + (X.history (j+1)).2‖) / b) ≤ 1 := by
    rw [hHist]
    exact ⟨hNZ, hHi.trans (by norm_num), hBranch⟩
  have hs : ∀ e v w, ‖X.source (j+1) e v w‖ ≤ Cs := by rw [hSource]; exact hSrc
  have hp : D.item5ShellControl (j+1) (X.paired (j+1)) κWide (2*c₁) (2*cΓ) M := by
    rw [hPair, hj]
    exact hPaired
  have result := h hr hu hSelf hForce hs hp hz hδo hlam
    (by rw [hj]; exact hLoc) (by rw [hj]; exact hIn)
  simpa only [hj] using result

end TiltedIsing.Impl.RG.Weak51
end

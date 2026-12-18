-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitSwitches
public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitChildCaps
public import TiltedIsing.Impl.RG.RouteBRecurrencePastExitDecay

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedFiniteness
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinary
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import Mathlib.Tactic

/-! # Past scalar exit from the incoming two-cap estimates -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The past scalar exit of the two-cap recurrence on the same two
prescribed runs. The scalar prefactor multiplies the full switch
sum and the resulting coefficient is fixed before the tests. -/
theorem packet9_pastVacuumExit_le_of_subwordCaps
    {D : KernelChart} (m : ℕ)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (hθm : 2 * θ * (m : ℝ) ≤ 3 / 128)
    (side cap : ℕ → ℝ) (K L₀ COrd Csrc μ : ℝ)
    (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hOrd : 0 ≤ COrd) (hC : 0 ≤ Csrc)
    (hside : ∀ q, 0 ≤ side q) (hCaps : ∀ q ≤ m, cap q ≤ K ∧ side q + L₀ ≤ K)
    (hδo : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1)
    (hsmall : (c₁' / cΓ') * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y P : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
      (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ) {N : ℝ},
    let d := j + 1
    let ζ := 1 + (P.history d).2
    let z := ((m + 1).factorial : ℂ) * (((μ ^ (m + 1))⁻¹ : ℝ) : ℂ)
    let s := infraredScale D.shell d
    P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 d →
    Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 d →
    P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) d →
    D.item5ShellControl d (P.toPrimitive.paired d) κWide c₁' cΓ' M →
    (ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧ 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 / 2) →
    (∀ e v w, ‖P.source d e v w‖ ≤ Csrc) →
    (∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N) →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * Csrc * N) ≤ L₀ * decay (1 / 4) ^ l →
    B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j) ≤
      COrd * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) →
    (∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ d t ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l *
          (if t.isNone then cap q else side q))) →
    ‖z‖ₑ * (∑ t ∈ Finset.univ.erase (some (Fin.last d)),
      packet9RouteBWeightedRootedVacuumMass P Y A κ τ d F t) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l / 2) := by
  let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
  have hδo₀ : 0 ≤ δo := mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  obtain ⟨Cstar, hCstar, hAll⟩ := packet9_pastVacuumAritySeries_le_observationDecay D.shell m
    (lam := c₁' / cΓ') (ratio := cΓ' / c₁') (K := K) (Cmark := COrd)
    (by positivity) (by positivity) hθ hθ' hδo₀ hδo hsmall (zero_le_one.trans hK) hθm
  let z : ℂ := ((m + 1).factorial : ℂ) * (((μ ^ (m + 1))⁻¹ : ℝ) : ℂ)
  refine ⟨2 * ‖z‖ * Cstar, by positivity, ?_⟩
  intro Y P J l j hj F A N d ζ z' s hP hY hD hpair hζ hΓs hA hLocal hOrdinaryRestart hIn
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  let L (u : Option (Fin d)) := u.elim X (fun t => X.replaceBefore Z t.val)
  let R (u : Option (Fin d)) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
  have hHistory (u : Option (Fin d)) : (L u).history d = P.history d := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have hSource (u : Option (Fin d)) : (L u).source d = P.source d := by
    cases u with
    | none => rfl
    | some t => exact ite_eq_right (Nat.not_lt_of_ge t.isLt.le)
  have hΓL u e v w : ‖(L u).source d e v w‖ ≤ Csrc := by rw [hSource]; exact hΓs e v w
  have hsourced u r (owner : Fin (m + 1) → Fin (r + 1)) k i (hi : i ∈ Set.range owner) :=
    packet9_inheritedSourcedChild_lt_top_of_incoming Y P j F A owner k i hi
      hκ (zero_le_one.trans hb) hC (fun a => (hA a).1)
      (fun q slots t => (hIn q slots t).trans_lt ENNReal.ofReal_lt_top) u (hΓL u)
  have hordinary u (r : ℕ) (k i : Fin (r + 1)) :=
    packet9_inheritedEmptyChild_lt_top_of_commonPredecessors k i hCommon P Y j F u hδ hδε hb hM ha₀ hB₀ hP hY hD
  have hzeta (u : Option (Fin d)) :
      let zu := 1 + KernelChart.z (fun a : Fin (d + 1) => (L u).history a.val)
      zu ≠ 0 ∧ 4 * (Real.sqrt (cΓ' / ‖zu‖) / b) ≤ 1 / 2 := by
    change (1 + ((L u).history d).2) ≠ 0 ∧
      4 * (Real.sqrt (cΓ' / ‖1 + ((L u).history d).2‖) / b) ≤ 1 / 2
    rw [hHistory]
    exact ⟨hζ.1, hζ.2.2⟩
  have hrows := packet9_pastVacuumRows_le_inheritedProducts P Y j F A (zero_lt_one.trans_le hb)
    (add_nonneg hκ hτ) hRate hWide hθ hθ' h₁ hΓ hM hpair hzeta hsourced hordinary
  let B (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1)) :=
    ∑ u : Option (Fin d), ∏ i, if i ∈ Set.range owner then
      packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i
    else inheritedEmptyChildBudget (L u) (R u) j F κ τ b (M * s) (fun _ => True) k i
  have hprod r (owner : Fin (m + 1) → Fin (r + 1)) k :=
    packet9_pastVacuumProduct_le_of_subwordCaps Y P J l j hj F A owner k hκ (zero_le_one.trans hb) hC hθ₂
      (fun _ => κ) (fun _ => τ) (fun _ => le_rfl) (fun _ => le_rfl)
      side cap K L₀ COrd hK hL hOrd hside hCaps (ENNReal.ofReal δo) hA hΓL
      (fun u => by rw [hHistory]; exact hζ.2.1) hIn hLocal
      (fun u i hi => packet9_inheritedOrdinarySibling_le_of_commonPredecessors
        k i hi hCommon P Y j F u hδ hδε hb hM hB₀ hP hY hD)
      ((packet9_inheritedOrdinaryChild_sum_le_of_commonPredecessors
        k hCommon P Y j F hδ hδε ha₀ hB₀ hP hY hD).trans (ENNReal.ofReal_le_ofReal hOrdinaryRestart))
  have hout := hAll J l B (fun r owner k => by
    have hh := hprod r owner k
    rw [← ENNReal.ofReal_pow hδo₀] at hh
    have he : Finset.univ.filter (fun i => i ∈ Set.range owner) = Finset.univ.image owner := by
      ext i
      simp [Set.mem_range]
    simpa only [B, L, R, X, Z, s, d, hj, he] using hh)
  have htotal := hrows.trans (by simpa only [B, s, d, ← hj] using hout)
  refine (mul_le_mul' le_rfl htotal).trans_eq ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  change ‖z‖ * (Cstar * 2 ^ (-(1 / 128 : ℝ) * J) * decay (1 / 4) ^ l) = _
  ring

end TiltedIsing.Impl.RG.Weak51
end

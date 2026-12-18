-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedStep

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope
import Mathlib.Tactic

/-! # The untouched channel in the simultaneous two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Pay the untouched old channel from the unmarked cap, using the
carry gap for the unary, full-word, and strict-subword contributions. -/
theorem packet9_unmarkedSuccessorOldMass_le_twoCapFee_of_branchBound
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G) (hm : m ≠ 0)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (J l j p : ℕ)
    {κ b τ c₁ cΓ c₁' cΓ' : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (h₁' : 0 < c₁') (hΓ' : 0 < cΓ')
    {g : JetKernelOneStepPairingData G.p}
    (S : JetKernelTreeShellControl g κ (infraredScale G.shell (j + 1)) c₁ cΓ)
    (θ α U K δ : ℝ) (hU : 0 ≤ U) (hK : 1 ≤ K) (hδ : 0 ≤ δ) :
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 2))
    let d := decay (1 / 4)
    let n := m + 1
    let w := packet9RouteBSubwordWeight G.shell θ J m (some 0) * d ^ l
    let lam := c₁' / cΓ'
    let self := jetKernelOneStepSelfConstant * cΓ / b ^ 2
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)
    let κ₁ := (2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n
    let κ₂ := (max 1 lam) ^ (n + 1)
    let force := κ₁ * K ^ n * (κ₂ * arity.toReal)
    X.paired (j + 1) = rescalePairing g (1 + (X.history (j + 1)).2) →
    1 + (X.history (j + 1)).2 ≠ 0 →
    1 / Real.sqrt (2 * ‖1 + (X.history (j + 1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 →
    self + lam * δ / 2 ≤ 3 * (d - α) / 8 →
    force ≤ (d - α) / 8 * U →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some p) ≤ ENNReal.ofReal (w * U) →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (X.unchangedWickAddresses (j + 1) false)) A κ b (infraredScale G.shell (j + 2)) ≤
      ENNReal.ofReal (w * U) * ENNReal.ofReal (lam * δ / 2) +
        ENNReal.ofReal κ₁ * (ENNReal.ofReal (w * K ^ n) * (ENNReal.ofReal κ₂ * arity)) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) (some p) ≤
      ENNReal.ofReal ((d - α) * (w * U) / 2) := by
  intro X d n w lam self arity κ₁ κ₂ force hpair hζ hreserve hSelf hForce hM hBranch
  have hw : 0 ≤ w := by
    have hs : 0 ≤ infraredScale G.shell J := (div_pos G.shell.dStar.property (by positivity)).le
    unfold w packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hs _) (pow_nonneg (decay_pos _).le _)
  have hself₀ : 0 ≤ self := div_nonneg
    (mul_nonneg jetKernelOneStepSelfConstant_nonneg hΓ) (by positivity)
  have hlam : 0 ≤ lam := div_nonneg h₁'.le hΓ'.le
  have hκτη : 0 ≤ κ₁ := by unfold κ₁; positivity
  have hκ₂ : 0 ≤ κ₂ := by unfold κ₂; positivity
  have hpoly : arity ≠ ⊤ := (Env.allocationArity_tsum_lt_top n).ne
  have hseries : ENNReal.ofReal κ₁ *
      (ENNReal.ofReal (w * K ^ n) * (ENNReal.ofReal κ₂ * arity)) =
      ENNReal.ofReal (w * force) := by
    rw [← ENNReal.ofReal_toReal hpoly,
      ← ENNReal.ofReal_mul hκ₂, ← ENNReal.ofReal_mul (by positivity [hw]),
      ← ENNReal.ofReal_mul hκτη]
    congr 1
    unfold force
    ring
  have hX : SourceLaw X.initial := by
    cases p with
    | zero => exact hP
    | succ k => exact hY
  refine (packet9_unmarkedSuccessorOldMass_le_unary_add_branch Y P hm A F (j + 1) p
    (τ := τ) hκ hb S hX hpair hζ hreserve).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hM) hBranch).trans ?_
  change ENNReal.ofReal self * ENNReal.ofReal (w * U) + _ ≤ _
  rw [hseries, ← ENNReal.ofReal_mul hself₀, ← ENNReal.ofReal_mul (mul_nonneg hw hU),
    ← ENNReal.ofReal_add (by positivity [hw]) (by unfold force; positivity [hw]),
    ← ENNReal.ofReal_add (by positivity [hw]) (by positivity [hw])]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = w * ((self + lam * δ / 2) * U + force) := by ring
    _ ≤ w * ((3 * (d - α) / 8) * U + ((d - α) / 8) * U) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hSelf hU) hForce) hw
    _ = _ := by ring

section

variable {D : KernelChart} (Y P : Item5PrescribedExpansion D) (J l j p : ℕ) (hj : j + 1 = J + l)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (side : ℕ → ℝ) (K L₀ C N : ℝ)
    (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hC : 0 ≤ C)
    (hside : ∀ q, 0 ≤ side q) (hLower : ∀ q < rest.length + 1, side q + L₀ ≤ K)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N)

include first second hj pivot hCommon hP hY hD hδ hδε hB₀ hκ hb hτ hM h₁ hΓ hRate hWide hθ hθ₂ hK hL hC hside hLower hA

variable (α : ℝ) (hcΓ : 0 ≤ cΓ) {g : JetKernelOneStepPairingData D.p}
    (S₀ : JetKernelTreeShellControl g κ (infraredScale D.shell (j + 1)) c₁ cΓ)

include hcΓ S₀

/-- The higher-order untouched recurrence channel fits the unmarked
fee at every cursor on the incoming two-cap invariant. -/
theorem packet9_untouchedOldChannel_le_twoCapFee_of_subwordCaps :
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 2))
    let ζ := 1 + (X.history (j + 1)).2
    let s := infraredScale D.shell (j + 1)
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let w q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let capAt q := ENNReal.ofReal (w q * side q)
    let n := rest.length + 2
    let lam := c₁' / cΓ'
    let self := jetKernelOneStepSelfConstant * cΓ / b ^ 2
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)
    let force := (2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n *
      K ^ n * ((max 1 lam) ^ (n + 1) * arity.toReal)
    X.paired (j + 1) = rescalePairing g ζ →
    1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5 →
    self + lam * δo / 2 ≤ 3 * (decay (1 / 4) - α) / 8 →
    force ≤ (decay (1 / 4) - α) / 8 * side (n - 1) →
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C) →
    D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁' cΓ' M →
    (ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧ 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1) →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin n),
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) (some p) ≤ capAt q) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) (some p) ≤
      ENNReal.ofReal ((decay (1 / 4) - α) * (w (n - 1) * side (n - 1)) / 2) := by
  intro X ζ s δo w capAt n lam self arity force hrescale hreserve hSelf hForce hΓs hpair hz
    hδo hlam hLocal hIn
  have hBranch := packet9_untouchedWickBranch_le_of_subwordCaps Y P J l j p hj first second rest
    A F pivot hCommon hP hY hD hδ hδε hB₀ hκ hb hτ hM h₁ hΓ hRate hWide hθ hθ₂
    side K L₀ C N hK hL hC hside hLower hA hΓs hpair hz hδo hlam hLocal hIn
  have hn : n - 1 = rest.length + 1 := by unfold n; omega
  let idSlots := (OrderIso.refl (Fin n)).toOrderEmbedding
  have hId : A ∘ idSlots = A := rfl
  have hFull : packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some p) ≤ capAt (n - 1) := by
    have hi := hIn (rest.length + 1) idSlots
    rw [hId] at hi
    simpa only [hn] using hi
  refine packet9_unmarkedSuccessorOldMass_le_twoCapFee_of_branchBound Y P
    (Nat.succ_ne_zero rest.length) hY.2.2.1 hP.2.2.1 A F J l j p hκ (zero_lt_one.trans_le hb)
    hcΓ h₁ hΓ S₀ θ α (side (n - 1)) K δo (hside _) hK
    (mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ)
    hrescale hz.1 hreserve hSelf hForce ?_ ?_
  · simpa only [capAt, w, hn] using hFull
  · rw [infraredScale_succ D.shell (j + 1)]
    dsimp only at hBranch ⊢
    convert hBranch using 1
    have hm : rest.length + 2 - 1 = rest.length + 1 := by omega
    have he : rest.length + 1 + 1 = rest.length + 2 := by omega
    simp only [hn, hm, δo, Nat.succ_eq_add_one, he]

end

end TiltedIsing.Impl.RG.Weak51
end

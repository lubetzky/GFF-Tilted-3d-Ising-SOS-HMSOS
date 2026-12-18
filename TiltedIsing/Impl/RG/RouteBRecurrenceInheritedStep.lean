-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedBranchCaps
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedFee

/-! # The higher-order inherited channel of the two-cap recurrence -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The higher-order marked old channel fits its recurrence fee under
the incoming two-cap invariant and the scalar reserve inequalities.
The full-word ordinary mark charges the unmarked cap. -/
theorem packet9_inheritedOldChannel_le_twoCapFee_of_subwordCaps
    {D : KernelChart} (Y P : Item5PrescribedExpansion D) (J l j : ℕ) (hj : j + 1 = J + l)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (S₀ : JetKernelTreeShellControl (P.oldPair (j + 1)) κ (infraredScale D.shell (j + 1)) c₁ cΓ)
    (hcΓ : 0 ≤ cΓ) (α : ℝ)
    (side cap : ℕ → ℝ) (K L₀ COrd C N : ℝ)
    (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hOrd : 0 ≤ COrd) (hC : 0 ≤ C)
    (hside : ∀ q, 0 ≤ side q) (hcap : ∀ q, 0 ≤ cap q)
    (hLower : ∀ q < rest.length + 1, cap q ≤ K ∧ side q + L₀ ≤ K)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N) :
    let ζ := 1 + (P.history (j + 1)).2
    let s := infraredScale D.shell (j + 1)
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let V := ENNReal.ofReal (COrd * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J))
    let w q t := packet9RouteBSubwordWeight D.shell θ J q t * decay (1 / 4) ^ l
    let capAt q (t : Option ℕ) := ENNReal.ofReal (w q t * (if t.isNone then cap q else side q))
    let n := rest.length + 2
    let self := jetKernelOneStepSelfConstant * cΓ / b ^ 2
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)
    let lam := c₁' / cΓ'
    let force := (2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n *
      (K ^ n * max 1 COrd) * ((max 1 lam) ^ (n + 1) * arity.toReal)
    1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5 →
    self + lam * δo / 2 ≤ 3 * (decay (1 / 4) - α) / 8 →
    side (n - 1) * COrd * (lam / 2) + force ≤ (decay (1 / 4) - α) / 8 * cap (n - 1) →
    (∀ e v w, ‖P.source (j + 1) e v w‖ ≤ C) →
    D.item5ShellControl (j + 1) (P.toPrimitive.paired (j + 1)) κWide c₁' cΓ' M →
    (ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧ 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1) →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    ENNReal.ofReal (B₀ * (a₀ * (1 + (1 - decay (1 / 4) / decay (1 / 32))⁻¹) * decay (1 / 32) ^ j)) ≤ V →
    (∀ q (slots : Fin (q + 1) ↪o Fin n) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) t ≤ capAt q t) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) none ≤
      ENNReal.ofReal ((decay (1 / 4) - α) * (w (n - 1) none * cap (n - 1)) / 2) := by
  intro ζ s δo V w capAt n self arity lam force hreserve hSelf hForce hΓs hpair hz
    hδo hlam hLocal hV hIn
  have hBranch := packet9_inheritedWickBranch_le_of_twoCapInputs Y P J l j hj first second rest
    A F pivot hCommon hP hY hD hδ hδε ha₀ hB₀ hκ hb hτ hM h₁ hΓ hRate hWide hθ hθ₂
    side cap K L₀ COrd C N hK hL hOrd hC hside hLower hA hΓs hpair hz hδo hlam hLocal hV hIn
  have hn : n - 1 = rest.length + 1 := by unfold n; omega
  let idSlots := (OrderIso.refl (Fin n)).toOrderEmbedding
  have hId : A ∘ idSlots = A := rfl
  have hInFull : packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none ≤ capAt (n - 1) none := by
    have hi := hIn (rest.length + 1) idSlots none
    rw [hId] at hi
    simpa only [hn] using hi
  have hsP : SourceLaw P.toPrimitive.initial := hP.2.2.1
  have hsY : SourceLaw Y.toPrimitive.initial := hY.2.2.1
  refine packet9_markedSuccessorOldMass_le_twoCapFee_of_branchBound Y P
    (Nat.succ_ne_zero rest.length) hsY hsP A F J l j hκ (zero_lt_one.trans_le hb) hcΓ h₁ hΓ
    S₀ hz.1 hreserve θ α (side (n - 1)) (cap (n - 1)) K COrd δo (hside _) (hcap _) hK hOrd
    (mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ)
    hSelf hForce ?_ ?_
  · simpa only [capAt, w, hn, Option.isNone_none, ite_true] using hInFull
  · simpa only [capAt, w, hn, n, Option.isNone_none, Option.isNone_some, ite_true, ite_false,
      Bool.false_eq_true] using hBranch

end TiltedIsing.Impl.RG.Weak51
end

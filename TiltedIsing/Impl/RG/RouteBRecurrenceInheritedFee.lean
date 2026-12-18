-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedWick

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchArityEnvelope
import Mathlib.Tactic

/-! # Absorb the inherited branch in the marked two-cap fee -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The marked full-order term is paid by the marked cap. The ordinary-
marked full-order term uses the unmarked cap, and the strict-subword
series uses only the common lower-order cap. -/
theorem packet9_markedSuccessorOldMass_le_twoCapFee_of_branchBound
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G) (hm : m ≠ 0)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (J l j : ℕ)
    {κ b τ c₁ cΓ c₁' cΓ' : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (h₁' : 0 < c₁') (hΓ' : 0 < cΓ')
    (S : JetKernelTreeShellControl (P.oldPair (j + 1)) κ (infraredScale G.shell (j + 1)) c₁ cΓ)
    (hζ : 1 + (P.history (j + 1)).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (P.history (j + 1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (θ α U T K C δ : ℝ) (hU : 0 ≤ U) (hT : 0 ≤ T) (hK : 1 ≤ K) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    let d := decay (1 / 4)
    let n := m + 1
    let w (t : Option ℕ) := packet9RouteBSubwordWeight G.shell θ J m t * d ^ l
    let gain := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
    let lam := c₁' / cΓ'
    let self := jetKernelOneStepSelfConstant * cΓ / b ^ 2
    let arity := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r)
    let κ₁ := (2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n
    let κ₂ := (max 1 lam) ^ (n + 1)
    let force := κ₁ * (K ^ n * max 1 C) * (κ₂ * arity.toReal)
    self + lam * δ / 2 ≤ 3 * (d - α) / 8 →
    U * C * (lam / 2) + force ≤ (d - α) / 8 * T →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none ≤ ENNReal.ofReal (w none * T) →
    packet9RouteBInheritedWickMass Y P A F κ b τ j false ≤
      (ENNReal.ofReal (w none * T) * ENNReal.ofReal (lam * δ / 2) +
        ENNReal.ofReal (w (some 0) * U) * ENNReal.ofReal (C * gain) * ENNReal.ofReal (lam / 2)) +
      ENNReal.ofReal κ₁ * (ENNReal.ofReal (w none * K ^ n * max 1 C) * (ENNReal.ofReal κ₂ * arity)) →
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) none ≤
      ENNReal.ofReal ((d - α) * (w none * T) / 2) := by
  intro d n w gain lam self arity κ₁ κ₂ force hSelf hForce hM hBranch
  have hw t : 0 ≤ w t := by
    have hs : 0 ≤ infraredScale G.shell J := (div_pos G.shell.dStar.property (by positivity)).le
    unfold w packet9RouteBSubwordWeight
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs _) ?_) (pow_nonneg (decay_pos _).le _)
    split <;> positivity
  have hwg : w (some 0) * gain = w none := by
    unfold w gain packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ite_false, ite_true, mul_one]
    ring
  have hself₀ : 0 ≤ self := div_nonneg
    (mul_nonneg jetKernelOneStepSelfConstant_nonneg hΓ) (by positivity)
  have hlam : 0 ≤ lam := div_nonneg h₁'.le hΓ'.le
  have hgain : 0 ≤ gain := by unfold gain; positivity
  have hκ₁ : 0 ≤ κ₁ := by unfold κ₁; positivity
  have hκ₂ : 0 ≤ κ₂ := by unfold κ₂; positivity
  have hpoly : arity ≠ ⊤ := (Env.allocationArity_tsum_lt_top n).ne
  have hprod : ENNReal.ofReal (w (some 0) * U) * ENNReal.ofReal (C * gain) *
      ENNReal.ofReal (lam / 2) = ENNReal.ofReal (w none * (U * C * (lam / 2))) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw _) hU),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hw _) hU) (mul_nonneg hC hgain)), ← hwg]
    congr 1
    ring
  have hseries : ENNReal.ofReal κ₁ *
      (ENNReal.ofReal (w none * K ^ n * max 1 C) * (ENNReal.ofReal κ₂ * arity)) =
      ENNReal.ofReal (w none * force) := by
    rw [← ENNReal.ofReal_toReal hpoly,
      ← ENNReal.ofReal_mul hκ₂, ← ENNReal.ofReal_mul (by positivity [hw none]),
      ← ENNReal.ofReal_mul hκ₁]
    congr 1
    unfold force
    ring
  refine (packet9_markedSuccessorOldMass_le_unary_add_branches Y P hm hY hP A F j
    (τ := τ) hκ hb S hζ hreserve).trans ?_
  refine (add_le_add (mul_le_mul' le_rfl hM) hBranch).trans ?_
  change ENNReal.ofReal self * ENNReal.ofReal (w none * T) + _ ≤ _
  rw [hprod, hseries, ← ENNReal.ofReal_mul hself₀, ← ENNReal.ofReal_mul (mul_nonneg (hw none) hT)]
  rw [← ENNReal.ofReal_add (by positivity [hw none]) (by positivity [hw none]),
    ← ENNReal.ofReal_add (by positivity [hw none]) (by
      unfold force
      positivity [hw none]),
    ← ENNReal.ofReal_add (by positivity [hw none]) (by
      unfold force
      positivity [hw none])]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = w none * ((self + lam * δ / 2) * T + (U * C * (lam / 2) + force)) := by ring
    _ ≤ w none * ((3 * (d - α) / 8) * T + ((d - α) / 8) * T) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hSelf hT) hForce) (hw none)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Weak51
end

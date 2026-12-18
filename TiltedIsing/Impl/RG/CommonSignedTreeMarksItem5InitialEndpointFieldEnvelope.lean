-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCarryEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialEndpointWick

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import Mathlib.Tactic

/-! # The complete marked sampler input at the initial endpoint switch -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The separate endpoint switch bounds the full field input on the
common cutoff. The identity carry uses the initial endpoint budget, and
a distinct ordinary endpoint can occur only in the Wick branches. -/
theorem markedTrimInput_initialEndpoint_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let Y := X.replaceBefore Q.toPrimitive 0
      let s := infraredScale D.shell 0
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (item5RelativeOccurrenceRow (X.markedTrimInput Y 0)
        (X.markedTrimInputTransport Y 0 m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag))
        κ b s (infraredScale D.shell 1))
        (ENNReal.ofReal (C * (if tag then q else 1) * aIn)) := by
  obtain ⟨Cw, hCw, hWick⟩ :=
    sourceWick_initialEndpoint_env_of_admissible hb h₁ hΓ hM hρ hdegree m
  let Cc := (ρ ^ (m + 1))⁻¹
  have hCc : 0 ≤ Cc := by unfold Cc; positivity
  refine ⟨Cc + (Cw + Cw), add_pos_of_nonneg_of_pos hCc (add_pos hCw hCw), ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall
    hP hQ hPQ hpTag hqTag X Y s keep tag
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let act : ℝ := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hSeed : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
      κWide b s ρ ≤ ENNReal.ofReal aIn :=
    (sourceEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hPQ.2.2.1
  have hPred := X.initialSourceChangeOccurrence_env_of_endpointMass Y hP.2.2.2.2.1 hQ.2.2.2.2.1
    hκ (zero_le_one.trans hb) hρ hτ hwide m F (keep tag) hSeed
  have hCarry := X.initialCarry_env_of_predecessor Y rfl rfl hP.1 m F w κ b (zero_le_one.trans hb) hPred
  have hW := hWick P Q J F tags hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hQ hPQ hpTag hqTag
  have hm := X.markedTrimInput_env_of_arityEnvelopes_and_carry Y 0 m F w κ b _ _ _
    hCarry (hW true tag) (hW false tag)
  refine hm.of_le (fun _ _ => le_rfl) ?_
  have hc : @ite ENNReal (keep tag []) (Classical.propDecidable _)
      (ENNReal.ofReal aIn / ENNReal.ofReal (ρ ^ (m + 1))) 0 ≤
      ENNReal.ofReal (Cc * act * aIn) := by
    cases tag
    · have hk : keep false [] := by simp [keep]
      simp only [hk, ite_true]
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (pow_pos hρ _),
        ← ENNReal.ofReal_mul hPQ.1]
      simp only [act, Bool.false_eq_true, ite_false, mul_one, Cc, mul_comm, le_refl]
    · have hk : ¬ keep true [] := by simp [keep]
      simp only [hk, ite_false, zero_le]
  let A := ENNReal.ofReal (Cw * act * aIn)
  refine (add_le_add hc (le_refl (A + A))).trans ?_
  have hww : 0 ≤ Cw * act * aIn := mul_nonneg (mul_nonneg hCw.le hact) hPQ.1
  have hcc : 0 ≤ Cc * act * aIn := mul_nonneg (mul_nonneg hCc hact) hPQ.1
  rw [← ENNReal.ofReal_add hww hww, ← ENNReal.ofReal_add hcc (add_nonneg hww hww)]
  change ENNReal.ofReal (Cc * act * aIn + (Cw * act * aIn + Cw * act * aIn)) ≤
    ENNReal.ofReal ((Cc + (Cw + Cw)) * act * aIn)
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasThinBound

/-! # The numerical `thin` bound `e^{-c β^{2/5} |P|}` of the marked envelope

Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]: with `d_β = β^{-1/10}`, `B ≍ √β`, extracting half the energy and applying the
a priori bound at `t = β/2`,
`|c^thin_β(P)| ≤ e^{-β d_β s/(2B)} e^{(3δ_{β/2} + ε^I_{β/2-δ_{β/2}}) s} ≤ e^{-c β^{2/5} s}`
since `β d_β / B ≍ β^{1-1/10-1/2} = β^{2/5}`.

Here the full chain is formalized: `interfaceGasThinEnvelope_le` (extraction) and
`interfaceMarkedGas_envelope_le_budget` at `t' = β/2` (the budget), and the elementary arithmetic below, with `c = 1/16`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

/-- Elementary arithmetic: `β · β^{-1/10} = β^{2/5} · √β`. -/
theorem interface_beta_rpow_identity (β : ℝ) (hβ : 0 < β) :
    β * β ^ (-(1 / 10 : ℝ)) = β ^ (2 / 5 : ℝ) * Real.sqrt β := by
  have h1 : β * β ^ (-(1 / 10 : ℝ)) = β ^ (1 + (-(1 / 10 : ℝ))) := by
    rw [Real.rpow_add hβ, Real.rpow_one]
  have h2 : β ^ (2 / 5 : ℝ) * Real.sqrt β = β ^ (2 / 5 + 1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add hβ]
  rw [h1, h2]
  congr 1
  norm_num

/-- The exponent estimate: if `0 < B`, `B ≤ 4 √β`, `0 ≤ c' ≤ √β` then `(β/2) β^{-1/10} / max(B, c') ≥ β^{2/5} / 8`. -/
theorem interface_thin_exponent_ge (β Bc c' : ℝ) (hβ : 0 < β) (hBc : 0 < Bc)
    (hBc4 : Bc ≤ 4 * Real.sqrt β) (hc' : c' ≤ Real.sqrt β) :
    β ^ (2 / 5 : ℝ) / 8 ≤ (β / 2) * β ^ (-(1 / 10 : ℝ)) / max Bc c' := by
  have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hK : 0 < max Bc c' := lt_of_lt_of_le hBc (le_max_left _ _)
  have hK4 : max Bc c' ≤ 4 * Real.sqrt β := max_le hBc4 (by linarith)
  have hd : 0 < β ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hid := interface_beta_rpow_identity β hβ
  calc β ^ (2 / 5 : ℝ) / 8 = (β / 2) * β ^ (-(1 / 10 : ℝ)) / (4 * Real.sqrt β) := by
        rw [div_eq_div_iff (by norm_num) (by positivity)]
        have : (β / 2) * β ^ (-(1 / 10 : ℝ)) = β ^ (2 / 5 : ℝ) * Real.sqrt β / 2 := by
          rw [← hid]; ring
        rw [this]; ring
    _ ≤ (β / 2) * β ^ (-(1 / 10 : ℝ)) / max Bc c' := by
        apply div_le_div_of_nonneg_left (by positivity) hK hK4

/-- **The numerical `thin` bound** (Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]): for every constant `Cc` there is `β₀` such that for `β ≥ β₀`, every
tiling `M`, every `0 < B_c ≤ 4 √β`, `0 ≤ c' ≤ Cc` (the high-cost threshold and the mark-footprint constant) and every
pattern `P`, the `thin` envelope at weight temperature `β` is at most `e^{-β^{2/5} |P| / 16}`. -/
theorem interfaceGasThinEnvelope_numeric {C₀ : ℕ} (U : InterfacePerturbation C₀) (Cc : ℝ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (Bc c' : ℝ), 0 < Bc → Bc ≤ 4 * Real.sqrt β →
      0 ≤ c' → c' ≤ Cc → ∀ P : Finset (InterfaceFaceOf n Θ₁ Θ₂),
      interfaceGasThinEnvelope U hn M β β Bc c' (β ^ (-(1 / 10 : ℝ))) P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) := by
  obtain ⟨Cb, t₀, hCb, hfat⟩ := interfaceMarkedGas_envelope_le_budget U
  have hA : 0 ≤ 5 * U.normC + Cb := by linarith [U.normC_pos]
  refine ⟨max (max 1 (2 * t₀)) (max (Cc ^ 2) ((16 * (5 * U.normC + Cb)) ^ (5 / 2 : ℝ))),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ hn M Bc c' hBc hBc4 hc'0 hc'Cc P
  have hβ1 : 1 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ0 : 0 < β := by linarith
  have ht0 : t₀ ≤ β / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    linarith
  have hCcβ : Cc ^ 2 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hApow : (16 * (5 * U.normC + Cb)) ^ (5 / 2 : ℝ) ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hc's : c' ≤ Real.sqrt β := by
    refine hc'Cc.trans ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact hCcβ
  -- the amplitude bound `5 δ' + ε' ≤ β^{2/5}/16`
  have hs16 : 16 * (5 * U.normC + Cb) ≤ β ^ (2 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hApow (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by positivity)] at h
    norm_num at h
    exact h
  have hK : 0 < max Bc c' := lt_of_lt_of_le hBc (le_max_left _ _)
  have hext := interfaceGasThinEnvelope_le U hn M β β (β / 2) Bc c' (β ^ (-(1 / 10 : ℝ))) hBc.le hc'0 hK
    (by linarith) P
  have hbud := hfat (β / 2) ht0 β hn M P
  refine hext.trans ?_
  refine (mul_le_mul' le_rfl hbud).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  -- the real inequality
  have hexp := interface_thin_exponent_ge β Bc c' hβ0 hBc hBc4 hc's
  set δ := U.normC * Real.exp (-U.normc * (β / 2)) with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hδle : δ ≤ U.normC := by
    have : Real.exp (-U.normc * (β / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [U.normc_pos])
    nlinarith [U.normC_pos]
  have hrate : interfacePositiveBudgetRate Cb (β / 2 - δ) ≤ Cb := by
    unfold interfacePositiveBudgetRate
    have : Real.exp (-(β / 2 - δ) / 64) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ β / 2 - δ := by
        have : U.normC ≤ β / 2 := by
          have h1 : U.normC ≤ 5 * U.normC + Cb := by linarith
          have h2 : 16 * (5 * U.normC + Cb) ≤ β ^ (2 / 5 : ℝ) := hs16
          have h3 : β ^ (2 / 5 : ℝ) ≤ β := by
            calc β ^ (2 / 5 : ℝ) ≤ β ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
              _ = β := Real.rpow_one β
          linarith
        linarith
      linarith)
    nlinarith
  have hPc : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
  have hamp : 5 * δ + interfacePositiveBudgetRate Cb (β / 2 - δ) ≤ β ^ (2 / 5 : ℝ) / 16 := by
    have : 5 * δ + interfacePositiveBudgetRate Cb (β / 2 - δ) ≤ 5 * U.normC + Cb := by linarith
    linarith
  have h1 : -(β - β / 2) * β ^ (-(1 / 10 : ℝ)) * (P.card : ℝ) / max Bc c' =
      -((β / 2) * β ^ (-(1 / 10 : ℝ)) / max Bc c') * (P.card : ℝ) := by
    field_simp
    ring
  rw [h1]
  have h2 : -((β / 2) * β ^ (-(1 / 10 : ℝ)) / max Bc c') + (5 * δ + interfacePositiveBudgetRate Cb (β / 2 - δ)) ≤
      -(β ^ (2 / 5 : ℝ) / 16) := by
    have : β ^ (2 / 5 : ℝ) / 8 = 2 * (β ^ (2 / 5 : ℝ) / 16) := by ring
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h2 hPc]

end

end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: Step 5 of the proof of Proposition 4.15 [`st:interface-completion-grassmann`]: `|c^thin_β(P)| ≤ e^{-β d_β s/(2B)} e^{(3δ_{β/2}+ε^I)s} ≤ e^{-c β^{2/5} s}`.
* `interfaceGasThinEnvelope_numeric U Cc`: `∃ β₀ ≥ 1, ∀ β ≥ β₀, ∀ {n Θ₁ Θ₂} hn M Bc c'`, `0 < Bc ≤ 4 √β`, `0 ≤ c' ≤ Cc`,
  `∀ P`: `interfaceGasThinEnvelope U hn M β β Bc c' (β^{-1/10}) P ≤ exp(-(β^{2/5}/16) |P|)`.
  Quantifier order: `U`, `Cc` fixed; `β₀` depends on `U` and `Cc` only.  The source's unspecified `c` is `1/16`;
  `d_β = β^{-1/10}` (`historyThinThreshold β`); the source's `B = 2⌈√β⌉ ≤ 4 √β` (`β ≥ 1`) and `historyBudget β = ⌈√β⌉`
  are both covered by `Bc ≤ 4√β`; `c' = 6 C_0` (`interfaceMarkFaces_card_le`) is covered by `c' ≤ Cc`.  The weight
  temperature is `t = β` (extraction at `t' = β/2`).  No premise.  PROVEN.
-/

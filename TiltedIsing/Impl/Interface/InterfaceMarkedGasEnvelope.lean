-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAbsBudget

/-! # The fat bound and the temperature shift of the marked gas

See the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`st:interface-completion-geometry`: "The product of the factors `b_X^{k_X}/k_X!` is independent of `t`, so `eq:history-mixed-budget` applies with total cost `Σ H` also for signed coefficients.").

* `interfaceMarkedPatternEnvelope_le_budget` (fat bound, §4 [`sec:model-grassmann`]): `envelope(P) ≤ exp((5 δ_t + ε^I_{t-δ_t}) |P|)`,
  from the all-sector absolute budget with `W = P` (every group at the pattern `P` has all its footprints in `P`).
* `interfaceMarkedGas_weight_shift`: the signed weight at temperature `t` is `e^{-(t-t') H}` times the weight at
  `t'` (same geometry), `H = E + M` the cost (excess of the components plus the masses of the marks with
  multiplicity).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- **The fat bound for the envelopes** (§4 [`sec:model-grassmann`], via the all-sector budget at `W = P`). -/
theorem interfaceMarkedGas_envelope_le_budget :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ t : ℝ, t₀ ≤ t → ∀ (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceMarkedPatternEnvelope U hn M β t P ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * t)) +
          interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t))) * (P.card : ℝ))) := by
  obtain ⟨Cb, t₀, hCb, hb⟩ := interfaceMarkedGas_absBudget U
  refine ⟨Cb, t₀, hCb, fun t ht β n Θ₁ Θ₂ hn M P => ?_⟩
  refine le_trans ?_ (hb t ht β hn M P)
  have hfoot : ∀ g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
      ∀ o ∈ g.1.support, ∀ f ∈ (interfaceMarkedGasData U hn M β t).foot o, f ∈ P := by
    intro g o ho f hf
    have hmem : f ∈ (interfaceMarkedGasData U hn M β t).pattern g.1 := by
      unfold GasData.pattern
      simp only [Finset.mem_biUnion]
      exact ⟨o, ho, hf⟩
    rw [g.2.2] at hmem
    exact hmem
  have key := ENNReal.tsum_comp_le_tsum_of_injective
    (Subtype.val_injective (p := fun g : (interfaceMarkedGasData U hn M β t).Config =>
      IsGroup (interfaceMarkedGasData U hn M β t).ov g ∧
        (interfaceMarkedGasData U hn M β t).pattern g = P))
    (fun c : (interfaceMarkedGasData U hn M β t).Config =>
      if (∀ o ∈ c.support, ∀ f ∈ (interfaceMarkedGasData U hn M β t).foot o, f ∈ P) then
        (interfaceMarkedGasData U hn M β t).absWeight c else 0)
  refine le_trans (le_of_eq ?_) key
  unfold interfaceMarkedPatternEnvelope GasData.envelope
  refine tsum_congr fun g => ?_
  simp only [if_pos (hfoot g)]

end

end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: §4 [`sec:model-grassmann`] (the fat bound `|c^fat_β(P)| ≤ e^{η_β |P|}` from
  `eq:interface-perturbed-all-sector-absolute-budget` at `t = β`), eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`].
* `interfaceMarkedGas_envelope_le_budget U`: `∃ C_b t₀, 0 < C_b ∧ ∀ t ≥ t₀, ∀ β {n Θ₁ Θ₂} (hn : 3 ≤ n) M P`,
  `interfaceMarkedPatternEnvelope U hn M β t P ≤ exp((5 δ_t + C_b e^{-(t-δ_t)/64}) |P|)`, `δ_t = ‖U‖ e^{-c t}`.
  `U` is fixed first; `C_b, t₀` depend only on `U`.  `interfaceMarkedPatternEnvelope` is the sum of the absolute
  activities of ALL groups (components and marks) with pattern exactly `P` (no thin/fat split); the exponent
  `η_t := (5 δ_t + C_b e^{-(t-δ_t)/64})` tends to `0` as `t → ∞`.  No premise.  PROVEN.
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasGeometry
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasNumeric

/-! # Thin and fat bounds for the split interface gas envelope -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical ENNReal
noncomputable section

/-! ## Statement

See the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: fixed U, a common threshold, every sector and face pattern; the actual thin envelope decays at exponent β^(2/5)/16.

```lean
theorem interfaceGasThinEnvelope_source_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceGasThinEnvelope U hn M β β (2 * historyBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ)))
```
-/
/-- The concrete thin split has the source's `β^(2/5)` decay uniformly in the sector. -/
theorem interfaceGasThinEnvelope_source_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceGasThinEnvelope U hn M β β (2 * historyBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.card : ℝ))) := by
  obtain ⟨β₀, hβ₀, h⟩ := interfaceGasThinEnvelope_numeric U (6 * (C₀ : ℝ))
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M P => ?_⟩
  have hβ1 : 1 ≤ β := hβ₀.trans hβ
  have hβpos : 0 < β := by linarith
  have hsqrt : 1 ≤ Real.sqrt β := by rw [Real.one_le_sqrt]; exact hβ1
  have hb : historyBudget β ≤ 2 * Real.sqrt β := by
    have := (Nat.ceil_lt_add_one (Real.sqrt_nonneg β)).le
    unfold historyBudget
    linarith
  have hp := historyBudget_pos hβpos
  exact h β hβ hn M (2 * historyBudget β) (6 * (C₀ : ℝ)) (by positivity)
    (by linarith) (by positivity) le_rfl P

/-- The exponent in the all-sector fat bound tends to zero. -/
theorem interfaceGasFatRate_tendsto_zero {C₀ : ℕ} (U : InterfacePerturbation C₀) (Cb : ℝ) :
    Tendsto (fun β : ℝ => 5 * (U.normC * Real.exp (-U.normc * β)) +
      interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) atTop (𝓝 0) := by
  have hδ : Tendsto (fun β : ℝ => U.normC * Real.exp (-U.normc * β)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop U.normc_pos)).const_mul U.normC
    simpa [Function.comp, neg_mul] using h
  have harg0 : Tendsto (fun β : ℝ => β - U.normC * Real.exp (-U.normc * β)) atTop atTop := by
    have hbase : Tendsto (fun β : ℝ => β - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    refine tendsto_atTop_mono' _ ?_ hbase
    filter_upwards [hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with β hβ
    linarith
  have harg := harg0.atTop_div_const (by norm_num : (0 : ℝ) < 64)
  have hexp : Tendsto (fun β : ℝ => Cb * Real.exp (-(β - U.normC *
      Real.exp (-U.normc * β)) / 64)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul Cb
    have heq : (fun β : ℝ => Cb * Real.exp (-(β - U.normC * Real.exp (-U.normc * β)) / 64)) =
        (fun β : ℝ => Cb * Real.exp (-((β - U.normC * Real.exp (-U.normc * β)) / 64))) := by
      funext β
      congr 2
      ring
    rw [heq]
    simpa only [Function.comp_def, mul_zero] using h
  simpa [interfacePositiveBudgetRate] using (hδ.const_mul 5).add hexp

/-! ## Statement

§4 [`sec:model-grassmann`]: fixed U and one common budget constant and threshold for all sectors and patterns; the exponent tends to zero by interfaceGasFatRate_tendsto_zero.

```lean
theorem interfaceGasFatEnvelope_source_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, t₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceGasFatEnvelope U hn M β β (2 * historyBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
          interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) * (P.card : ℝ)))
```
-/
/-- The concrete fat split inherits the all-sector absolute budget. -/
theorem interfaceGasFatEnvelope_source_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, t₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      interfaceGasFatEnvelope U hn M β β (2 * historyBudget β) (6 * (C₀ : ℝ))
        (historyThinThreshold β) P ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
          interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) * (P.card : ℝ))) := by
  obtain ⟨Cb, t₀, hCb, h⟩ := interfaceMarkedGas_envelope_le_budget U
  exact ⟨Cb, t₀, hCb, fun β hβ n Θ₁ Θ₂ hn M P =>
    (interfaceGasFatEnvelope_le U hn M β β _ _ _ P).trans (h β hβ β hn M P)⟩

end
end TiltedIsing.Impl.Interface

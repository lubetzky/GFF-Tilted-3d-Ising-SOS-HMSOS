-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveIdentity

/-! # Uniform primitive identity for all physical sectors -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- The absolute gas budget gives one summability threshold for all physical sectors. -/
theorem interfaceMarkedGas_summable_uniform :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      Summable (interfaceMarkedGasData U hn M β t).weight := by
  obtain ⟨Cb, t₀, hCb, hbudget⟩ := interfaceMarkedGas_absBudget U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M
  let G := interfaceMarkedGasData U hn M β t
  let W := interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M)
  have hW : ∀ c : G.Config, ∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W := by
    intro c o ho q hq
    exact interfaceMarkedGas_foot_subset_patch U hn M β t o hq
  have hb := hbudget t ht β hn M W
  change (∑' c : G.Config, (if (∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W) then
    G.absWeight c else 0)) ≤ _ at hb
  have hb' : (∑' c : G.Config, G.absWeight c) ≤
      ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * t)) +
        interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t))) * (W.card : ℝ))) := by
    calc
      _ = ∑' c : G.Config, (if (∀ o ∈ c.support, ∀ q ∈ G.foot o, q ∈ W) then
          G.absWeight c else 0) := tsum_congr fun c => (if_pos (hW c)).symm
      _ ≤ _ := hb
  have hf : ∑' c : G.Config, ENNReal.ofReal |G.weight c| ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa [G, GasData.absWeight] using hb'
  have hs := ENNReal.summable_toReal hf
  have ha : Summable (fun c : G.Config => |G.weight c|) := by
    simpa using hs
  exact ha.of_abs

/-- The compatible-family exponential expansion has a sector-uniform threshold. -/
theorem interfaceMarkedGas_sum_exp_uniform :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      let G := interfaceMarkedGasData U hn M β t
      Summable (fun 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} =>
        (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m)) ∧
      ∑' c : G.Config, G.weight c =
        ∑' 𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳},
          (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m) := by
  obtain ⟨t₀, hs⟩ := interfaceMarkedGas_summable_uniform U
  refine ⟨max t₀ (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)), ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M
  apply GasData.weight_tsum_eq_exp _ (hs t (le_trans (le_max_left _ _) ht) β hn M)
  intro 𝒳 hc
  exact interfaceMarkedGas_allowed_summable U hn M β t
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)) 𝒳 hc

/-! ## Primitive completion, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]

`interfaceMarkedGas_primitiveIdentity_uniform U : ∃ t₀, ∀ t ≥ t₀, ∀ β,
  ∀ {n Θ₁ Θ₂} (hn : 3 ≤ n) (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
  InterfaceMarkedGasPrimitiveIdentity U hn M β t`.
* The fixed admissible perturbation is `U`; `t₀` depends only on it.
* Every physical sector and its matching is quantified after the threshold.
* `β` fixes enlargement geometry; `t` fixes weights, including `t = β`.
* The conclusion is the exact gas partition sum equals the positive primitive completion.

Lean declaration verbatim:
```lean
theorem interfaceMarkedGas_primitiveIdentity_uniform :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂), InterfaceMarkedGasPrimitiveIdentity U hn M β t
```
-/
/-- The corrected gas equals the positive primitive completion uniformly over sectors. -/
theorem interfaceMarkedGas_primitiveIdentity_uniform :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂), InterfaceMarkedGasPrimitiveIdentity U hn M β t := by
  obtain ⟨t₀, hsum⟩ := interfaceMarkedGas_sum_exp_uniform U
  refine ⟨max t₀ (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)), ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M
  let G := interfaceMarkedGasData U hn M β t
  have ht₀ : t ≥ t₀ := le_trans (le_max_left _ _) ht
  have htU : U.threshold ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
  have ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  obtain ⟨hs, heq⟩ := hsum t ht₀ β hn M
  let F : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} → ℝ := fun 𝒳 =>
    (∏ B ∈ 𝒳.1, G.cw B) * Real.exp (∑' m, G.allowedWeight 𝒳.1 m)
  have hF (𝒳 : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳}) :
      F 𝒳 = Real.exp (-t * (interfaceGasFamilyHistory M ⟨𝒳.1, 𝒳.2⟩).excess +
        (interfaceContactFunctional U.family t (interfacePhysicalContactWorld U hn M.1)).U
          (interfacePhysicalContactFaces U hn M.1 M.2
            (interfaceGasFamilyHistory M ⟨𝒳.1, 𝒳.2⟩).periodicInterface)) := by
    have hm := (interfaceMarkedGas_allowed_summable U hn M β t htU ht4 𝒳.1 𝒳.2).of_abs
    rw [interfaceGasFamilyHistory_excess, interfaceGasFamilyHistory_contactFaces]
    change (∏ B ∈ 𝒳.1, Real.exp (-t * interfaceExpandedComponentExcess M B.1)) *
      Real.exp (∑' m, G.allowedWeight 𝒳.1 m) = _
    rw [interfaceMarkedGas_allowed_sum U hn M β t 𝒳.1 hm, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum]
    rfl
  unfold InterfaceMarkedGasPrimitiveIdentity
  rw [heq, ENNReal.ofReal_tsum_of_nonneg (fun 𝒳 => by change 0 ≤ F 𝒳; rw [hF]; exact (Real.exp_pos _).le) hs]
  unfold interfaceInputPositivePrimitiveCompletion
  let e : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} ≃
      InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
    (interfaceGasFamilyHistoryEquiv M).trans (interfaceHistoryPositiveFiberEquiv M)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro 𝒳
  change ENNReal.ofReal (F 𝒳) = _
  rw [hF]
  rfl

end
end TiltedIsing.Impl.Interface

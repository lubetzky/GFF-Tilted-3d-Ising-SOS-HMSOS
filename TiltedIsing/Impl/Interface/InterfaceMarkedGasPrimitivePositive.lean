-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPrimitiveUniform

/-! # Positivity of the corrected gas partition sum -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

/-- The corrected signed gas has strictly positive total weight uniformly in the physical
sector at sufficiently low temperature. This is the positivity of the primitive completion
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]), before reindexing the gas by patterns. -/
theorem interfaceMarkedGas_partition_pos {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      0 < ∑' c : (interfaceMarkedGasData U hn M β t).Config,
        (interfaceMarkedGasData U hn M β t).weight c := by
  obtain ⟨t₀, h⟩ := interfaceMarkedGas_sum_exp_uniform U
  refine ⟨t₀, fun t ht β n Θ₁ Θ₂ hn M => ?_⟩
  obtain ⟨hs, he⟩ := h t ht β hn M
  rw [he]
  let G := interfaceMarkedGasData U hn M β t
  let e : {𝒳 : Finset G.Comp // G.CompatFamily 𝒳} := ⟨∅, by simp [GasData.CompatFamily]⟩
  apply hs.tsum_pos _ e
  · simp only [e, Finset.prod_empty, one_mul]
    exact Real.exp_pos _
  · intro X
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro B hB
      exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le

/-- The literal positive primitive completion is strictly positive in every sector,
uniformly at sufficiently low temperature. -/
theorem interfaceInputPositivePrimitiveCompletion_pos_uniform {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      0 < interfaceInputPositivePrimitiveCompletion (φ := interfaceReferenceSurface M)
        U t hn M.1 M.2 (sosPhysicalImageReference_monotone M) := by
  obtain ⟨t₁, hpos⟩ := interfaceMarkedGas_partition_pos U
  obtain ⟨t₂, hid⟩ := interfaceMarkedGas_primitiveIdentity_uniform U
  refine ⟨max t₁ t₂, fun t ht β n Θ₁ Θ₂ hn M => ?_⟩
  have hp := hpos t ((le_max_left _ _).trans ht) β hn M
  have he := hid t ((le_max_right _ _).trans ht) β hn M
  unfold InterfaceMarkedGasPrimitiveIdentity at he
  rw [← he]
  exact ENNReal.ofReal_pos.mpr hp

end
end TiltedIsing.Impl.Interface

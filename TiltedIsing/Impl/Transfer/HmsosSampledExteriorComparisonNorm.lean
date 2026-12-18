-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNorm
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Common positive norm weights for the two ultraviolet comparisons -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ENNReal Topology

/-- The degree part of the bulk norm is monotone for nonnegative weights. -/
theorem JetKernel.normAt_le_of_degreeWeight_le
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p)
    {κ ρ ρ' s : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    U.normAt κ ρ s ≤ U.normAt κ ρ' s := by
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ' _) (Real.rpow_nonneg hs _))) bot_le

/-- The ultraviolet comparison can use weights below both endpoint
weights. Pointwise equality of bulk symbols from this comparison can
then be propagated with the larger weights of the sampled history. -/
theorem JetKernel.FiniteAt.of_smallerWeights
    {p : Fin 2 → ℝ × ℝ} {U : JetKernel p} {κ κ' ρ ρ' s : ℝ}
    (hU : U.FiniteAt κ' ρ' s) (hs : 0 ≤ s) (hκ : κ ≤ κ') (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') :
    U.FiniteAt κ ρ s :=
  ((U.normAt_le_of_degreeWeight_le hs hρ hρ').trans
    (U.normAt_le_of_spatialWeight_le hs hκ)).trans_lt hU

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped Topology

/-- Choose strictly positive probe weights before the individual
realizations. The two ultraviolet bounds may use different activities and
spatial caps, while the same probe norm lies below the endpoint norms.
The radius inequality for the cofinal comparison uses a smaller degree
than the stopped flow may require (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledUVProbeWeights
    (s κ₀ ρ₀ cap₀ radius₀ κ₁ ρ₁ cap₁ radius₁ : ℝ)
    (hs : 0 < s) (hκ₀ : 0 < κ₀) (hρ₀ : 0 < ρ₀) (hcap₀ : 0 < cap₀) (hradius₀ : 0 < radius₀)
    (hκ₁ : 0 < κ₁) (hρ₁ : 0 < ρ₁) (hcap₁ : 0 < cap₁) (hradius₁ : 0 < radius₁) :
    ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧
      κ ≤ κ₀ ∧ ρ ≤ ρ₀ ∧ κ * Real.sqrt s ≤ cap₀ ∧ 2 * ρ * Real.sqrt s ≤ radius₀ ∧
      κ ≤ κ₁ ∧ ρ ≤ ρ₁ ∧ κ * Real.sqrt s ≤ cap₁ ∧ 2 * ρ * Real.sqrt s ≤ radius₁ := by
  have hroot := Real.sqrt_pos.mpr hs
  have htwo : 0 < 2 * Real.sqrt s := by positivity
  let κ := min (min κ₀ κ₁) (min cap₀ cap₁ / Real.sqrt s)
  let ρ := min (min ρ₀ ρ₁) (min radius₀ radius₁ / (2 * Real.sqrt s))
  have hκ : κ * Real.sqrt s ≤ min cap₀ cap₁ :=
    (le_div_iff₀ hroot).mp (min_le_right _ _)
  have hρ : 2 * ρ * Real.sqrt s ≤ min radius₀ radius₁ := by
    rw [mul_comm 2 ρ, mul_assoc]
    exact (le_div_iff₀ htwo).mp (min_le_right _ _)
  exact ⟨κ, ρ, lt_min (lt_min hκ₀ hκ₁) (div_pos (lt_min hcap₀ hcap₁) hroot),
    lt_min (lt_min hρ₀ hρ₁) (div_pos (lt_min hradius₀ hradius₁) htwo),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_left _ _),
    hκ.trans (min_le_left _ _), hρ.trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), (min_le_left _ _).trans (min_le_right _ _),
    hκ.trans (min_le_right _ _), hρ.trans (min_le_right _ _)⟩

/-- The signed ultraviolet error at the fixed positive physical scale
vanishes along every cofinal family. The prefactor can depend on the
fixed inverse temperature and the common probe weights. -/
theorem hmsosI103SampledUVError_tendsto_zero
    {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop)
    {s rate : ℝ} (hs : 0 < s) (hrate : 0 < rate) (B : ℝ) :
    Tendsto (fun v => B * Real.exp (-rate * Real.sqrt (N v * s))) l (𝓝 0) := by
  have hscale := hN.atTop_mul_const hs
  have hroot := Real.tendsto_sqrt_atTop.comp hscale
  have harg := hroot.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate)
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul B

end TiltedIsing.Impl.Transfer

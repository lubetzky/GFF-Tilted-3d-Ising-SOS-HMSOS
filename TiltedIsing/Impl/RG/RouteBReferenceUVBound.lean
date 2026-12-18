-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPeriodInputs

import TiltedIsing.Impl.RG.RouteBReferenceUVPeriodEstimate
import TiltedIsing.Impl.RG.RouteBReferenceUVWardProfiles
import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDF
import Mathlib.Tactic

/-! # The Route B reference ultraviolet bound on the coupling disc -/

public section

open Filter Set
open TiltedIsing.Impl.Reference
open scoped NNReal PNat

namespace TiltedIsing.Impl.RG.Weak51

/-- The reference term in the Route B period estimates holds on one
coupling disc fixed before the source order and transported profiles. -/
theorem packet9RouteBReferenceUVBound_of_smallCoupling
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ radius : ℝ≥0, 0 < radius ∧ ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
      ∀ (u : ℝ), ‖(u : ℂ)‖₊ < radius →
      ∀ c : Fin 3 → Bool → ℂ, Packet9RouteBReferenceUVBound D u c := by
  obtain ⟨radius, hRadius, hUV⟩ := packet9ReferenceUVScalarAt_scaled_le_of_WardProfileBudgets (hi := hi) hlo hd₀ ε hε hsmall
  refine ⟨radius, hRadius, ?_⟩
  intro D hWidth hDisc u hu c m hm ε' R S
  let q := m - 3
  have hmq : m = q + 3 := by dsimp [q]; omega
  clear_value q
  subst m
  obtain ⟨A, hA, hProfile⟩ := packet9UV_transportedWardProfileBudgets D (q := q) c ε' R S
  obtain ⟨C, hC, hPeriod⟩ := hUV D hWidth hDisc u hu q A hA
  refine ⟨1, C, hC, ?_⟩
  intro a ha k _ J η hη
  let K : ℝ := (k : ℕ)
  have hK : 0 < K := by
    change (0 : ℝ) < ((k : ℕ) : ℝ)
    exact_mod_cast k.pos
  let r := max 0 R / K + 1
  have hr : R < K * r := by
    have h := le_max_right (0 : ℝ) R
    dsimp [r]
    rw [mul_add, mul_div_cancel₀ _ hK.ne', mul_one]
    linarith
  have hSupp := packet9TransportedSourceR_supported_of_lt ha c k hr
  filter_upwards [hPeriod J r hSupp K hK (hProfile a ha k)] with L hL
  exact hL.trans (le_add_of_nonneg_right hη.le)

end TiltedIsing.Impl.RG.Weak51
end

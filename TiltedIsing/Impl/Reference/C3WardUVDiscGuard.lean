-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Tactic

/-! # Common-disc UV vacuum guard in original C.3 units -/

public section

open Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Each selected chart has an original-coupling disc on which the
ordinary UV weight has nonzero vacuum. The cutoff threshold is
uniform over the disc and the sufficiently large periods. This is
the denominator of the normalized ordinary logarithm and all three
positive-field marked readouts. -/
theorem packet7C3WardUVVacuum_ne_zero_on_disc
    (G : AdaptedInfraredCutoffData) :
    ∃ r > (0 : ℝ), ∃ L₀ : ℝ, ∃ N₀ : ℤ,
      ∀ L ≥ L₀, ∀ N ≥ N₀, ∀ g ∈ Metric.ball (0 : ℂ) r,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile
          (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0 := by
  let P := packet7C3Parameters G
  let s := packet7InitialRadius G / 2
  obtain ⟨hs,k,hk,t,ht⟩ := packet7C3_selectedTopCarrier G
  let K : Set ℝ := {s}
  have hpos : K ⊆ Ioi 0 := by
    intro w hw
    rw [show w = s from hw]
    exact hs
  obtain ⟨ε,hε,H⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_singleton hpos
  let Δ := (P.discriminant : ℂ)
  have hΔ : 0 < ‖Δ‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr P.discriminant_pos.ne')
  refine ⟨‖Δ‖*ε,mul_pos hΔ hε,max 1 s⁻¹,k+2,?_⟩
  intro L hL₀ N hN g hg
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left (1 : ℝ) (s⁻¹)).trans hL₀)
  have hside : 1 ≤ s*L := by
    have h := (le_max_right (1 : ℝ) (s⁻¹)).trans hL₀
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  have hSmall : ‖g / Δ‖ ≤ ε := by
    rw [norm_div]
    exact (div_le_iff₀ hΔ).mpr (by simpa only [mul_comm] using (mem_ball_zero_iff.mp hg).le)
  let positivePeriod : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  let M := (N-k-1).toNat
  have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
  have hM' : 1 ≤ M := by omega
  have he : N = (M : ℤ)+k+1 := by omega
  change scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
    packet7Gaussian g L N) ≠ 0
  rw [he, packet7C3WardUVVacuum_eq_transported G L hL k hs hk t M hM' (ht L hL M) g]
  exact H ⟨s,rfl⟩ (s*L) (mul_pos hs hL) hside t M _ hSmall

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Tactic

/-! # A chart-uniform UV vacuum guard in original coupling units -/

public section

open Set Metric

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- A compact positive width set and a positive discriminant floor
give one physical coupling disc for the ordinary UV vacuum.
Only the lower bounds on period and cutoff depend on the chart. -/
theorem packet7C3WardUVVacuum_ne_zero_on_compact_disc
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (d : ℝ) (hd : 0 < d) :
    ∃ r > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData),
      packet7InitialRadius G / 2 ∈ K → d ≤ (packet7C3Parameters G).discriminant →
      ∃ L₀ : ℝ, ∃ N₀ : ℤ, ∀ L ≥ L₀, ∀ N ≥ N₀, ∀ g ∈ ball (0 : ℂ) r,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile
          (packet7InitialRadius G) packet7Gaussian g L N) ≠ 0 := by
  obtain ⟨ε,hε,H⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K hK hpos
  refine ⟨d*ε,mul_pos hd hε,?_⟩
  intro G hwidth hdet
  let P := packet7C3Parameters G
  let s := packet7InitialRadius G / 2
  obtain ⟨hs,k,hk,t,ht⟩ := packet7C3_selectedTopCarrier G
  let Δ : ℂ := P.discriminant
  have hD : 0 < P.discriminant := hd.trans_le hdet
  have hΔ : ‖Δ‖ = P.discriminant := Complex.norm_of_nonneg hD.le
  refine ⟨max 1 s⁻¹,k+2,?_⟩
  intro L hL₀ N hN g hg
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left (1 : ℝ) (s⁻¹)).trans hL₀)
  have hside : 1 ≤ s*L := by
    have h := (le_max_right (1 : ℝ) (s⁻¹)).trans hL₀
    rw [inv_eq_one_div] at h
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  have hSmall : ‖g / Δ‖ ≤ ε := by
    rw [norm_div,hΔ,div_le_iff₀ hD]
    exact (mem_ball_zero_iff.mp hg).le.trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hdet hε.le)
  let positivePeriod : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  let M := (N-k-1).toNat
  have hM : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by omega)
  have hM' : 1 ≤ M := by omega
  have he : N = (M : ℤ)+k+1 := by omega
  change scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
    packet7Gaussian g L N) ≠ 0
  rw [he, packet7C3WardUVVacuum_eq_transported G L hL k hs hk t M hM' (ht L hL M) g]
  exact H ⟨s,hwidth⟩ (s*L) (mul_pos hs hL) hside t M _ hSmall

end TiltedIsing.Impl.Reference

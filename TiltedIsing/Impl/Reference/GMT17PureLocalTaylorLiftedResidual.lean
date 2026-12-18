-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellFiniteSize
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalization
import Mathlib.Tactic

/-! # Signed nearest-lift comparison of a reference jet line

At arbitrary pairs of sites the planar comparison must include the sign
of the removed periods. The half-box estimate applies after lifting the
displacement. Its error is then uniform across the torus seam.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (c0 : ℝ)

/-- Translating the torus probe by one or more periods gives its
antiperiodic sign, also for multipliers containing derivatives. -/
theorem torusProbeKernel_add_period {L : ℝ} (hL : L ≠ 0)
    (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) (z : ℤ × ℤ) :
    torusProbeKernel c0 L m (x + (L * (z.1 : ℝ), L * (z.2 : ℝ))) =
      imageSign z * torusProbeKernel c0 L m x := by
  change (((L^2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ irModes c0 L, m (adaptedMode L n) *
      signedProbePhase true (adaptedMode L n) (x + (L * (z.1 : ℝ), L * (z.2 : ℝ)))) =
    imageSign z * ((((L^2)⁻¹ : ℝ) : ℂ) * (∑ n ∈ irModes c0 L, m (adaptedMode L n) *
      signedProbePhase true (adaptedMode L n) x))
  simp_rw [signedProbePhase_add_period hL]
  rw [mul_left_comm (imageSign z)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem nearestTaylorDisplacement_abs_le {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    |(nearestTaylorDisplacement L x).1| ≤ L / 2 ∧ |(nearestTaylorDisplacement L x).2| ≤ L / 2 := by
  have h (s : ℝ) : |s - L * round (s / L)| ≤ L / 2 := by
    rw [show s - L * round (s / L) = L * (s / L - round (s / L)) by field_simp,
      abs_mul, abs_of_pos hL]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round (s / L)) hL.le]
  exact ⟨h x.1, h x.2⟩

variable (P : GMT20Parameters)

/-- On the entire rescaled square torus, a normalized jet line differs
from its signed nearest planar lift by a uniform inverse-square error. -/
theorem norm_normalizedTaylorJetCov_sub_signedPlanar_le_of_dyadic_volume (hc : 0 < c0) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ∀ (k : ℕ) {L M : ℝ}, 1 ≤ M → M * 2^k ≤ L →
        ∀ {N : ℕ}, 0 < N → ∀ a b : TaylorJetSite N,
          let ℓ := L / 2^k
          let x := ((2 : ℝ)^k)⁻¹ • (samplePoint L N b.1.1 - samplePoint L N a.1.1)
          let u := nearestTaylorDisplacement ℓ x
          ‖P.normalizedTaylorJetCov c0 L N k z (taylorJetEquiv N a) (taylorJetEquiv N b) -
            (if a.1.2 = b.1.2 then imageSign (nearestTaylorPeriod ℓ x) *
              shellInverseFourierInterpolation (P.taylorShellSymbol c0 z a.1.2 a.2 b.2) u
            else 0)‖ ≤ A / M^2 := by
  obtain ⟨A, hA, hbound⟩ := P.norm_taylorShellSymbol_sub_planar_le c0 hc
  refine ⟨544 * A, by positivity, ?_⟩
  intro z hz k L M hM hLM N hN a b
  dsimp only
  let ℓ := L / (2 : ℝ)^k
  let x := ((2 : ℝ)^k)⁻¹ • (samplePoint L N b.1.1 - samplePoint L N a.1.1)
  let u := nearestTaylorDisplacement ℓ x
  let v := nearestTaylorPeriod ℓ x
  have hk : 0 < (2 : ℝ)^k := by positivity
  have hMℓ : M ≤ ℓ := (le_div_iff₀ hk).mpr hLM
  have hℓ : 0 < ℓ := zero_lt_one.trans_le (hM.trans hMℓ)
  have hL : 0 < L := (div_pos_iff_of_pos_right hk).mp hℓ
  rw [P.normalizedTaylorJetCov_eq_scaleOne c0 hc hL hN k z]
  split_ifs
  · let m := P.taylorShellSymbol c0 z a.1.2 a.2 b.2
    change ‖torusProbeKernel c0 ℓ m x - imageSign v * shellInverseFourierInterpolation m u‖ ≤ _
    have he : x = u + (ℓ * (v.1 : ℝ), ℓ * (v.2 : ℝ)) := by
      dsimp only [u, nearestTaylorDisplacement, v]
      abel
    have hkern := torusProbeKernel_add_period c0 hℓ.ne' m u v
    rw [← he] at hkern
    rw [hkern, ← mul_sub, norm_mul, norm_imageSign, one_mul]
    obtain ⟨hu₁, hu₂⟩ := nearestTaylorDisplacement_abs_le hℓ x
    refine (hbound z hz a.1.2 a.2 b.2 ℓ hℓ u hu₁ hu₂).trans ?_
    have hM₂ : M^2 ≤ ℓ^2 := pow_le_pow_left₀ (by linarith) hMℓ _
    have hℓ₂ : (1 : ℝ) ≤ ℓ^2 := (one_le_pow₀ hM).trans hM₂
    have h₁ : 32 / ℓ^2 ≤ 32 / M^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hM₂
    have h₂ : 1 + 16 / ℓ^2 ≤ 17 := by
      have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) zero_lt_one hℓ₂
      norm_num at hh
      linarith
    calc
      _ ≤ A * (32 / M^2 * 17) := by gcongr
      _ = _ := by ring
  · simp only [sub_self, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT20Parameters

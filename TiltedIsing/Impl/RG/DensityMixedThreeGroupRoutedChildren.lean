-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferShellPairRate

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set GMT20Parameters TiltedIsing.Impl.RG
open scoped Topology

private theorem inverse_two_pow_le_quarterRate (m : ℕ) :
    ((2 : ℝ) ^ m)⁻¹ ≤ decay (1 / 4) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ)), decay_pow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Three signed routed two-line children share one sampled transfer. Their
plane limits and the stronger full-lag receiving estimate are uniform in
which of the three signed groups is selected. -/
theorem nativeReceivingShellPair_threeSignedGroups_at_transfer
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (j k : Fin 3 → ℕ) (u v : Fin 3 → ℤˣ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ i, k i ≤ j i)
    (hj : ∀ i, ‖nativeStepRatio D g (j i)‖ ≤ 1 / 2)
    (hk : ∀ i, ‖nativeStepRatio D g (k i)‖ ≤ 1 / 2) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let G i := P.shellMultiplier c (j i) (nativeStepRatio D g (j i)) (u i)
    let H i := P.shellMultiplier c (k i) (nativeStepRatio D g (k i)) (v i)
    (∀ i, Tendsto (fun L : ℝ => ((L : ℂ)^2)⁻¹ *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes c L),
        G i (adaptedMode L (m 0)) *
          H i (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))
      atTop (𝓝 (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ, G i (x 0) * H i (x 0 + p)))) ∧
    (∀ i, ‖((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
      ∫ x : Fin 1 → ℝ × ℝ, G i (x 0) * H i (x 0 + p)‖ ≤
        (576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)) * decay (1 / 4) ^ (j i - k i)) := by
  intro c P G H
  constructor
  · intro i
    exact tendsto_nativeReceivingShellPair_at_transfer D g (j i) (k i) (u i) (v i)
      (by have := hj i; norm_num at this ⊢; exact lt_of_le_of_lt this (by norm_num))
      (by have := hk i; norm_num at this ⊢; exact lt_of_le_of_lt this (by norm_num))
      n p hn
  · intro i
    have hpair := norm_nativeReceivingShellPair_plane_le D g (hkj i) (u i) (v i) p
      (hj i) (hk i)
    change ‖((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
      ∫ x : Fin 1 → ℝ × ℝ, G i (x 0) * H i (x 0 + p)‖ ≤
        (576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)) *
          ((2 : ℝ) ^ (j i - k i))⁻¹ at hpair
    change ‖((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
      ∫ x : Fin 1 → ℝ × ℝ, G i (x 0) * H i (x 0 + p)‖ ≤
        (576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)) * decay (1 / 4) ^ (j i - k i)
    exact hpair.trans (mul_le_mul_of_nonneg_left
      (inverse_two_pow_le_quarterRate (j i - k i)) (by positivity))

/-- A signed linear combination of the three routed groups converges at
the same moving transfer. Its plane readout obeys the sum of the groupwise
quarter-rate budgets. -/
theorem nativeReceivingShellPair_signedThreeGroupSum_at_transfer
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (j k : Fin 3 → ℕ) (u v : Fin 3 → ℤˣ) (a : Fin 3 → ℂ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ i, k i ≤ j i)
    (hj : ∀ i, ‖nativeStepRatio D g (j i)‖ ≤ 1 / 2)
    (hk : ∀ i, ‖nativeStepRatio D g (k i)‖ ≤ 1 / 2) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let G i := P.shellMultiplier c (j i) (nativeStepRatio D g (j i)) (u i)
    let H i := P.shellMultiplier c (k i) (nativeStepRatio D g (k i)) (v i)
    let finite (L : ℝ) i := ((L : ℂ)^2)⁻¹ *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes c L),
        G i (adaptedMode L (m 0)) *
          H i (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L))
    let plane i := ((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
      ∫ x : Fin 1 → ℝ × ℝ, G i (x 0) * H i (x 0 + p)
    Tendsto (fun L => ∑ i : Fin 3, a i * finite L i) atTop
      (𝓝 (∑ i : Fin 3, a i * plane i)) ∧
      ‖∑ i : Fin 3, a i * plane i‖ ≤
        (576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)) *
          ∑ i : Fin 3, ‖a i‖ * decay (1 / 4) ^ (j i - k i) := by
  intro c P G H finite plane
  have hGroups := nativeReceivingShellPair_threeSignedGroups_at_transfer
    D g n p j k u v hn hkj hj hk
  constructor
  · exact tendsto_finsetSum Finset.univ fun i _ => (hGroups.1 i).const_mul (a i)
  · let C := 576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hTerm (i : Fin 3) :
        ‖a i * plane i‖ ≤ ‖a i‖ * (C * decay (1 / 4) ^ (j i - k i)) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hGroups.2 i) (norm_nonneg _)
    calc
      _ ≤ ∑ i : Fin 3, ‖a i * plane i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 3, ‖a i‖ * (C * decay (1 / 4) ^ (j i - k i)) :=
        Finset.sum_le_sum fun i _ => hTerm i
      _ = C * ∑ i : Fin 3, ‖a i‖ * decay (1 / 4) ^ (j i - k i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rfl

end TiltedIsing.Impl.Reference.Packet7R1

end

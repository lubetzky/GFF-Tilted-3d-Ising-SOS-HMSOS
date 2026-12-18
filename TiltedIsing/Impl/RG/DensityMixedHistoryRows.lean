-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedThreeGroupRoutedChildren

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory TiltedIsing.Impl.RG GMT20Parameters
open scoped Topology

/-- A full-history scalar row with an exact three-group shell-pair
expansion inherits the moving-transfer plane limit. Any strict margin
above the plane quarter-rate budget gives an eventual finite-volume bound
at the same transfer. -/
theorem nativeReceivingHistoryRow_at_transfer_of_threeGroupExpansion
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (j k : Fin 3 → ℕ) (u v : Fin 3 → ℤˣ) (a : Fin 3 → ℂ)
    (row : ℝ → ℂ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ i, k i ≤ j i)
    (hj : ∀ i, ‖nativeStepRatio D g (j i)‖ ≤ 1 / 2)
    (hk : ∀ i, ‖nativeStepRatio D g (k i)‖ ≤ 1 / 2)
    (hrow : ∀ L, row L = ∑ i : Fin 3, a i * (((L : ℂ)^2)⁻¹ *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (j i)
          (nativeStepRatio D g (j i)) (u i) (adaptedMode L (m 0)) *
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (k i)
          (nativeStepRatio D g (k i)) (v i)
          (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))) :
    Tendsto row atTop (𝓝 (∑ i : Fin 3, a i *
      (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (j i)
            (nativeStepRatio D g (j i)) (u i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (k i)
            (nativeStepRatio D g (k i)) (v i) (x 0 + p)))) ∧
      ∀ R : ℝ,
        (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
          ∑ i : Fin 3, ‖a i‖ * decay (1 / 4) ^ (j i - k i) < R →
        ∀ᶠ L in atTop, ‖row L‖ ≤ R := by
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
  let C := 576 / ((P.sqrtDisc)^2 * (2 * Real.pi)^2)
  let budget := C * ∑ i : Fin 3, ‖a i‖ * decay (1 / 4) ^ (j i - k i)
  have hGroups := nativeReceivingShellPair_signedThreeGroupSum_at_transfer
    D g n p j k u v a hn hkj hj hk
  have hLimit : Tendsto (fun L => ∑ i : Fin 3, a i * finite L i) atTop
      (𝓝 (∑ i : Fin 3, a i * plane i)) := by
    simpa only [finite, plane, G, H, c, P] using hGroups.1
  have hPlaneBound : ‖∑ i : Fin 3, a i * plane i‖ ≤ budget := by
    simpa only [plane, G, H, C, c, P] using hGroups.2
  constructor
  · exact hLimit.congr' (Eventually.of_forall fun L => (by
      simpa only [finite, G, H, c, P] using (hrow L).symm))
  · intro R hBudget
    have hGap : 0 < R - budget := sub_pos.mpr hBudget
    have hNear : ∀ᶠ L in atTop,
        dist (∑ i : Fin 3, a i * finite L i) (∑ i : Fin 3, a i * plane i) < R - budget :=
      hLimit.eventually (Metric.ball_mem_nhds _ hGap)
    filter_upwards [hNear] with L hNear
    rw [hrow L]
    have hCalc : ‖∑ i : Fin 3, a i * finite L i‖ < R := calc
      ‖∑ i : Fin 3, a i * finite L i‖ =
          ‖(∑ i : Fin 3, a i * finite L i) - (∑ i : Fin 3, a i * plane i) +
            ∑ i : Fin 3, a i * plane i‖ := by congr 1 <;> abel
      _ ≤ ‖(∑ i : Fin 3, a i * finite L i) - (∑ i : Fin 3, a i * plane i)‖ +
          ‖∑ i : Fin 3, a i * plane i‖ := norm_add_le _ _
      _ < (R - budget) + budget := add_lt_add_of_lt_of_le
          (by simpa only [dist_eq_norm] using hNear) hPlaneBound
      _ = R := by ring
    simpa only [finite, G, H, c, P] using hCalc.le

/-- The row adapter applies to an indexed family of calibrated-history
readouts, with one common moving transfer and row-specific shell data. -/
theorem nativeReceivingHistoryRows_at_transfer_of_threeGroupExpansion
    {ι : Type*} (D : AdaptedInfraredCutoffData) (g : ℂ)
    (n : ℝ → ℤ × ℤ) (p : ℝ × ℝ)
    (j k : ι → Fin 3 → ℕ) (u v : ι → Fin 3 → ℤˣ) (a : ι → Fin 3 → ℂ)
    (row : ι → ℝ → ℂ)
    (hn : Tendsto (fun L => packet7C3WardPeriodicMode L (n L)) atTop (𝓝 p))
    (hkj : ∀ r i, k r i ≤ j r i)
    (hj : ∀ r i, ‖nativeStepRatio D g (j r i)‖ ≤ 1 / 2)
    (hk : ∀ r i, ‖nativeStepRatio D g (k r i)‖ ≤ 1 / 2)
    (hrow : ∀ r L, row r L = ∑ i : Fin 3, a r i * (((L : ℂ)^2)⁻¹ *
      ∑ m ∈ Fintype.piFinset (fun _ : Fin 1 => irModes (packet7InitialRadius D) L),
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (j r i)
          (nativeStepRatio D g (j r i)) (u r i) (adaptedMode L (m 0)) *
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (k r i)
          (nativeStepRatio D g (k r i)) (v r i)
          (adaptedMode L (m 0) + packet7C3WardPeriodicMode L (n L)))) :
    ∀ r, Tendsto (row r) atTop (𝓝 (∑ i : Fin 3, a r i *
      (((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ,
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (j r i)
            (nativeStepRatio D g (j r i)) (u r i) (x 0) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) (k r i)
            (nativeStepRatio D g (k r i)) (v r i) (x 0 + p)))) ∧
      ∀ R : ℝ,
        (576 / (((packet7C3Parameters D).sqrtDisc)^2 * (2 * Real.pi)^2)) *
          ∑ i : Fin 3, ‖a r i‖ * decay (1 / 4) ^ (j r i - k r i) < R →
        ∀ᶠ L in atTop, ‖row r L‖ ≤ R := by
  intro r
  exact nativeReceivingHistoryRow_at_transfer_of_threeGroupExpansion D g n p
    (j r) (k r) (u r) (v r) (a r) (row r) hn (hkj r) (hj r) (hk r) (hrow r)

end TiltedIsing.Impl.Reference.Packet7R1

end

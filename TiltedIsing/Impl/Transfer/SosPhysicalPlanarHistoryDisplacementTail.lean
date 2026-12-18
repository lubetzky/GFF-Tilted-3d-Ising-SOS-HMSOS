-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDisplacementPalm
import Mathlib.Topology.MetricSpace.Bounded

/-! # Compact-slope displacement estimates from the diagonal component estimate -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped ENNReal
noncomputable section

/-- The finite-volume inequality of eq. (6.17) [`eq:sos-displacement-tail`], on a fixed compact
slope range. The proof uses the pathwise component inclusion followed
by the actual horizontal-face conditioning, as at §6.4 [`sec:sos-physical-limit`]. -/
theorem sosPhysicalDisplacementTail_of_componentTail
    (hComponent : SosComponentTailStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ (n a b : ℕ+), N ≤ (n : ℕ) →
        ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
        ∀ (B : SosEnlargedCoefficientScales n a b β) (r : ℕ),
          1 ≤ r → r ≤ (n : ℕ) →
          sosPhysicalTripleMeasure β n a b (sosPhysicalDisplacementTailEvent 0 r) ≤
            ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r) := by
  obtain ⟨C, c, hC, hc, hComponentβ⟩ := hComponent K hK
  obtain ⟨δ, hδ, hPalm⟩ := sosPhysicalDisplacementTail_event_le_component K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hK.1.isBounded
  let A := 1 + 2 * max R 0
  let γ := min (δ / 2) 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hγ : 0 < γ := lt_min (half_pos hδ) zero_lt_one
  refine ⟨A * C, c * γ, mul_pos hA hC, mul_pos hc hγ, ?_⟩
  filter_upwards [hComponentβ, eventually_gt_atTop (0 : ℝ)] with β hComponentβ hβ
  obtain ⟨N₁, hN₁⟩ := hComponentβ
  obtain ⟨N₂, hN₂⟩ := hPalm β hβ
  refine ⟨max N₁ N₂, fun n a b hn hslope B r hr hrn => ?_⟩
  let s := max 1 ⌊δ * r⌋₊
  have hrreal : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hspos : 1 ≤ s := le_max_left _ _
  have hsupper : (s : ℝ) ≤ max 1 (δ * r) := by
    change ((max 1 ⌊δ * (r : ℝ)⌋₊ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le_max le_rfl (Nat.floor_le (mul_nonneg hδ.le hrreal))
  have hshalf : δ * r / 2 ≤ (s : ℝ) := by
    have h₁ : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hspos
    have h₂ : (⌊δ * (r : ℝ)⌋₊ : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (le_max_right (1 : ℕ) ⌊δ * (r : ℝ)⌋₊)
    have hf := Nat.lt_floor_add_one (δ * (r : ℝ))
    linarith
  have hsr : γ * r ≤ (s : ℝ) := by
    calc
      _ ≤ (δ / 2) * r := mul_le_mul_of_nonneg_right (min_le_left _ _) hrreal
      _ ≤ _ := by linarith
  have hmax : γ * max (Real.sqrt β) r ≤ max (Real.sqrt β) (s : ℝ) := by
    rw [mul_max_of_nonneg _ _ hγ.le]
    exact max_le_max (by simpa using
      mul_le_mul_of_nonneg_right (min_le_right (δ / 2) 1) (Real.sqrt_nonneg β)) hsr
  let x := (sosLocalityFacePeriodicTile n a b (((0,0,-1), 2), true)).1
  have hterm := hN₁ n a b ((le_max_left _ _).trans hn) hslope B x s hspos
  have hprob := physicalSosPalm_probability β hβ n a b
  have hinv :
      (physicalSosPalmProbability β n a b)⁻¹ =
        1 + (a : ℝ) / (n : ℝ) + (b : ℝ) / (n : ℝ) := by
    rw [hprob.1]
    push_cast
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    field_simp [ne_of_gt hnpos]
    <;> ring
  have hprefactor : (physicalSosPalmProbability β n a b)⁻¹ ≤ A := by
    have hdist := Metric.mem_closedBall.mp (hR hslope)
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hdist
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hdist
    rw [hinv]
    have h₁ := (le_abs_self _).trans (hdist.1.trans (le_max_left R 0))
    have h₂ := (le_abs_self _).trans (hdist.2.trans (le_max_left R 0))
    dsimp [A]
    linarith
  have hfirst : -(c * γ) * β ^ ((2 : ℝ) / 5) * r ≥
      -c * β ^ ((2 : ℝ) / 5) * s := by
    have ht := mul_le_mul_of_nonneg_left hsr
      (mul_nonneg hc.le (Real.rpow_nonneg hβ.le ((2 : ℝ) / 5)))
    nlinarith only [ht]
  have hsecond : -(c * γ) * max (Real.sqrt β) r ≥ -c * max (Real.sqrt β) s := by
    have ht := mul_le_mul_of_nonneg_left hmax hc.le
    nlinarith only [ht]
  have hbound : sosPhysicalComponentTailProbability B x s ≤
      sosPhysicalDisplacementTailBound β C (c * γ) r :=
    hterm.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfirst) hC.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsecond) hC.le))
  refine (hN₂ n a b ((le_max_right _ _).trans hn) hslope B r s hr hrn hsupper).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hprob.2]
  calc
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (sosPhysicalDisplacementTailBound β C (c * γ) r) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hprefactor) (ENNReal.ofReal_le_ofReal hbound)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA.le]
      congr 1
      unfold sosPhysicalDisplacementTailBound
      ring

end
end TiltedIsing.Impl.Transfer
end

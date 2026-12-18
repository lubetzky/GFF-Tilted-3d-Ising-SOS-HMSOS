-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFourier
import Mathlib.Tactic

/-! # Removing the exterior multiplier after spatial exhaustion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory
open scoped Topology

/-- Both exterior convolution legs can be removed on the full lattice
when their Fourier multiplier is one on the active line. The two
finite spatial sums are taken with both legs present. -/
theorem vacuumPlanarSpatial_smoothedCutoff_tendsto_of_fourierPlateau
    (a : (ℤ × ℤ) → ℂ) (A B : ℝ × ℝ → ℂ)
    (ha : Summable (fun y => ‖a y‖)) (hB : Integrable B (volume.prod volume))
    (hFourier : ∀ q, B q ≠ 0 → (∑' y : ℤ × ℤ, a y *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement y) : ℂ))) = A q)
    (hplateau : ∀ q, B q ≠ 0 → A q = 1)
    (K : (V : Finset (ℤ × ℤ)) → V → V → ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ V x y, ‖K V x y‖ ≤ M) :
    let v (x : ℤ × ℤ) := shellInverseFourierInterpolation B (rgIntegerDisplacement x)
    (∀ x, ‖v x‖ ≤ M) →
    (∀ x y, Tendsto
      (fun V : Finset (ℤ × ℤ) => if hx : x ∈ V then if hy : y ∈ V then
        K V ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0) atTop (𝓝 (v (x-y)))) →
    ∀ x y, Tendsto (fun V : Finset (ℤ × ℤ) =>
      ∑ p : V, ∑ q : V, a (x-p.val) * K V p q * a (q.val-y)) atTop (𝓝 (v (x-y))) := by
  intro v hV hlim x y
  have hsym : (fun q => A q * B q) = B := by
    funext q
    by_cases h : B q = 0
    · simp [h]
    · simp [hplateau q h]
  have hf (z : ℤ × ℤ) : (∑' t, a t * v (z-t)) = v z := by
    have h := vacuumPlanar_spatialFourier_convolution a A B ha hB hFourier z
    rw [hsym] at h
    exact h.symm
  let ex := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
  let ey := Equiv.addRight y
  have hl : Summable (fun p => ‖a (x - p)‖) :=
    ha.comp_injective (by intro s t h; exact sub_right_inj.mp h)
  have hr : Summable (fun q => ‖a (q - y)‖) :=
    ha.comp_injective (by intro s t h; exact sub_left_inj.mp h)
  have h := vacuumPlanarSpatial_exteriorPullback_tendsto (fun p => a (x-p)) (fun q => a (q-y)) K
    (fun x y => v (x-y)) hl hr M hM hK hlim
  let bound (p : (ℤ × ℤ) × (ℤ × ℤ)) := (‖a (x-p.1)‖ * M) * ‖a (p.2-y)‖
  have hbound : Summable bound := by
    refine (summable_prod_of_nonneg (fun p => by dsimp only [bound]; positivity)).mpr ⟨?_, ?_⟩
    · intro p
      exact hr.mul_left (‖a (x-p)‖ * M)
    · simp only [bound, tsum_mul_left]
      exact (hl.mul_right M).mul_right _
  have hab : Summable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => ‖a (x-p.1) * v (p.1-p.2) * a (p.2-y)‖) := by
    apply hbound.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hV _) (norm_nonneg _)) (norm_nonneg _)
  have hi (p : ℤ × ℤ) : (∑' q : ℤ × ℤ, v (p-q) * a (q-y)) = v (p-y) := by
    rw [← ey.tsum_eq (fun q => v (p-q) * a (q-y)), ← hf (p-y)]
    apply tsum_congr
    intro q
    have hq : p - ey q = p - y - q := by simp [ey]; abel
    rw [hq, mul_comm, Equiv.coe_addRight, add_sub_cancel_right]
  have hadd : (∑' p : (ℤ × ℤ) × (ℤ × ℤ), a (x-p.1) * v (p.1-p.2) * a (p.2-y)) = v (x-y) := by
    rw [hab.of_norm.tsum_prod]
    simp_rw [mul_assoc, tsum_mul_left, hi]
    rw [← ex.tsum_eq (fun p => a (x-p) * v (p-y)), ← hf (x-y)]
    apply tsum_congr
    intro p
    have hp : x - ex p = p := by simp [ex, sub_eq_add_neg]
    have hxy : ex p - y = x-y-p := by simp [ex, sub_eq_add_neg]; abel
    rw [hp, hxy]
  rwa [hadd] at h

end TiltedIsing.Impl.RG.Packet3


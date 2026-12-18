-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelWeights
import Mathlib.Tactic

/-!
# Diameter control for one sampled Taylor leg

(W4). A single interpolated point is replaced by
its lattice sample; the output diameter grows by at most the sampling
distance. The estimate has constant one before the stretched weight.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Integer displacements respect differences as real vectors. -/
theorem jetIntegerDisplacement_sub (x y : ℤ × ℤ) :
    rgIntegerDisplacement (x - y) = rgIntegerDisplacement x - rgIntegerDisplacement y := by
  ext <;> simp [rgIntegerDisplacement]

/-- Replacing one point in a set of diameter D pays exactly its
distance to the interpolated point. The other points may have already
collapsed to the anchor. -/
theorem jetPositionDiameter_sampledLeg_le {n : ℕ} (y : Fin n → ℤ × ℤ)
    (j : Fin n) (z : ℝ × ℝ) (D : NNReal)
    (hpair : ∀ i l, i ≠ j → l ≠ j →
      ‖rgIntegerDisplacement (y i - y l)‖₊ ≤ D)
    (hz : ∀ i, i ≠ j → ‖z - rgIntegerDisplacement (y i)‖₊ ≤ D) :
    jetPositionDiameter y ≤ D + ‖rgIntegerDisplacement (y j) - z‖₊ := by
  unfold jetPositionDiameter
  apply Finset.sup_le
  intro il _
  rcases il with ⟨i, l⟩
  apply NNReal.coe_le_coe.mp
  change ‖rgIntegerDisplacement (y i - y l)‖ ≤
    (D : ℝ) + ‖rgIntegerDisplacement (y j) - z‖
  have hzr (i : Fin n) (hi : i ≠ j) :
      ‖z - rgIntegerDisplacement (y i)‖ ≤ (D : ℝ) := by exact_mod_cast hz i hi
  by_cases hi : i = j
  · subst i
    by_cases hl : l = j
    · subst l
      simp [rgIntegerDisplacement]
      positivity
    · rw [jetIntegerDisplacement_sub]
      calc
        _ ≤ ‖rgIntegerDisplacement (y j) - z‖ +
            ‖z - rgIntegerDisplacement (y l)‖ := by
          simpa only [dist_eq_norm] using dist_triangle (rgIntegerDisplacement (y j)) z
            (rgIntegerDisplacement (y l))
        _ ≤ ‖rgIntegerDisplacement (y j) - z‖ + D := add_le_add_right (hzr l hl) _
        _ = _ := add_comm _ _
  · by_cases hl : l = j
    · subst l
      rw [jetIntegerDisplacement_sub, norm_sub_rev]
      calc
        _ ≤ ‖rgIntegerDisplacement (y j) - z‖ +
            ‖z - rgIntegerDisplacement (y i)‖ := by
          simpa only [dist_eq_norm] using dist_triangle (rgIntegerDisplacement (y j)) z
            (rgIntegerDisplacement (y i))
        _ ≤ ‖rgIntegerDisplacement (y j) - z‖ + D := add_le_add_right (hzr i hi) _
        _ = _ := add_comm _ _
    · have hp : ‖rgIntegerDisplacement (y i - y l)‖ ≤ (D : ℝ) := by
        exact_mod_cast hpair i l hi hl
      exact hp.trans (le_add_of_nonneg_right (norm_nonneg _))

/-- W4 in the exact form used by the sampled remainder: the input
weight times one sampling-distance weight controls the output weight. -/
theorem jetPositionWeight_sampledLeg_le {n m : ℕ}
    (x : Fin m → ℤ × ℤ) (y : Fin n → ℤ × ℤ) (j : Fin n) (z : ℝ × ℝ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hpair : ∀ i l, i ≠ j → l ≠ j →
      ‖rgIntegerDisplacement (y i - y l)‖₊ ≤ jetPositionDiameter x)
    (hz : ∀ i, i ≠ j →
      ‖z - rgIntegerDisplacement (y i)‖₊ ≤ jetPositionDiameter x) :
    jetPositionWeight κ s y ≤ jetPositionWeight κ s x *
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (y j) - z‖)) := by
  have hd := jetPositionDiameter_sampledLeg_le y j z (jetPositionDiameter x) hpair hz
  have hdr : (jetPositionDiameter y : ℝ) ≤
      (jetPositionDiameter x : ℝ) + ‖rgIntegerDisplacement (y j) - z‖ := by
    exact_mod_cast hd
  calc
    _ ≤ Real.exp (κ * Real.sqrt (s *
        ((jetPositionDiameter x : ℝ) + ‖rgIntegerDisplacement (y j) - z‖))) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdr hs)
    _ ≤ _ := jetStretchedWeight_add κ s _ _ hκ hs (NNReal.coe_nonneg _) (norm_nonneg _)

/-- A convex interpolation point stays within the same radius of any
point that is within radius D of both interpolation endpoints. -/
theorem jetInterpolation_sub_norm_le (a b c : ℝ × ℝ) (D t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : ‖a - c‖ ≤ D) (hb : ‖b - c‖ ≤ D) :
    ‖a + t • (b - a) - c‖ ≤ D := by
  have he : a + t • (b - a) - c = (1 - t) • (a - c) + t • (b - c) := by module
  rw [he]
  calc
    _ ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - c‖ + t * ‖b - c‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
        abs_of_nonneg (sub_nonneg.mpr ht1)]
    _ ≤ (1 - t) * D + t * D :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hb ht0)
    _ = D := by ring

end TiltedIsing.Impl.RG

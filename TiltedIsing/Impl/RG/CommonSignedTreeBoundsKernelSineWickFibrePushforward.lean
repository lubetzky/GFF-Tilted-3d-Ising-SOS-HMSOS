-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickCoefficient

import Mathlib.Tactic

/-! # Positive transport after the signed displacement sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The weighted mass of a signed sum with a specified output label is
dominated by the weighted mass before summing over the configurations
that share that label. The amplitude may already contain a signed
displacement sum. The sample slot is kept separate from the Wick sites. -/
theorem wickFibreOutputMass_le {U Y J : Type*} [DecidableEq J]
    (out : U → Y → J) (F : U → ℂ) (P : U → Y → ℂ) (W : J → ENNReal) :
    (∑' j, W j * ‖∑' u, ∑' y, if out u y = j then F u * P u y else 0‖ₑ) ≤
      ∑' u, ∑' y, W (out u y) * ‖F u * P u y‖ₑ := by
  calc
    _ ≤ ∑' j, W j * ∑' u, ∑' y, if out u y = j then ‖F u * P u y‖ₑ else 0 := by
      apply ENNReal.tsum_le_tsum
      intro j
      refine mul_le_mul_right ?_ (W j)
      refine enorm_tsum_le_tsum_enorm.trans ?_
      apply ENNReal.tsum_le_tsum
      intro u
      refine enorm_tsum_le_tsum_enorm.trans_eq ?_
      apply tsum_congr
      intro y
      split_ifs <;> first | rfl | exact enorm_zero
    _ = _ := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm (α := J) (β := U)]
      apply tsum_congr
      intro u
      rw [ENNReal.tsum_comm (α := J) (β := Y)]
      apply tsum_congr
      intro y
      have h (j : J) : W j * (if out u y = j then ‖F u * P u y‖ₑ else 0) =
          if j = out u y then W (out u y) * ‖F u * P u y‖ₑ else 0 := by
        by_cases hj : j = out u y
        · simp [hj]
        · simp [hj, Ne.symm hj]
      simp_rw [h]
      exact tsum_ite_eq _ _

/-- Direct retention is the same positive pushforward without a
sampling site. The complete signed displacement sum is the amplitude
on a centered configuration. -/
theorem wickFibreRetainedMass_le_of_coefficients {U X : Type*}
    (pos : U → X) (F : U → ℂ) (B : X → ℂ)
    (hB : ∀ x, B x = ∑' u : {u : U // pos u = x}, F u.val)
    (W : X → ENNReal) :
    (∑' x, W x * ‖B x‖ₑ) ≤ ∑' u, W (pos u) * ‖F u‖ₑ := by
  calc
    _ ≤ ∑' x, ∑' u : {u : U // pos u = x}, W (pos u.val) * ‖F u.val‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro x
      have he : (∑' u : {u : U // pos u = x}, W (pos u.val) * ‖F u.val‖ₑ) =
          W x * ∑' u : {u : U // pos u = x}, ‖F u.val‖ₑ := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr (fun u => congrArg (fun y => W y * ‖F u.val‖ₑ) u.property)
      rw [he, hB]
      exact mul_le_mul_right enorm_tsum_le_tsum_enorm _
    _ = _ := ENNReal.tsum_fiberwise (fun u => W (pos u) * ‖F u‖ₑ) pos

/-- If a coefficient already sums centered configurations at a fixed
retained position, applying a spatial sampler and summing its output
mass is dominated by the corresponding positive mass of the centered
configurations. The sampling index stays distinct from every occurrence. -/
theorem wickFibreSampleMass_le_of_coefficients {U X Y J : Type*} [DecidableEq J]
    (pos : U → X) (F : U → ℂ) (B : X → ℂ)
    (hB : ∀ x, B x = ∑' u : {u : U // pos u = x}, F u.val)
    (out : X → Y → J) (P : X → Y → ℂ) (W : J → ENNReal) :
    (∑' j, W j * ‖∑' x, ∑' y, if out x y = j then B x * P x y else 0‖ₑ) ≤
      ∑' u, ∑' y, W (out (pos u) y) * ‖F u * P (pos u) y‖ₑ := by
  refine (wickFibreOutputMass_le out B P W).trans ?_
  calc
    _ ≤ ∑' x, ∑' y, ∑' u : {u : U // pos u = x}, W (out x y) * ‖F u.val * P x y‖ₑ := by
      apply ENNReal.tsum_le_tsum
      intro x
      apply ENNReal.tsum_le_tsum
      intro y
      have hx : ‖B x‖ₑ ≤ ∑' u : {u : U // pos u = x}, ‖F u.val‖ₑ := by
        rw [hB]
        exact enorm_tsum_le_tsum_enorm
      simp_rw [enorm_mul]
      calc
        _ ≤ W (out x y) * ((∑' u : {u : U // pos u = x}, ‖F u.val‖ₑ) * ‖P x y‖ₑ) :=
          mul_le_mul_right (mul_le_mul_left hx _) _
        _ = _ := by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    _ = _ := by
      calc
        _ = ∑' x, ∑' u : {u : U // pos u = x}, ∑' y,
            W (out (pos u.val) y) * ‖F u.val * P (pos u.val) y‖ₑ := by
          apply tsum_congr
          intro x
          rw [ENNReal.tsum_comm]
          apply tsum_congr
          intro u
          simp only [u.property]
        _ = _ := ENNReal.tsum_fiberwise
          (fun u => ∑' y, W (out (pos u) y) * ‖F u * P (pos u) y‖ₑ) pos

/-- Complete-label refinement of the positive position sums. The
restrictions are fibres of the occurrence-label map, so even when
physical sites coincide the occurrence masses are still counted once. -/
theorem wickFibreMass_tsum_completeLabels {U A : Type*} [Fintype A]
    (labels : U → A) (W : U → ENNReal) :
    (∑ a : A, ∑' u : {u : U // labels u = a}, W u.val) = ∑' u, W u := by
  calc
    _ = ∑' a : A, ∑' u : {u : U // labels u = a}, W u.val := (tsum_fintype _).symm
    _ = _ := ENNReal.tsum_fiberwise W labels

end TiltedIsing.Impl.RG.Packet3

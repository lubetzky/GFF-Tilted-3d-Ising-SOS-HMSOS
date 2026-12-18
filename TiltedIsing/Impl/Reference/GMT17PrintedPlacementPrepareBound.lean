-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderBound
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import Mathlib.Tactic

/-! # Moment loss of each prepared word -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem norm_field_coefficient_le (F : PlaneField) (a : Leg) : ‖F a‖ ≤ fieldMass F := by
  classical
  by_cases h : a ∈ F.support
  · exact Finset.single_le_sum (fun b _ => norm_nonneg (F b)) h
  · rw [Finsupp.notMem_support_iff.mp h, norm_zero]
    exact fieldMass_nonneg F

private theorem norm_prepare_coefficient_le {d : ℕ}
    (z : ℝ) (M : PlaneGroupedMonomial d) (w : Fin (2 * (d + 1)) → Leg)
    {A : ℝ} (hA : 1 ≤ A) (hn : 2 * (d + 1) ≤ 4) (hM : ∀ i, fieldMass (M.field i) ≤ A) :
    ‖rescaleEven z d * M.weight * ∏ i, M.field i (w i)‖ ≤
      ‖rescaleEven z d‖ * ‖M.weight‖ * A ^ 4 := by
  rw [norm_mul, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∏ _i : Fin (2 * (d + 1)), A := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (norm_field_coefficient_le _ _).trans (hM i))
    _ = A ^ (2 * (d + 1)) := by simp
    _ ≤ _ := pow_le_pow_right₀ hA hn

/-- A term of the exact preparation in (6.46), p. 53, and (6.58),
p. 58, increases the child support radius by at most one. Its field
mass costs at most one power of that radius, and its weight pays the
scalar rescaling and the finite field coefficients used in localization. -/
theorem prepareWord_mem_bounds {z R A : ℝ} {x : Position}
    {M N : Σ d : ℕ, PlaneGroupedMonomial d} (hR : 0 ≤ R) (hA : 1 ≤ A)
    (hF : ∀ i, FieldWithin x R (M.2.field i)) (hM : ∀ i, fieldMass (M.2.field i) ≤ A)
    (hN : N ∈ prepareWord z M) :
    ‖N.2.weight‖ ≤ ‖rescaleEven z M.1‖ * ‖M.2.weight‖ * A ^ 4 ∧
      ∀ i, FieldWithin x (R + 1) (N.2.field i) ∧
        fieldMass (N.2.field i) ≤ max A (2 + 4 * R) := by
  classical
  obtain ⟨d, M⟩ := M
  rcases d with _ | _ | d
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hN
    obtain rfl := List.mem_singleton.mp h
    have hpos (i : Fin 2) : dist (realPosition x) (realPosition (w i).1) ≤ R :=
      hF i (w i) (Fintype.mem_piFinset.mp (Finset.mem_toList.mp hw) i)
    have hd : dist (realPosition (w 0).1) (realPosition (w 1).1) ≤ 2 * R := by
      have h := dist_triangle (realPosition (w 0).1) (realPosition x) (realPosition (w 1).1)
      rw [dist_comm (realPosition (w 0).1) (realPosition x)] at h
      linarith [hpos 0, hpos 1]
    exact ⟨norm_prepare_coefficient_le z M w hA (by norm_num) hM, fun i =>
      ⟨fieldWithin_quadraticRemainderWord w hpos i,
        (fieldMass_quadraticRemainderWord_le w i).trans
          ((by linarith : 2 + 2 * dist (realPosition (w 0).1) (realPosition (w 1).1) ≤
            2 + 4 * R).trans (le_max_right _ _))⟩⟩
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hN
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
    have hpos (i : Fin 4) : dist (realPosition x) (realPosition (w i).1) ≤ R :=
      hF i (w i) (Fintype.mem_piFinset.mp (Finset.mem_toList.mp hw) i)
    exact ⟨norm_prepare_coefficient_le z M w hA (by norm_num) hM, fun i =>
      ⟨(fieldWithin_quarticRemainderWords w hpos k i).mono (by linarith),
        (fieldMass_quarticRemainderWords_le w k i).trans
          ((by linarith : (2 : ℝ) ≤ 2 + 4 * R).trans (le_max_right _ _))⟩⟩
  · obtain rfl := List.mem_singleton.mp hN
    refine ⟨?_, fun i => ⟨(hF i).mono (by linarith), (hM i).trans (le_max_left _ _)⟩⟩
    change ‖rescaleEven z (d + 2) * M.weight‖ ≤ ‖rescaleEven z (d + 2)‖ * ‖M.weight‖ * A ^ 4
    rw [norm_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
import Mathlib.Tactic

/-! # Signed bare contours with the Fermi characters restored

At a fixed input word, a determinant term assigns distinct contour
sites to all slots. The coordinate of the distinguished slot
determines the anchor of that contour. At an internal pair, the
summed common color restores the original-field line.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- Expand one anchored input vertex with its Fermi phases restored.
For a given permutation the anchor index is exactly the image of the
distinguished occurrence. -/
theorem planeTopBareWord_anchored_signed {n : ℕ} (offset : Fin n → Position)
    (hinj : Function.Injective offset) (w : Fin n → Leg) (root : Fin n) :
    (∑ i : Fin n, planeBareWordKernel
      (fun j => (w root).1 - offset i + offset j) w) *
      (∏ j, fermiPhase (w j).2 (w j).1) =
    (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      if ∀ j, (w root).1 - offset (σ root) + offset (σ j) = (w j).1 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, constantSiteVector (w j).1 (w j).2
      else 0 := by
  classical
  let P := ∏ j, fermiPhase (w j).2 (w j).1
  have hP : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)
  have hcancel (site : Fin n → Position) :
      planeBareWordKernel site w * P =
        (n.factorial : ℂ)⁻¹ *
          (Matrix.of fun i j => if site i = (w j).1 then constantSiteVector (site i) (w j).2
            else 0).det := by
    rw [planeBareWordKernel, Finset.prod_inv_distrib]
    change (n.factorial : ℂ)⁻¹ * P⁻¹ * _ * P = _
    field_simp
  change (_ : ℂ) * P = _
  rw [Finset.sum_mul]
  simp_rw [hcancel, ← Finset.mul_sum, Matrix.det_apply']
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have honly (i : Fin n) (hi : i ≠ σ root) :
      (w root).1 - offset i + offset (σ root) ≠ (w root).1 := by
    intro h
    apply hi
    apply hinj
    have hz : offset i - offset (σ root) = 0 := by
      calc
        _ = (w root).1 - ((w root).1 - offset i + offset (σ root)) := by abel
        _ = 0 := by rw [h, sub_self]
    exact sub_eq_zero.mp hz
  rw [Finset.sum_eq_single_of_mem (σ root) (Finset.mem_univ _)]
  · by_cases h : ∀ j, (w root).1 - offset (σ root) + offset (σ j) = (w j).1
    · simp [h]
    · obtain ⟨j, hj⟩ := not_forall.mp h
      rw [if_neg h, Finset.prod_eq_zero (Finset.mem_univ j)]
      · simp
      · simp [hj]
  · intro i _ hi
    rw [Finset.prod_eq_zero (Finset.mem_univ root)]
    · simp
    · simp [honly i hi]

/-- Restoring and summing the common color of a top-shell pair gives
the original-field covariance at the signed displacement. -/
theorem planeTopPhysicalLine_eq_restored_pair (x y : Position) :
    (∑ γ : Fin 4, constantSiteVector x γ * constantSiteVector y γ *
      planeCovariance 0 0 (x, γ) (y, γ)) = planeTopPhysicalLine (x - y) := by
  unfold planeTopPhysicalLine
  apply Finset.sum_congr rfl
  intro γ _
  have hphase : fermiPhase γ x * fermiPhase γ y = fermiPhase γ (x - y) := by
    have he : fermiPhase γ x = fermiPhase γ (x - y) * fermiPhase γ y := by
      rw [← fermiPhase_add, sub_add_cancel]
    rw [he, mul_assoc, ← pow_two, fermiPhase_sq, mul_one]
  have hcov : planeCovariance 0 0 (x, γ) (y, γ) =
      planeCovariance 0 0 (x - y, γ) (0, γ) := by
    simp only [planeCovariance, ite_true, Prod.mk_sub_mk, sub_zero]
  rw [hcov, constantSiteVector, constantSiteVector, mul_mul_mul_comm, ← pow_two, hphase]

end TiltedIsing.Impl.Reference.GMT17Native

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickFubini
import Mathlib.Tactic

/-!
# From pinned Wick mass to the full low-form sum

The absolute convergence required for full-form Wick slicing has one
additional freely summed lattice variable beyond the pinned
mass. That variable is paid by the summable external low occurrence.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Complete occurrence configurations split into the freely summed
anchor site and a pinned configuration with the same labels. -/
@[expose] def jetWickUnpinEquiv {I L : Type*} (pin : I) :
    (I → L × (ℤ × ℤ)) ≃
      (ℤ × ℤ) × {v : I → L × (ℤ × ℤ) // (v pin).2 = 0} where
  toFun v := ((v pin).2, ⟨fun i => ((v i).1, (v i).2 - (v pin).2), sub_self _⟩)
  invFun a i := ((a.2.val i).1, (a.2.val i).2 + a.1)
  left_inv v := by
    funext i
    exact Prod.ext rfl (sub_add_cancel _ _)
  right_inv := by
    rintro ⟨x, ⟨v, hv⟩⟩
    apply Prod.ext
    · change (v pin).2 + x = x
      rw [hv, zero_add]
    · apply Subtype.ext
      funext i
      change ((v i).1, (v i).2 + x - ((v pin).2 + x)) = v i
      rw [hv, zero_add, add_sub_cancel_right]

/-- A translation-invariant modulus with summable pinned mass is jointly
summable after inserting an absolute lattice test at the anchor.
The bound allows an arbitrary bounded factor depending on the complete
unrestricted configuration. -/
theorem jetWick_full_summable_of_pinned {I L : Type*}
    (pin : I) (F : (I → L × (ℤ × ℤ)) → ℂ)
    (htrans : ∀ v t, ‖F (fun i => ((v i).1, (v i).2 + t))‖ = ‖F v‖)
    (hpin : Summable (fun v : {v : I → L × (ℤ × ℤ) // (v pin).2 = 0} => ‖F v.val‖))
    (φ : L → (ℤ × ℤ) → ℂ) (M : (ℤ × ℤ) → ℝ)
    (hM : Summable M) (hMnonneg : ∀ x, 0 ≤ M x) (hMbound : ∀ l x, ‖φ l x‖ ≤ M x)
    (T : (I → L × (ℤ × ℤ)) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ v, ‖T v‖ ≤ B) :
    Summable (fun v : I → L × (ℤ × ℤ) =>
      ‖F v * φ (v pin).1 (v pin).2 * T v‖) := by
  let e := jetWickUnpinEquiv (L := L) pin
  have H := (hM.mul_of_nonneg hpin hMnonneg (fun _ => norm_nonneg _)).mul_right B
  apply ((e.symm.summable_iff).mp ?_)
  apply H.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨t, ⟨v, hv⟩⟩
  change ‖F (fun i => ((v i).1, (v i).2 + t)) * φ (v pin).1 ((v pin).2 + t) *
    T (e.symm (t, ⟨v, hv⟩))‖ ≤ M t * ‖F v‖ * B
  rw [hv, zero_add, norm_mul, norm_mul, htrans]
  rw [mul_comm (M t)]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hMbound _ _) (norm_nonneg _)) (hT _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hMnonneg _))

end TiltedIsing.Impl.RG

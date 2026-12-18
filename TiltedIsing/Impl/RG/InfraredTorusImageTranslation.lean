-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImageGram
import Mathlib.Tactic

/-! # Image sums at arbitrary lifts

See the proof of Corollary 5.35 [`cor:infrared-torus`]. Changing a lift only changes its unitary gauge factor;
in particular a closest lift can be used for the torus-distance bound.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The gauge definition is the actual period image sum at every lift,
not merely at the chosen representative of the quotient class. -/
theorem infraredTorusImageCovariance_eq_image_sum
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) :
    infraredTorusImageCovariance Γ τ f x = ∑' γ : Γ, τ γ * f (x + γ.val) := by
  let q : (ℤ × ℤ) ⧸ Γ := x
  let r := infraredTorusImageEquiv Γ (q, 0)
  have hr : (r : (ℤ × ℤ) ⧸ Γ) = (x : (ℤ × ℤ) ⧸ Γ) :=
    infraredTorusImageEquiv_quotient Γ q 0
  let δ : Γ := ⟨r - x, QuotientAddGroup.eq_iff_sub_mem.mp hr⟩
  have he (γ : Γ) : r + γ.val = x + (δ + γ).val := by
    change r + γ.val = x + ((r - x) + γ.val)
    abel
  have hsum : infraredTwistedPeriodization Γ (fun _ => 1) (fun y => τ y * f y) q =
      τ x * ∑' γ : Γ, τ γ * f (x + γ.val) := by
    unfold infraredTwistedPeriodization
    simp only [one_mul]
    have himage (γ : Γ) : infraredTorusImageEquiv Γ (q, γ) = r + γ.val :=
      infraredTorusImageEquiv_add Γ q γ
    simp_rw [himage]
    simp_rw [he]
    have hridx := (Equiv.addLeft δ).tsum_eq (fun γ : Γ => τ (x + γ.val) * f (x + γ.val))
    simp only [Equiv.coe_addLeft] at hridx
    rw [hridx]
    simp_rw [AddChar.map_add_eq_mul, mul_assoc]
    exact tsum_mul_left
  unfold infraredTorusImageCovariance
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (τ.val_isUnit x).ne_zero, one_mul]

/-- Translation by a direct period changes the kernel by the inverse
boundary phase. Thus all absolute kernel bounds descend to the torus. -/
theorem infraredTorusImageCovariance_period
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (x : ℤ × ℤ) (γ : Γ) :
    infraredTorusImageCovariance Γ τ f (x + γ.val) =
      (τ γ)⁻¹ * infraredTorusImageCovariance Γ τ f x := by
  unfold infraredTorusImageCovariance
  have hγ : (γ.val : (ℤ × ℤ) ⧸ Γ) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr γ.property
  simp only [QuotientAddGroup.mk_add, hγ, add_zero, AddChar.map_add_eq_mul, mul_inv_rev]
  ring

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusFourier
import Mathlib.Tactic

/-! # Twisted Fourier identification in a local gauge

See the proof of Corollary 5.35 [`cor:infrared-torus`]. A unitary lattice character shifts
the quotient frequencies. The gauge is the actual lift used by the
existing image enumeration, and its phase cancels explicitly.
-/

public section
open Classical
open scoped BigOperators Pointwise
namespace TiltedIsing.Impl.RG

private theorem subtype_cast_refl_symm {α : Type*} {p q : α → Prop}
    (hpq : p = q)
    (h : (Subtype p ≃ Subtype p) = (Subtype p ≃ Subtype q)) (x : Subtype q) :
    ((cast h (Equiv.refl (Subtype p))).symm x).val = x.val := by
  subst q
  rfl

/-- Adding a period in the image enumeration translates the same lift. -/
theorem infraredTorusImageEquiv_add (Γ : AddSubgroup (ℤ × ℤ))
    (q : (ℤ × ℤ) ⧸ Γ) (γ : Γ) :
    infraredTorusImageEquiv Γ (q, γ) =
      infraredTorusImageEquiv Γ (q, 0) + (γ : ℤ × ℤ) := by
  have hpq : (fun x : ℤ × ℤ => Quotient.mk'' x = q) =
      (fun x : ℤ × ℤ => x ∈ q.out +ᵥ (Γ : Set (ℤ × ℤ))) := by
    rw [← QuotientAddGroup.eq_class_eq_leftCoset]
    simp only [Quotient.out_eq]
    rfl
  simp [infraredTorusImageEquiv, AddSubgroup.addGroupEquivQuotientProdAddSubgroup,
    AddSubgroup.leftCosetEquivAddSubgroup, Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight]
  simp only [subtype_cast_refl_symm hpq]

/-- Multiplying the twisted image sum by the lift's character gives
the ordinary quotient image sum of the gauged planar kernel. -/
theorem infraredTwistedPeriodization_gauge
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (f : ℤ × ℤ → ℂ) (q : (ℤ × ℤ) ⧸ Γ) :
    τ (infraredTorusImageEquiv Γ (q, 0)) *
      infraredTwistedPeriodization Γ (fun γ => τ γ) f q =
        infraredTwistedPeriodization Γ (fun _ => 1) (fun x => τ x * f x) q := by
  unfold infraredTwistedPeriodization
  rw [← tsum_mul_left]
  apply tsum_congr
  intro γ
  simp only [one_mul]
  rw [infraredTorusImageEquiv_add Γ q γ, AddChar.map_add_eq_mul]
  ring

/-- Every ambient unitary character has the shifted finite Fourier
representation, derived from its convergent image sum. The norm-one
premise is precisely the source unitary boundary condition. -/
theorem infraredTwistedPeriodization_shifted_fourier
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖))
    (q : (ℤ × ℤ) ⧸ Γ) :
    τ (infraredTorusImageEquiv Γ (q, 0)) *
      infraredTwistedPeriodization Γ (fun γ => τ γ) f q =
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ *
        ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
          (∑' x : ℤ × ℤ, τ x * f x * χ (-(x : (ℤ × ℤ) ⧸ Γ))) * χ q := by
  rw [infraredTwistedPeriodization_gauge]
  apply infraredTwistedPeriodization_fourier_inversion
  simpa only [norm_mul, hτ, one_mul] using hf

end TiltedIsing.Impl.RG

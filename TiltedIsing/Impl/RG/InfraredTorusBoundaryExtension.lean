-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusGeometry
import Mathlib.Tactic

/-! # Extending every unitary boundary character

Corollary 5.35 [`cor:infrared-torus`]. Choosing arguments on a direct-period basis gives an
ambient unitary character. Thus the shifted Fourier identification for
ambient characters covers every boundary character in the source.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- An ambient character extending the prescribed boundary phases on
the direct-period basis. Arguments are used only to choose a lift;
the resulting restriction is proved to equal the given character. -/
@[expose] noncomputable def infraredTorusBoundaryExtension
    {Γ : AddSubgroup (ℤ × ℤ)} (P : InfraredTorusPeriodBasis Γ)
    (η : AddChar Γ ℂ) : AddChar (ℤ × ℤ) ℂ where
  toFun x := Complex.exp (-Complex.I * (momentumPairing
    (infraredCharacterMomentum (η.compAddMonoidHom P.period.toAddMonoidHom))
    (P.linear.symm (x.1, x.2)) : ℂ))
  map_zero_eq_one' := by
    have hz : P.linear.symm (0, 0) = 0 := P.linear.symm.map_zero
    simp [hz, momentumPairing]
  map_add_eq_mul' := by
    intro x y
    rw [← Complex.exp_add]
    congr 1
    have he : (((x + y).1 : ℝ), ((x + y).2 : ℝ)) =
        ((x.1 : ℝ), (x.2 : ℝ)) + ((y.1 : ℝ), (y.2 : ℝ)) := by ext <;> simp
    rw [he, map_add]
    simp [momentumPairing]
    ring

/-- The ambient extension is unitary on the entire lattice. -/
theorem infraredTorusBoundaryExtension_unitary
    {Γ : AddSubgroup (ℤ × ℤ)} (P : InfraredTorusPeriodBasis Γ)
    (η : AddChar Γ ℂ) (x : ℤ × ℤ) :
    ‖infraredTorusBoundaryExtension P η x‖ = 1 := by
  change ‖Complex.exp (-Complex.I * (_ : ℂ))‖ = 1
  rw [Complex.norm_exp]
  simp

/-- Every prescribed unitary boundary character is exactly the restriction
of the ambient character constructed above; no extension premise is needed.
-/
theorem infraredTorusBoundaryExtension_restrict
    {Γ : AddSubgroup (ℤ × ℤ)} (P : InfraredTorusPeriodBasis Γ)
    (η : AddChar Γ ℂ) (hη : ∀ γ, ‖η γ‖ = 1) (γ : Γ) :
    infraredTorusBoundaryExtension P η γ = η γ := by
  let z := P.period.symm γ
  have he : P.period z = γ := P.period.apply_symm_apply γ
  have hlin : P.linear.symm (γ.val.1, γ.val.2) = ((z.1 : ℝ), (z.2 : ℝ)) := by
    rw [← he, ← P.integral z, P.linear.symm_apply_apply]
  change Complex.exp (-Complex.I * (momentumPairing
    (infraredCharacterMomentum (η.compAddMonoidHom P.period.toAddMonoidHom))
    (P.linear.symm (γ.val.1, γ.val.2)) : ℂ)) = _
  rw [hlin, ← infraredCharacterMomentum_apply _ (fun x => hη (P.period x)) z]
  change η (P.period z) = η γ
  rw [he]

/-- All unitary boundary characters are included in the ambient-character
Fourier and Gram results. -/
theorem infraredTorus_unitary_boundary_extension
    {Γ : AddSubgroup (ℤ × ℤ)} (P : InfraredTorusPeriodBasis Γ)
    (η : AddChar Γ ℂ) (hη : ∀ γ, ‖η γ‖ = 1) :
    ∃ τ : AddChar (ℤ × ℤ) ℂ, (∀ x, ‖τ x‖ = 1) ∧ ∀ γ : Γ, τ γ = η γ :=
  ⟨infraredTorusBoundaryExtension P η, infraredTorusBoundaryExtension_unitary P η,
    infraredTorusBoundaryExtension_restrict P η hη⟩

end TiltedIsing.Impl.RG

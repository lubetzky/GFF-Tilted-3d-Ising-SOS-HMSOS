-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCharacterGrid

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Centered reciprocal cells for the shifted Fourier grid -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set
open scoped Classical

noncomputable section

/-- Restriction of a Fourier character to the two ordered period generators. -/
def freeSectorPeriodHom (T : RGTorusShape) : (Circle × Circle) →* (Circle × Circle) where
  toFun := freeSectorPeriodCharacter T
  map_one' := by simp [freeSectorPeriodCharacter]
  map_mul' x y := by
    apply Prod.ext <;> simp only [freeSectorPeriodCharacter, Prod.fst_mul, Prod.snd_mul, mul_zpow]
    all_goals ac_rfl

theorem freeSectorPeriodHom_apply (T : RGTorusShape) (z : Circle × Circle) :
    freeSectorPeriodHom T z = freeSectorPeriodCharacter T z := rfl

/-- The principal half-open square used in the translated reciprocal-cell tiling. -/
def freeSectorPrincipalSquare : Set (ℝ × ℝ) :=
  Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi

/-- The two principal angles of a boundary character. -/
def freeSectorPrincipalAngles (θ : Circle × Circle) : ℝ × ℝ :=
  ((θ.1 : ℂ).arg, (θ.2 : ℂ).arg)

theorem freeSectorPrincipalAngles_mem (θ : Circle × Circle) :
    freeSectorPrincipalAngles θ ∈ freeSectorPrincipalSquare :=
  ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩⟩

theorem freeSectorMomentumPoint_principalAngles (θ : Circle × Circle) :
    freeSectorMomentumPoint (freeSectorPrincipalAngles θ) = θ :=
  Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)

theorem freeSectorPrincipalAngles_momentumPoint {u : ℝ × ℝ}
    (hu : u ∈ freeSectorPrincipalSquare) :
    freeSectorPrincipalAngles (freeSectorMomentumPoint u) = u :=
  Prod.ext (Circle.arg_exp hu.1.1 hu.1.2) (Circle.arg_exp hu.2.1 hu.2.2)

/-- The Fourier point inside the cell centered at `z`, parametrized by
the two principal period offsets. -/
def freeSectorReciprocalCellPoint (T : RGTorusShape) (z : Circle × Circle) (u : ℝ × ℝ) :
    Circle × Circle :=
  z * freeSectorMomentumPoint (freeSectorReciprocalShift T u)

/-- A reciprocal shift induces the corresponding shift of period phases. -/
theorem freeSectorPeriodHom_shift (T : RGTorusShape) (u : ℝ × ℝ) :
    freeSectorPeriodHom T (freeSectorMomentumPoint (freeSectorReciprocalShift T u)) =
      freeSectorMomentumPoint u := by
  rw [freeSectorPeriodHom_apply, freeSectorPeriodCharacter_momentumPoint]
  let B := T.basis
  apply Prod.ext
  · change Circle.exp ((B.a : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.c : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2)) = Circle.exp u.1
    congr 1
    linear_combination u.1 * B.right₁₁ + u.2 * B.right₂₁
  · change Circle.exp ((B.b : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.d : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2)) = Circle.exp u.2
    congr 1
    linear_combination u.1 * B.right₁₂ + u.2 * B.right₂₂

/-- Pull a Fourier point back to the appropriate square by taking the
principal arguments of its restricted character relative to the twist. -/
def freeSectorReciprocalCellOffset (T : RGTorusShape) (θ p : Circle × Circle) : ℝ × ℝ :=
  freeSectorPrincipalAngles (freeSectorPeriodHom T p / θ)

/-- The grid center of the unique half-open cell containing a Fourier point. -/
def freeSectorReciprocalCellCenter (T : RGTorusShape) (θ p : Circle × Circle) :
    Circle × Circle :=
  p / freeSectorMomentumPoint (freeSectorReciprocalShift T (freeSectorReciprocalCellOffset T θ p))

theorem freeSectorReciprocalCellCenter_mem (T : RGTorusShape) (θ p : Circle × Circle) :
    freeSectorReciprocalCellCenter T θ p ∈ freeSectorCharacterGrid T θ := by
  rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, freeSectorReciprocalCellCenter,
    map_div, freeSectorPeriodHom_shift, freeSectorReciprocalCellOffset,
    freeSectorMomentumPoint_principalAngles]
  exact div_div_self' _ _

theorem freeSectorReciprocalCellPoint_center_offset (T : RGTorusShape)
    (θ p : Circle × Circle) :
    freeSectorReciprocalCellPoint T (freeSectorReciprocalCellCenter T θ p)
      (freeSectorReciprocalCellOffset T θ p) = p := by
  rw [freeSectorReciprocalCellPoint, freeSectorReciprocalCellCenter, div_mul_cancel]

theorem freeSectorReciprocalCellOffset_point {T : RGTorusShape} {θ z : Circle × Circle}
    (hz : z ∈ freeSectorCharacterGrid T θ) {u : ℝ × ℝ} (hu : u ∈ freeSectorPrincipalSquare) :
    freeSectorReciprocalCellOffset T θ (freeSectorReciprocalCellPoint T z u) = u := by
  rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply] at hz
  rw [freeSectorReciprocalCellOffset, freeSectorReciprocalCellPoint, map_mul,
    freeSectorPeriodHom_shift, hz, mul_comm θ, mul_div_cancel_right,
    freeSectorPrincipalAngles_momentumPoint hu]

theorem freeSectorReciprocalCellCenter_point {T : RGTorusShape} {θ z : Circle × Circle}
    (hz : z ∈ freeSectorCharacterGrid T θ) {u : ℝ × ℝ} (hu : u ∈ freeSectorPrincipalSquare) :
    freeSectorReciprocalCellCenter T θ (freeSectorReciprocalCellPoint T z u) = z := by
  rw [freeSectorReciprocalCellCenter, freeSectorReciprocalCellOffset_point hz hu,
    freeSectorReciprocalCellPoint, mul_div_cancel_right]

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. For every torus and boundary
character, its full shifted reciprocal grid indexes the half-open
parallelograms. Every Fourier point has exactly one cell and one offset. -/
def freeSectorReciprocalCellEquiv (T : RGTorusShape) (θ : Circle × Circle) :
    (↥(freeSectorCharacterGrid T θ) × ↥freeSectorPrincipalSquare) ≃ (Circle × Circle) where
  toFun v := freeSectorReciprocalCellPoint T v.1 v.2
  invFun p := (⟨freeSectorReciprocalCellCenter T θ p, freeSectorReciprocalCellCenter_mem T θ p⟩,
    ⟨freeSectorReciprocalCellOffset T θ p, freeSectorPrincipalAngles_mem _⟩)
  left_inv v := Prod.ext (Subtype.ext (freeSectorReciprocalCellCenter_point v.1.2 v.2.2))
    (Subtype.ext (freeSectorReciprocalCellOffset_point v.1.2 v.2.2))
  right_inv := freeSectorReciprocalCellPoint_center_offset T θ

/-- The real offset of any point in a centered reciprocal cell is bounded
by (2 H \pi/N), uniformly in the center and twist (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem freeSectorReciprocalShift_norm_of_mem (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) {u : ℝ × ℝ} (hu : u ∈ freeSectorPrincipalSquare) :
    ‖freeSectorReciprocalShift T u‖ ≤ 2 * H * Real.pi / (T.scale : ℝ) := by
  have he : freeSectorCharacterMode T (freeSectorMomentumPoint u) 0 =
      freeSectorReciprocalShift T u := by
    have hzero : freeSectorMomentumCharacter T 0 = 1 := by
      simp [freeSectorMomentumCharacter]
    have h := freeSectorPrincipalAngles_momentumPoint hu
    simp only [freeSectorCharacterMode, hzero, Prod.fst_one, Prod.snd_one, div_one, zero_add]
    exact congrArg (freeSectorReciprocalShift T) h
  simpa only [sub_zero, he] using
    freeSectorCharacterMode_sub_norm_le T H hshape (freeSectorMomentumPoint u) 0

end

end TiltedIsing.Impl.RG

end

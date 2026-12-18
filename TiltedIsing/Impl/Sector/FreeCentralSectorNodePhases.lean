-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridSign

/-! # Node characters in terms of the winding center -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

private theorem negativeTwist_eq_momentumCharacter (T : RGTorusShape) :
    freeSectorNegativeTwist T = freeSectorMomentumCharacter T (Real.pi, -Real.pi) := by
  have hpi : Circle.exp Real.pi = -1 := by
    apply Circle.coe_injective
    exact Complex.exp_pi_mul_I
  rw [← freeSectorPeriodCharacter_momentumPoint, freeSectorNegativeTwist]
  congr 1
  exact Prod.ext hpi.symm (by simp [freeSectorMomentumPoint, hpi])

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`].
After removing the fixed sign character, the phases of the positive
node are the rotated winding center times the orientation of the period
basis. The identity holds for every matched density and either period
order, including the shifted densities used in the tilt. -/
theorem freeSectorNodeCharacter_div_negativeTwist (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    let σ := ((T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c) / freeSectorVolume T
    let m := freeSectorCenter T ρ
    freeSectorMomentumCharacter T (freeFermiMomentum ρ) / freeSectorNegativeTwist T =
      (Circle.exp (Real.pi * σ * m.2), Circle.exp (-Real.pi * σ * m.1)) := by
  let B := T.basis
  let V := freeSectorVolume T
  let D := (B.a : ℝ) * B.d - (B.b : ℝ) * B.c
  have hV : V ≠ 0 := by
    let : Nonempty (RGTorusBlackVertex T) := ⟨⟨(0, true), rfl⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₁₁ : D * B.i₁₁ = B.d := by
    dsimp [D]
    linear_combination (B.d : ℝ) * B.right₁₁ - (B.c : ℝ) * B.right₁₂
  have h₁₂ : D * B.i₁₂ = -B.b := by
    dsimp [D]
    linear_combination (B.a : ℝ) * B.right₁₂ - (B.b : ℝ) * B.right₁₁
  have h₂₁ : D * B.i₂₁ = -B.c := by
    dsimp [D]
    linear_combination (B.d : ℝ) * B.right₂₁ - (B.c : ℝ) * B.right₂₂
  have h₂₂ : D * B.i₂₂ = B.a := by
    dsimp [D]
    linear_combination (B.a : ℝ) * B.right₂₂ - (B.b : ℝ) * B.right₂₁
  have hm₁ : (D / V) * (B.i₁₁ * (V * ρ.1 1) + B.i₁₂ * (-(V * ρ.1 2))) =
      (B.d : ℝ) * ρ.1 1 + (B.b : ℝ) * ρ.1 2 := by
    calc
      _ = (D * B.i₁₁) * ρ.1 1 - (D * B.i₁₂) * ρ.1 2 := by
        field_simp [hV]
        ring
      _ = _ := by rw [h₁₁, h₁₂]; ring
  have hm₂ : (D / V) * (B.i₂₁ * (V * ρ.1 1) + B.i₂₂ * (-(V * ρ.1 2))) =
      -(B.c : ℝ) * ρ.1 1 - (B.a : ℝ) * ρ.1 2 := by
    calc
      _ = (D * B.i₂₁) * ρ.1 1 - (D * B.i₂₂) * ρ.1 2 := by
        field_simp [hV]
        ring
      _ = _ := by rw [h₂₁, h₂₂]
  dsimp only
  rw [negativeTwist_eq_momentumCharacter]
  apply Prod.ext
  · change Circle.exp ((B.a : ℝ) * (freeFermiMomentum ρ).1 -
        (B.c : ℝ) * (freeFermiMomentum ρ).2) /
      Circle.exp ((B.a : ℝ) * Real.pi - (B.c : ℝ) * (-Real.pi)) =
      Circle.exp (Real.pi * (D / V) *
        (B.i₂₁ * (V * ρ.1 1) + B.i₂₂ * (-(V * ρ.1 2))))
    rw [← Circle.exp_sub]
    congr 1
    change (B.a : ℝ) * (Real.pi * (1 - ρ.1 2)) -
      (B.c : ℝ) * (-Real.pi * (1 - ρ.1 1)) -
      ((B.a : ℝ) * Real.pi - (B.c : ℝ) * (-Real.pi)) = _
    rw [mul_assoc Real.pi (D / V), hm₂]
    ring
  · change Circle.exp ((B.b : ℝ) * (freeFermiMomentum ρ).1 -
        (B.d : ℝ) * (freeFermiMomentum ρ).2) /
      Circle.exp ((B.b : ℝ) * Real.pi - (B.d : ℝ) * (-Real.pi)) =
      Circle.exp (-Real.pi * (D / V) *
        (B.i₁₁ * (V * ρ.1 1) + B.i₁₂ * (-(V * ρ.1 2))))
    rw [← Circle.exp_sub]
    congr 1
    change (B.b : ℝ) * (Real.pi * (1 - ρ.1 2)) -
      (B.d : ℝ) * (-Real.pi * (1 - ρ.1 1)) -
      ((B.b : ℝ) * Real.pi - (B.d : ℝ) * (-Real.pi)) = _
    rw [mul_assoc (-Real.pi) (D / V), hm₁]
    ring

end

end TiltedIsing.Impl.RG

end

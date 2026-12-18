-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNearestModes
public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
import Mathlib.Tactic

/-! # Reciprocal periods in Kasteleyn coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The source period matrix expressed in the coordinates of
`torusFirstStepActualModeMomentum` (§5.1 [`sec:fat-determinant`]; §5.5.2 [`sec:finite-volume-sources`]).
The mode-coordinate map flips the second coordinate of each period column. -/
def rgKasteleynModeBasis (B : RGPeriodBasis) : RGPeriodBasis where
  a := B.a
  b := B.b
  c := -B.c
  d := -B.d
  i₁₁ := B.i₁₁
  i₁₂ := -B.i₁₂
  i₂₁ := B.i₂₁
  i₂₂ := -B.i₂₂
  left₁₁ := B.left₁₁
  left₁₂ := by push_cast; linarith [B.left₁₂]
  left₂₁ := by push_cast; linarith [B.left₂₁]
  left₂₂ := by push_cast; simpa only [neg_mul_neg] using B.left₂₂
  right₁₁ := by push_cast; simpa only [neg_mul_neg] using B.right₁₁
  right₁₂ := by push_cast; simpa only [neg_mul_neg] using B.right₁₂
  right₂₁ := by push_cast; simpa only [neg_mul_neg] using B.right₂₁
  right₂₂ := by push_cast; simpa only [neg_mul_neg] using B.right₂₂

theorem rgKasteleynModeBasis_volume (B : RGPeriodBasis) :
    rgPeriodBasisVolume (rgKasteleynModeBasis B) = rgPeriodBasisVolume B := by
  unfold rgPeriodBasisVolume rgKasteleynModeBasis
  rw [show B.a * -B.d - B.b * -B.c = -(B.a * B.d - B.b * B.c) by ring, Int.natAbs_neg]

theorem rgKasteleynModeBasis_lattice (T : RGTorusShape) :
    rgPeriodLattice (rgKasteleynModeBasis T.basis) = torusFirstStepModePeriodLattice T := by
  simp only [torusFirstStepModePeriodLattice, rgPeriodLattice, AddMonoidHom.map_closure]
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    fin_cases i <;> rfl
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    fin_cases i <;> rfl

/-- The same torus expressed in mode coordinates. Its spatial shape
constant and volume are unchanged under the coordinate reflection. -/
def rgKasteleynModeTorus (T : RGTorusShape) : RGTorusShape where
  scale := T.scale
  basis := rgKasteleynModeBasis T.basis
  quotient_finite := by
    change Finite ((Lozenge.HexCoord ⧸ rgPeriodLattice (rgKasteleynModeBasis T.basis)) × Bool)
    rw [rgKasteleynModeBasis_lattice]
    infer_instance

theorem rgKasteleynModeTorus_shapeNorm (T : RGTorusShape) :
    rgTorusShapeNorm (rgKasteleynModeTorus T) = rgTorusShapeNorm T := by
  simp [rgKasteleynModeTorus, rgTorusShapeNorm, rgMatrixFrobenius, rgKasteleynModeBasis, neg_div]

/-- Angles of the orientation twist along the two period columns after the
site-to-mode coordinate change. -/
noncomputable def rgKasteleynModeShift (T : RGTorusShape) (y : Fin 3 → ℂ) : ℝ × ℝ :=
  let B := rgKasteleynModeBasis T.basis
  (torusFirstStepOrientationAngle y (B.a, B.c), torusFirstStepOrientationAngle y (B.b, B.d))

set_option backward.isDefEq.respectTransparency false in
/-- The actual Fourier multiplier momenta of the first step belong to the
source's (B^{-T}(2πℤ²+θ)) grid (§5.5.2 [`sec:finite-volume-sources`]).
Here (B) is expressed in the same coordinates as the Kasteleyn symbol. -/
theorem torusFirstStepActualModeMomentum_mem_rgKasteleynGrid (T : RGTorusShape)
    (y : Fin 3 → ℂ)
    (η : AddChar ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    let k := torusFirstStepActualModeMomentum y η
    ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi))) ∈
      rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) := by
  intro k
  let B := rgKasteleynModeBasis T.basis
  let τ := torusFirstStepOrientationCharacter y
  let α := infraredShiftedCharacter (torusFirstStepModePeriodLattice T) τ η
  have hunit (u : ℤ × ℤ) : ‖α u‖ = 1 := by
    simp only [α, τ, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      norm_mul, torusFirstStepOrientationCharacter_norm, η.norm_apply, mul_one]
  have hperiod (u : ℤ × ℤ) (hu : u ∈ rgPeriodLattice B) :
      ∃ m : ℤ, momentumPairing k ((u.1 : ℝ), (u.2 : ℝ)) =
        torusFirstStepOrientationAngle y u + 2 * Real.pi * m := by
    rw [rgKasteleynModeBasis_lattice T] at hu
    have hu0 := (QuotientAddGroup.eq_zero_iff u).mpr hu
    have hα : α u = τ u := by
      simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_neg, hu0, neg_zero, AddChar.map_zero_eq_one, mul_one]
    have hk₁ : k.1 = -(infraredCharacterMomentum α).1 := rfl
    have hk₂ : k.2 = -(infraredCharacterMomentum α).2 := rfl
    have hplane :
        Complex.exp (Complex.I * (momentumPairing k (u.1, u.2) : ℂ)) = τ u := by
      rw [← hα, infraredCharacterMomentum_apply α hunit u]
      congr 1
      simp only [momentumPairing, hk₁, hk₂, neg_mul, ← neg_add, Complex.ofReal_neg]
      ring
    change Complex.exp (Complex.I * (momentumPairing k (u.1, u.2) : ℂ)) =
      Complex.exp (Complex.I * (torusFirstStepOrientationAngle y u : ℂ)) at hplane
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hplane
    refine ⟨m, ?_⟩
    have hh := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] at hh
    norm_num at hh
    linarith
  have hfirst : (B.a, B.c) ∈ rgPeriodLattice B :=
    AddSubgroup.subset_closure ⟨(0 : Fin 2), rfl⟩
  have hsecond : (B.b, B.d) ∈ rgPeriodLattice B :=
    AddSubgroup.subset_closure ⟨(1 : Fin 2), rfl⟩
  obtain ⟨i, hi⟩ := hperiod _ hfirst
  obtain ⟨j, hj⟩ := hperiod _ hsecond
  let θ := rgKasteleynModeShift T y
  have hi' : 2 * Real.pi * (i : ℝ) + θ.1 = (B.a : ℝ) * k.1 + B.c * k.2 := by
    change k.1 * (B.a : ℝ) + k.2 * (B.c : ℝ) = θ.1 + 2 * Real.pi * i at hi
    linarith
  have hj' : 2 * Real.pi * (j : ℝ) + θ.2 = (B.b : ℝ) * k.1 + B.d * k.2 := by
    change k.1 * (B.b : ℝ) + k.2 * (B.d : ℝ) = θ.2 + 2 * Real.pi * j at hj
    linarith
  have hx : B.i₁₁ * (2 * Real.pi * i + θ.1) + B.i₂₁ * (2 * Real.pi * j + θ.2) = k.1 := by
    rw [hi', hj']
    calc
      _ = ((B.a : ℝ) * B.i₁₁ + B.b * B.i₂₁) * k.1 +
          ((B.c : ℝ) * B.i₁₁ + B.d * B.i₂₁) * k.2 := by ring
      _ = _ := by rw [B.left₁₁, B.left₂₁]; ring
  have hy : B.i₁₂ * (2 * Real.pi * i + θ.1) + B.i₂₂ * (2 * Real.pi * j + θ.2) = k.2 := by
    rw [hi', hj']
    calc
      _ = ((B.a : ℝ) * B.i₁₂ + B.b * B.i₂₂) * k.1 +
          ((B.c : ℝ) * B.i₁₂ + B.d * B.i₂₂) * k.2 := by ring
      _ = _ := by rw [B.left₁₂, B.left₂₂]; ring
  have h := rgMomentumPoint_mem_rgMomentumGrid B θ (i,j)
  simpa only [rgMomentumPoint, hx, hy] using h

end TiltedIsing.Impl.Transfer

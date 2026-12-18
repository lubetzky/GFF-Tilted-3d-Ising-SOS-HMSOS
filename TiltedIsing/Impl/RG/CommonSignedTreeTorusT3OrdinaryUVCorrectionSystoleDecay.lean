-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # The systole of a shape-bounded torus is at most a constant times the scale

For an admissible family the shape norm `‖n⁻¹ B‖ + ‖n B⁻¹‖` of every torus is at most
`shapeConstant`. The first column of the period basis is a nonzero period of length at most
`‖B‖ ≤ n · ‖n⁻¹ B‖`, whence the systole is at most `shapeConstant * n`. Consequently the artificial
length weight `(c + a') √(s₀ R)` at the quarter-systole cut `R` is paid by the size guard
`η cstar n` of an oversize owner as soon as the scale `n` is large.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge

private theorem uvPeriodBasis_firstColumn_ne_zero (T : RGTorusShape) :
    ((T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2) ≠ 0 := by
  intro h
  have ha : (T.basis.a : ℝ) = 0 := by nlinarith [sq_nonneg (T.basis.a : ℝ), sq_nonneg (T.basis.c : ℝ)]
  have hc : (T.basis.c : ℝ) = 0 := by nlinarith [sq_nonneg (T.basis.a : ℝ), sq_nonneg (T.basis.c : ℝ)]
  have h1 := T.basis.right₁₁
  rw [ha, hc] at h1
  simp at h1

/-- The shape norm of a torus is nonnegative. -/
theorem rgTorusShapeNorm_nonneg (T : RGTorusShape) : 0 ≤ rgTorusShapeNorm T := by
  unfold rgTorusShapeNorm rgMatrixFrobenius
  positivity

/-- A torus whose shape norm is at most `H` has systole at most `H` times its scale. -/
theorem vacuumTreeSystole_le_scale_of_shapeNorm (T : RGTorusShape) {H : ℝ}
    (h : rgTorusShapeNorm T ≤ H) :
    vacuumTreeSystole T ≤ H * ((T.scale : ℕ) : ℝ) := by
  set n : ℝ := ((T.scale : ℕ) : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast T.scale.pos
  have hH : 0 ≤ H := le_trans (rgTorusShapeNorm_nonneg T) h
  let p : rgPeriodLattice T.basis :=
    ⟨(T.basis.a, T.basis.c), AddSubgroup.subset_closure ⟨0, by simp⟩⟩
  have hp : p ≠ 0 := by
    intro hp0
    have h₁ : T.basis.a = 0 := congrArg (fun q : rgPeriodLattice T.basis => q.val.1) hp0
    have h₂ : T.basis.c = 0 := congrArg (fun q : rgPeriodLattice T.basis => q.val.2) hp0
    apply uvPeriodBasis_firstColumn_ne_zero T
    simp [h₁, h₂]
  refine le_trans ((vacuumTreeSystole_spec T).2 p hp) ?_
  have hF : rgMatrixFrobenius ((T.basis.a : ℝ) / n) ((T.basis.b : ℝ) / n)
      ((T.basis.c : ℝ) / n) ((T.basis.d : ℝ) / n) ≤ H := by
    refine le_trans ?_ h
    unfold rgTorusShapeNorm
    have : 0 ≤ rgMatrixFrobenius (n * T.basis.i₁₁) (n * T.basis.i₁₂) (n * T.basis.i₂₁)
        (n * T.basis.i₂₂) := by unfold rgMatrixFrobenius; positivity
    linarith
  unfold rgMatrixFrobenius at hF
  have hs := (Real.sqrt_le_iff.mp hF).2
  have hmain : (T.basis.a : ℝ) ^ 2 + (T.basis.c : ℝ) ^ 2 ≤ (H * n) ^ 2 := by
    have h1 : ((T.basis.a : ℝ) / n) ^ 2 + ((T.basis.c : ℝ) / n) ^ 2 ≤ H ^ 2 := by
      nlinarith [sq_nonneg ((T.basis.b : ℝ) / n), sq_nonneg ((T.basis.d : ℝ) / n)]
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)] at h1
    nlinarith
  show momentumNorm (rgIntegerDisplacement (T.basis.a, T.basis.c)) ≤ H * n
  unfold momentumNorm rgIntegerDisplacement
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by simpa using hmain⟩

/-- The artificial length weight at the quarter-systole cut is paid by the size guard of an
oversize owner once the scale is large: if `b ≥ 0`, `0 ≤ s₀ ≤ sMax`, the shape norm of `T` is at
most `H`, and `b² sMax H / (4 (η cs)²) ≤ n`, then `b √(s₀ R) ≤ η (cs n)` for `R = systole / 4`. -/
theorem uvOversize_decay_of_shapeNorm (T : RGTorusShape) {H b s₀ sMax η cs : ℝ}
    (hT : rgTorusShapeNorm T ≤ H) (hb : 0 ≤ b) (hs₀ : 0 ≤ s₀) (hsMax : s₀ ≤ sMax)
    (hη : 0 < η) (hcs : 0 < cs)
    (hscale : b ^ 2 * sMax * H / (4 * (η * cs) ^ 2) ≤ ((T.scale : ℕ) : ℝ)) :
    b * Real.sqrt (s₀ * (vacuumTreeSystole T / 4)) ≤ η * (cs * ((T.scale : ℕ) : ℝ)) := by
  set n : ℝ := ((T.scale : ℕ) : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast T.scale.pos
  have hH : 0 ≤ H := le_trans (rgTorusShapeNorm_nonneg T) hT
  have hsys := vacuumTreeSystole_le_scale_of_shapeNorm T hT
  have hηc : 0 < η * cs := mul_pos hη hcs
  have h1 : b ^ 2 * sMax * H ≤ 4 * (η * cs) ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at hscale
    linarith
  have h2 : b ^ 2 * (s₀ * (vacuumTreeSystole T / 4)) ≤ (η * (cs * n)) ^ 2 := by
    have hsys0 : 0 ≤ vacuumTreeSystole T := by
      obtain ⟨p, _, hp⟩ := (vacuumTreeSystole_spec T).1
      rw [hp]
      unfold momentumNorm
      exact Real.sqrt_nonneg _
    have e1 : s₀ * (vacuumTreeSystole T / 4) ≤ sMax * (H * n) / 4 := by
      have : s₀ * vacuumTreeSystole T ≤ sMax * (H * n) :=
        mul_le_mul hsMax hsys hsys0 (le_trans hs₀ hsMax)
      linarith
    calc b ^ 2 * (s₀ * (vacuumTreeSystole T / 4)) ≤ b ^ 2 * (sMax * (H * n) / 4) :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ = (b ^ 2 * sMax * H) * n / 4 := by ring
      _ ≤ (4 * (η * cs) ^ 2 * n) * n / 4 := by gcongr
      _ = (η * (cs * n)) ^ 2 := by ring
  calc b * Real.sqrt (s₀ * (vacuumTreeSystole T / 4))
      = Real.sqrt (b ^ 2 * (s₀ * (vacuumTreeSystole T / 4))) := by
        rw [Real.sqrt_mul (sq_nonneg b) (s₀ * (vacuumTreeSystole T / 4)), Real.sqrt_sq hb]
    _ ≤ Real.sqrt ((η * (cs * n)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = η * (cs * n) := Real.sqrt_sq (by positivity)

/-- The premise `hdecay` of the oversize long-mass theorem, for a torus of an admissible family
with shape constant at most `H`, from a lower bound on the scale depending only on `b = c + a'`,
`sMax`, `H`, `η` and `F.cstar`. -/
theorem uvOversize_decay_of_admissible {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) {H b s₀ sMax η : ℝ} (hShape : F.shapeConstant ≤ H)
    (hb : 0 ≤ b) (hs₀ : 0 ≤ s₀) (hsMax : s₀ ≤ sMax) (hη : 0 < η)
    (hscale : b ^ 2 * sMax * H / (4 * (η * F.cstar) ^ 2) ≤ ((T.scale : ℕ) : ℝ)) :
    b * Real.sqrt (s₀ * (vacuumTreeSystole T / 4)) ≤ η * (F.cstar * ((T.scale : ℕ) : ℝ)) :=
  uvOversize_decay_of_shapeNorm T (le_trans (F.bounded_shape T hT) hShape) hb hs₀ hsMax hη
    F.cstar_pos hscale

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

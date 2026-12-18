-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticGain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Both physical starts of the native kinetic insertion

The native kinetic form pairs opposite charges at each of the two
physical starts of the cell. For equal signed momenta the black phase
is based at its physical coordinate and the white phase at its physical
coordinate minus e₁. Their product at displacement e₁ + T r is the
character of r in the cell lattice. This tests the full native insertion
on conserving modes in the existing cell coordinates.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem chartNativeKinetic_shift_restored (K : PlaneKernel)
    (t x : Position) (γ : Fin 4) :
    planeKineticKernel K ![(t, γ), (t + x, γ)] *
      (fermiPhase γ t * fermiPhase γ (t + x)) =
    planeKineticKernel K ![(0, γ), (x, γ)] * (fermiPhase γ 0 * fermiPhase γ x) := by
  have hn (y : Position) : fermiPhase γ y ≠ 0 := Complex.exp_ne_zero _
  simp only [planeKineticKernel, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true,
    add_sub_cancel_left, sub_zero]
  rw [div_mul_cancel₀ _ (mul_ne_zero (hn _) (hn _)),
    div_mul_cancel₀ _ (mul_ne_zero (hn _) (hn _))]

/-- The actual conserving phase on both physical starts. White
coordinates are shifted by their fixed sublattice offset. -/
theorem chartNativeKineticBothStarts_phase (q : ℝ × ℝ) (t r : Position) :
    positionCharacter (chartCellMomentum q) t *
      positionCharacter (-chartCellMomentum q) (t + chartCellSite 1 r - e₁) =
        positionCharacter (-q) r := by
  rcases q with ⟨q₁, q₂⟩
  rcases t with ⟨t₁, t₂⟩
  rcases r with ⟨r₁, r₂⟩
  unfold chartCellMomentum positionCharacter chartCellSite chartCellDisplacement e₁
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.mk_add_mk, Prod.mk_sub_mk,
    Fin.val_one, Nat.one_mod, Nat.cast_one, add_zero, sub_zero]
  push_cast
  ring

/-- The full native oriented quadratic symbol, counting each physical
black-charge start once per cell. There are no same-parity displacement
terms in the native stencil. -/
noncomputable def chartNativeKineticBothStarts (K : PlaneKernel) (ω : Fin 2)
    (q : ℝ × ℝ) : ℂ :=
  ∑ α : Fin 2, ∑' r : Position,
    let t := chartCellSite (α.castLE (by decide)) 0
    let x := chartCellSite 1 r
    ((2 : ℂ) * (∑ γ : Fin 4,
      (planeKineticKernel K ![(t, γ), (t + x, γ)] *
        (fermiPhase γ t * fermiPhase γ (t + x))) *
        (chartMajoranaInverseEntry γ (jetBlackLabel ω) *
          chartMajoranaInverseEntry γ (jetWhiteLabel ω)))) * positionCharacter (-q) r

/-- Each translate of the physical kinetic row contributes the restricted
folded symbol. The full oriented slow form counts both translates. -/
theorem chartNativeKineticBothStarts_eq_twice_folded {K : PlaneKernel}
    (h : PlaneKineticForm K) (ω : Fin 2) (q : ℝ × ℝ) :
    chartNativeKineticBothStarts K ω q = 2 * chartCellKineticSymbol ω (planeRatio K) q := by
  unfold chartNativeKineticBothStarts
  simp_rw [chartNativeKinetic_shift_restored,
    chartCellKineticRow_inverse_transport_of_kineticForm h]
  change (∑ _ : Fin 2, chartCellKineticSymbol ω (planeRatio K) q) = _
  rw [Fin.sum_univ_two, two_mul]

/-- The full transported first jet differs from the centered
insertion by an entire native jet, on the same massless input. -/
theorem chartNativeKineticBothStarts_sub_centered_hasDerivAt
    (D : InfraredShellData) (j : ℕ) {K : PlaneKernel} (h : PlaneKineticForm K)
    (ω a : Fin 2) :
    HasDerivAt (fun t : ℝ =>
      chartNativeKineticBothStarts K ω (t • jetMomentumBasis a) -
        ((chartCellCandidate D).kin j (planeRatio K)).symbol 1
          (jetQuadraticLabels ω) (fun _ => t • jetMomentumBasis a))
      (planeRatio K * chartCellUnit ω a) 0 := by
  simp_rw [chartNativeKineticBothStarts_eq_twice_folded h]
  have hd := (((chartCellKineticSymbol_hasDerivAt ω a (planeRatio K)).const_mul 2).sub
    (chartCenteredKinetic_hasDerivAt D j ω a (planeRatio K)))
  convert hd using 1
  ring

/-- The two-start native defect on diagonal conserving momenta is
linear at the origin. This bound separates it from the one-row
kinetic discrepancy, which is quadratic. -/
theorem chartNativeKineticBothStarts_sub_centered_diagonal_lower
    (D : InfraredShellData) (j : ℕ) {K : PlaneKernel} (h : PlaneKineticForm K)
    (ω : Fin 2) {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    (2 / Real.pi) * ‖planeRatio K‖ * |t| ≤
      ‖chartNativeKineticBothStarts K ω (t, t) -
        ((chartCellCandidate D).kin j (planeRatio K)).symbol 1
          (jetQuadraticLabels ω) (fun _ => (t, t))‖ := by
  let z := planeRatio K
  let E := Complex.exp ((t : ℂ) * Complex.I)
  have hfold : chartCellKineticSymbol ω z (t, t) = Complex.I * z * (Real.sin t : ℂ) * E := by
    have hcoord : chartCellMomentum (t, t) = (t, 0) := by
      simp [chartCellMomentum]
    rw [chartCellKineticSymbol_factor, hcoord]
    simp only [chartNativeUnit, ite_true, Real.sin_zero, Complex.ofReal_zero, mul_zero, add_zero, E]
    ring
  change _ ≤ ‖chartNativeKineticBothStarts K ω (t, t) -
    ((chartCellCandidate D).kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => (t, t))‖
  rw [chartNativeKineticBothStarts_eq_twice_folded h, hfold,
    chartCenteredKinetic_symbol_of_sine _ rfl]
  have hc : z * chartCellUnit ω 0 * (Real.sin t : ℂ) +
        z * chartCellUnit ω 1 * (Real.sin t : ℂ) =
      Complex.I * z * (Real.sin t : ℂ) := by
    fin_cases ω <;> norm_num [chartCellUnit, chartNativeUnit] <;> ring
  change _ ≤ ‖2 * (Complex.I * z * (Real.sin t : ℂ) * E) -
    (z * chartCellUnit ω 0 * (Real.sin t : ℂ) +
      z * chartCellUnit ω 1 * (Real.sin t : ℂ))‖
  rw [hc, show 2 * (Complex.I * z * (Real.sin t : ℂ) * E) -
    Complex.I * z * (Real.sin t : ℂ) =
      Complex.I * z * (Real.sin t : ℂ) * (2 * E - 1) by ring]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖E‖ = 1 := by
    rw [show E = Complex.exp (Complex.I * (t : ℂ)) by simp [E, mul_comm],
      Complex.norm_exp_I_mul_ofReal]
  have hv : 1 ≤ ‖2 * E - 1‖ := by
    have hx := norm_sub_le (2 * E - 1) (-1 : ℂ)
    rw [sub_neg_eq_add, sub_add_cancel, norm_mul, he,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one, norm_neg, norm_one] at hx
    linarith
  rw [show (2 / Real.pi) * ‖planeRatio K‖ * |t| = ‖z‖ * ((2 / Real.pi) * |t|) by
    dsimp only [z]
    ring]
  exact (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ht) (norm_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) hv)

end TiltedIsing.Impl.Reference.GMT17Native

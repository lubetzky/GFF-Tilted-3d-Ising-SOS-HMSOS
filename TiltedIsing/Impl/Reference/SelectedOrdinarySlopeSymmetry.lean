-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedSlope
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Quarter-turn symmetry and localization of the ordinary quadratic jet -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

/-- Rotation by `π/2` on antiperiodic momentum indices of the square torus. -/
@[expose] def nativeQuarterTurn (n : ℤ × ℤ) : ℤ × ℤ := (-n.2 - 1, n.1)

/-- The affine index rotation realizes the linear quarter-turn on the
momentum chart, including the antiperiodic shift. -/
theorem adaptedMode_nativeQuarterTurn (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (nativeQuarterTurn n) = (-(adaptedMode L n).2, (adaptedMode L n).1) := by
  apply Prod.ext
  · simp only [nativeQuarterTurn, adaptedMode, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  · rfl

/-- The chiral symbol contributes the phase `iω` under a quarter-turn.
This is the phase the two external fields must reproduce in the
quadratic coefficient. -/
theorem native_dispersion_nativeQuarterTurn (P : GMT20Parameters) (L : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion w (P.modeMomentum L (nativeQuarterTurn n)) =
      (Complex.I * ((w : ℤ) : ℂ)) * P.dispersion w (P.modeMomentum L n) := by
  simp only [modeMomentum, dispersion_chart, adaptedMode_nativeQuarterTurn,
    Complex.ofReal_neg]
  rcases Int.units_eq_one_or w with rfl | rfl <;>
    norm_num [Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

private theorem nativeQuarterTurn_planeNorm (L : ℝ) (n : ℤ × ℤ) :
    planeNorm (adaptedMode L (nativeQuarterTurn n)) = planeNorm (adaptedMode L n) := by
  rw [adaptedMode_nativeQuarterTurn]
  simp [planeNorm, add_comm]

/-- The quarter-turn preserves the exact finite infrared mode carrier. -/
theorem nativeQuarterTurn_mem_irModes {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (n : ℤ × ℤ) :
    nativeQuarterTurn n ∈ irModes c L ↔ n ∈ irModes c L := by
  have hmem (k : ℤ × ℤ) : k ∈ irModes c L ↔ planeNorm (adaptedMode L k) < c :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => by_contra fun hn => (not_le_of_gt h) (le_planeNorm_of_not_mem_irModes hc hL hn)⟩
  rw [hmem, hmem, nativeQuarterTurn_planeNorm]

/-- The phase on the rotated plus field compensates the change of the
native absorbed covariance, including the transition dressing. -/
theorem native_shellCovariance_nativeQuarterTurn (P : GMT20Parameters)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ)
    {n : ℤ × ℤ} (hn : n ∈ irModes c L) (w : ℤˣ) :
    let τ := nativeQuarterTurn n
    let a := irEquiv c L (⟨n, hn⟩, w)
    let aτ := irEquiv c L (⟨τ, (nativeQuarterTurn_mem_irModes hc hL n).2 hn⟩, w)
    (Complex.I * ((w : ℤ) : ℂ)) * P.shellCovariance c L j z aτ =
      P.shellCovariance c L j z a := by
  intro τ a aτ
  have hp : Complex.I * ((w : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp
  have hcut (k : ℕ) :
      P.irCutoff c k (adaptedMode L τ) = P.irCutoff c k (adaptedMode L n) := by
    rw [irCutoff, irCutoff, nativeQuarterTurn_planeNorm]
  have hdress :
      P.absorbedShell c j z (adaptedMode L τ) = P.absorbedShell c j z (adaptedMode L n) := by
    simp only [absorbedShell, irShell, hcut]
  simp only [a, aτ, τ, shellCovariance, Equiv.symm_apply_apply, hdress,
    native_dispersion_nativeQuarterTurn]
  rw [div_mul_eq_div_div_swap, mul_comm (Complex.I * ((w : ℤ) : ℂ)), div_mul_cancel₀ _ hp]

/-- Quarter-turn covariance of the four low-mode values forces the
first slope to equal `-iω` times the second slope. This identity uses
the actual finite readout and requires the signed transformation of
the values before taking their differences. -/
theorem nativeFiniteGrad_fst_eq_of_quarterTurn {c L : ℝ}
    (V : Alg (irDim c L)) (w : ℤˣ)
    (h : ∀ n, twoPointKernel c L V (nativeQuarterTurn n) w =
      (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w) :
    ((finiteLocalValues c L V).grad w).1 =
      -(Complex.I * ((w : ℤ) : ℂ)) * ((finiteLocalValues c L V).grad w).2 := by
  have h₀ := h (0, 0)
  have h₁ := h (-1, 0)
  have h₂ := h (0, -1)
  have h₃ := h (-1, -1)
  norm_num only [nativeQuarterTurn, neg_zero, neg_neg, zero_sub, sub_self] at h₀ h₁ h₂ h₃
  simp only [finiteLocalValues]
  linear_combination ((L : ℂ) / (4 * Real.pi)) * (h₂ + h₃ - h₀ - h₁)

/-- Reflecting the second momentum component while exchanging
chiralities makes the two second slopes opposite. -/
theorem nativeFiniteGrad_snd_neg_eq_of_chiralReflection {c L : ℝ}
    (V : Alg (irDim c L))
    (h : ∀ n : ℤ × ℤ, twoPointKernel c L V (n.1, -n.2 - 1) (-1) =
      twoPointKernel c L V n 1) :
    ((finiteLocalValues c L V).grad (-1)).2 = -((finiteLocalValues c L V).grad 1).2 := by
  have h₀ := h (0, 0)
  have h₁ := h (-1, 0)
  have h₂ := h (0, -1)
  have h₃ := h (-1, -1)
  norm_num only [neg_zero, neg_neg, zero_sub, sub_self] at h₀ h₁ h₂ h₃
  simp only [finiteLocalValues]
  linear_combination ((L : ℂ) / (4 * Real.pi)) * (h₂ - h₀ + h₃ - h₁)

/-- Once the two signed momentum symmetries hold, all four components
of the prepared slope reduce to the same plus second slope. The
kinetic subtraction preserves the symmetry relation at finite period. -/
theorem nativeShellInput_finiteGrad_eq_of_momentumSymmetries
    (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hsize : 2 * Real.pi / c ≤ L) (z : ℂ) (V : Alg (irDim c L))
    (hrot : ∀ w n, twoPointKernel c L V (nativeQuarterTurn n) w =
      (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w)
    (hreflect : ∀ n : ℤ × ℤ, twoPointKernel c L V (n.1, -n.2 - 1) (-1) =
      twoPointKernel c L V n 1) (w : ℤˣ) :
    let X := gmt20NativeShellInput P c L z V
    let d := ((finiteLocalValues c L X).grad 1).2
    (finiteLocalValues c L X).grad w = (-Complex.I * d, ((w : ℤ) : ℂ) * d) := by
  intro X d
  have hx (w : ℤˣ) := nativeShellInput_finiteGrad_eq P hc hL hsize z V w
  have hfst (w : ℤˣ) := nativeFiniteGrad_fst_eq_of_quarterTurn V w (hrot w)
  have hneg := nativeFiniteGrad_snd_neg_eq_of_chiralReflection V hreflect
  change (finiteLocalValues c L (gmt20NativeShellInput P c L z V)).grad w =
    (-Complex.I * ((finiteLocalValues c L (gmt20NativeShellInput P c L z V)).grad 1).2,
      ((w : ℤ) : ℂ) * ((finiteLocalValues c L (gmt20NativeShellInput P c L z V)).grad 1).2)
  rcases Int.units_eq_one_or w with rfl | rfl
  · rw [hx 1]
    simp only [hfst 1, Units.val_one, Int.cast_one, mul_one]
    apply Prod.ext <;> dsimp <;> ring
  · rw [hx (-1), hx 1]
    simp only [hfst (-1), hneg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_one]
    apply Prod.ext <;> dsimp <;> ring

end TiltedIsing.Impl.Reference.Packet7R1

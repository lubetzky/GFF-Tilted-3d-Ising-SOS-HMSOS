-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import Mathlib.Tactic

/-! # Area cancellation for the outgoing pair on the restored shell -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedProbe_wrongOrientation
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) (k : Fin (irDim c L)) :
    packet7C3RetainedPositionProbe c L T a β y (phiIdx k β.2) = 0 := by
  classical
  unfold packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : phiIdx (irEquiv c L j) (!β.2) ≠ phiIdx k β.2 := by
    intro h
    have hp := (phiIdx_inj.mp h).2
    cases β.2 <;> simp_all
  rw [if_neg (Ne.symm h), mul_zero, mul_zero]

private theorem retainedProbe_coordinate_norm_le
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) (k : Fin (irDim c L)) (p : Bool) :
    ‖packet7C3RetainedPositionProbe c L T a β y (phiIdx k p)‖ ≤ ‖a⁻¹‖ * ((T ^ 2)⁻¹) := by
  by_cases hp : p = β.2
  · rw [hp, retainedProbe_wrongOrientation, norm_zero]
    positivity
  have hp' : p = !β.2 := by
    rcases β with ⟨χ,b⟩
    cases p <;> cases b <;> simp_all
  rw [hp', wardRetainedPositionProbe_apply]
  split_ifs with h h'
  · simp [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg T),
      referenceDensityTorusRawFourierPhase, Complex.norm_exp]
  · simp [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg T),
      referenceDensityTorusRawFourierPhase, Complex.norm_exp]
  · rw [norm_zero]
    positivity

/-- The selected outgoing probe on the two actual retained fields
pays exactly one inverse restored area, with the one outgoing field
division. One of the two exterior orderings vanishes when the input
orientations are opposite. For like orientations both vanish. -/
theorem nativeOutgoingProbe_retainedPair_area_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    T^2 * ‖nativeOutgoingProbe D g w L (j+1)
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i)))‖ ≤
      ‖nativeCarry D j g‖ * (s * P.sqrtDisc) := by
  classical
  intro P c s T a
  let k : Fin (irDim c L) := irEquiv c L (⟨(0,0), hn⟩, w)
  let X (i : Fin 2) := packet7C3RetainedPositionProbe c L T a (β i) (y i)
  let e := phiIdx k false
  let f := phiIdx k true
  have hef : e < f := phiIdx_false_lt_true k
  let F i p := X i (phiIdx k p)
  let C := ‖a⁻¹‖ * (T^2)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hF (i : Fin 2) (p : Bool) : ‖F i p‖ ≤ C :=
    retainedProbe_coordinate_norm_le c L T a (β i) (y i) k p
  have hzero (i : Fin 2) : F i (β i).2 = 0 :=
    retainedProbe_wrongOrientation c L T a (β i) (y i) k
  have hprod (p : Bool) : ‖F 0 p * F 1 (!p)‖ ≤ C^2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hF _ _) (hF _ _) (norm_nonneg _) hC
  have hdet : ‖F 0 false * F 1 true - F 0 true * F 1 false‖ ≤ C^2 := by
    have hz := hzero 0
    cases h : (β 0).2
    · rw [h] at hz
      rw [hz, zero_mul, zero_sub, norm_neg]
      exact hprod true
    · rw [h] at hz
      rw [hz, zero_mul, sub_zero]
      exact hprod false
  have hcoord :
      (basis (irDim c L)).coord {f,e} (ExteriorAlgebra.ιMulti ℂ 2 X) =
        F 0 false * F 1 true - F 0 true * F 1 false := by
    rw [show ({f,e} : Finset _) = {e,f} by simp [Finset.pair_comm],
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact nativeExteriorCoord_pair k (X 0) (X 1)
  have hread (Z : Alg (irDim c L)) :
      nativeOutgoingProbe D g w L (j+1) Z =
        (nativeCarry D j g) * ((L : ℂ)^2 * (-1) * ((basis _).coord {f,e} Z)) := by
    simp only [nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn, nativeCarry,
      LinearMap.smul_apply, smul_eq_mul]
    change (nativeDivisor D g (j+1))⁻¹ *
      (((L : ℂ)^2 * (if f < e then 1 else -1)) * (basis _).coord {f,e} Z) = _
    rw [ite_eq_right (not_lt_of_ge hef.le)]
  change T^2 * ‖nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2 X)‖ ≤ _
  rw [hread, hcoord, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
    norm_pow, Complex.norm_of_nonneg hL.le]
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hT : 0 < T := mul_pos hs hL
  have ha : ‖a⁻¹‖^2 = s^3 * P.sqrtDisc := by
    dsimp only [a]
    rw [inv_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity [P.sqrtDisc_pos])]
  calc
    _ ≤ T^2 * (‖nativeCarry D j g‖ * (L^2 * C^2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdet (sq_nonneg L)) (norm_nonneg _)) (sq_nonneg T)
    _ = _ := by
      have hC₂ : C^2 = (s^3 * P.sqrtDisc) * ((T^2)⁻¹)^2 := by
        dsimp only [C]
        rw [mul_pow, ha]
      rw [hC₂]
      dsimp only [T]
      field_simp [hs.ne', hL.ne']

end TiltedIsing.Impl.Reference.Packet7R1

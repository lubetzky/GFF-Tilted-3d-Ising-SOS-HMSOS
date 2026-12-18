-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshPair
import all TiltedIsing.Impl.Reference.SquareChartKineticHigherJet
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Higher derivatives in the ordinary diagonal quadratic mesh -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A quadratic word of positive derivative order pays one momentum
factor per field derivative on the four corner modes. The slope test
spends one such factor on its mesh denominator. -/
theorem nativePositionQuadraticMeshRead_pairJet_area_norm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (axis : Option (Fin 2)) (β : Fin 2 → Bool × Bool)
    (dirs : Fin 2 → List (Fin 2)) (hOrder : 0 < ordinaryJetOrder dirs) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖(T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a
        (nativePositionQuadraticMeshRead c L w axis) β
        (fun i => (dirs i).map ![(1,0),(0,1)]) y‖ ≤
      Q.sqrtDisc * (if axis.isSome then (Real.pi/T)^(ordinaryJetOrder dirs - 1)
                    else s * (Real.pi/T)^(ordinaryJetOrder dirs)) := by
  intro c s T Q a
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hT : 0 < T := mul_pos hs hL
  let d := fun i => (dirs i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let X := ExteriorAlgebra.ιMulti ℂ 2 (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (d i) (y i))
  let K (n : ℤ × ℤ) := (T : ℂ)^2 * nativeSourceProbe c L n w w X
  let A := Real.pi/T
  let C := (s * Q.sqrtDisc) * A^(ordinaryJetOrder dirs)
  have hK (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ‖K n‖ ≤ C := by
    have hCorners : (n.1 = 0 ∨ n.1 = -1) ∧ (n.2 = 0 ∨ n.2 = -1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> simp
    let p := adaptedMode T n
    let M (i : Fin 2) := nativeOrdinaryJetMultiplier (β i).2 (d i) p
    let χ := decide (w = 1)
    let F := if β 0 = (χ, true) ∧ β 1 = (χ, false) then twoPointFourierPhase p (y 1 - y 0)
      else if β 0 = (χ, false) ∧ β 1 = (χ, true) then -twoPointFourierPhase p (y 0 - y 1) else 0
    have hArea : K n = ((s * Q.sqrtDisc : ℝ) : ℂ) * (M 0 * M 1) * F :=
      nativePositionSourceProbe_pairJet_area D hL n (hMode n hn) w β d y
    have hF : ‖F‖ ≤ 1 := by
      unfold F
      split_ifs <;> simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hM (i : Fin 2) : ‖M i‖ ≤ A^(dirs i).length :=
      norm_corner_multiplier_le T hT n hCorners.1 hCorners.2 (β i).2 (dirs i)
    rw [hArea, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hs.le Q.sqrtDisc_pos.le)]
    calc
      _ ≤ (s * Q.sqrtDisc) * (A^(dirs 0).length * A^(dirs 1).length) :=
        (mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg hs.le Q.sqrtDisc_pos.le)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hF).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul (hM 0) (hM 1) (norm_nonneg _) (pow_nonneg (div_nonneg Real.pi_pos.le hT.le) _))
            (by positivity [Q.sqrtDisc_pos]))
      _ = C := by rw [← pow_add]; simp only [C, ordinaryJetOrder, Fin.sum_univ_two]
  have h00 := hK (0,0) (by simp)
  have h01 := hK (0,-1) (by simp)
  have h10 := hK (-1,0) (by simp)
  have h11 := hK (-1,-1) (by simp)
  have hDiff (u v b d : ℂ) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hb : ‖b‖ ≤ C) (hd : ‖d‖ ≤ C) :
      ‖u - v + b - d‖ ≤ 4*C := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hu, hv, hb, hd, norm_sub_le u v]
  change ‖(T : ℂ)^2 * nativePositionQuadraticMeshRead c L w axis X‖ ≤ _
  cases axis with
  | none =>
    rw [show (T : ℂ)^2 * nativePositionQuadraticMeshRead c L w none X =
        (1/4 : ℂ) * (K (0,0) + K (-1,0) + K (0,-1) + K (-1,-1)) by
      simp only [nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.add_apply,
        smul_eq_mul, K]
      ring]
    have hSum : ‖K (0,0) + K (-1,0) + K (0,-1) + K (-1,-1)‖ ≤ 4*C := by
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      linarith only [h00, h01, h10, h11, norm_add_le (K (0,0)) (K (-1,0))]
    rw [norm_mul]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    norm_num only [norm_div, norm_one, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq (by unfold C; ring)
  | some i =>
    let u := if i = 0 then (-1,0) else (0,-1)
    let v := if i = 0 then (0,-1) else (-1,0)
    rw [show (T : ℂ)^2 * nativePositionQuadraticMeshRead c L w (some i) X =
        ((L : ℂ) / (4 * Real.pi)) * (K (0,0) - K u + K v - K (-1,-1)) by
      by_cases hi : i = 0 <;>
        simp [nativePositionQuadraticMeshRead, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.sub_apply, smul_eq_mul, u, v, hi, K] <;> ring]
    have hSum : ‖K (0,0) - K u + K v - K (-1,-1)‖ ≤ 4*C := by
      by_cases hi : i = 0
      · simpa only [u, v, ite_eq_left hi] using hDiff _ _ _ _ h00 h10 h01 h11
      · simpa only [u, v, ite_eq_right hi] using hDiff _ _ _ _ h00 h01 h10 h11
    rw [norm_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [Option.isSome_some, ite_true]
    refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
    have hpow : ordinaryJetOrder dirs = (ordinaryJetOrder dirs - 1) + 1 := by omega
    unfold C
    nth_rw 1 [hpow]
    rw [pow_succ]
    dsimp [A, T]
    field_simp

end TiltedIsing.Impl.Reference.Packet7R1

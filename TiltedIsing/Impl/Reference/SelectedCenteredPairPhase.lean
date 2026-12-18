-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairArea
import all TiltedIsing.Impl.Reference.SelectedCenteredPairArea
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Signed plane test of a retained pair after removing the free area -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedProbe_scaled_at_mode
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (w : ℤˣ) (n : ℤ × ℤ)
    (hn : n ∈ irModes c L) (β : Bool × Bool) (y : ℝ × ℝ) (p : Bool) :
    let k := irEquiv c L (⟨n,hn⟩,w)
    (T : ℂ)^2 * packet7C3RetainedPositionProbe c L T a β y (phiIdx k p) =
      if decide (w = 1) = β.1 ∧ p = !β.2 then
        (if β.2 then -a⁻¹ else a⁻¹) *
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then y else -y))
      else 0 := by
  intro k
  by_cases hp : p = β.2
  · subst p
    rw [retainedProbe_wrongOrientation, mul_zero]
    rcases β with ⟨χ,b⟩
    cases b <;> simp
  have hp' : p = !β.2 := by
    rcases β with ⟨χ,b⟩
    cases p <;> cases b <;> simp_all
  rw [hp', wardRetainedPositionProbe_apply]
  simp only [k, Equiv.symm_apply_apply, and_true]
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  split_ifs <;> first | exact mul_zero _ | field_simp [hT']

/-- The area-normalized outgoing probe tends to the same oriented
zero-momentum pair on the restored carrier. Opposite retained orders
carry opposite signs, and the outgoing field divisor is paid once. -/
theorem tendsto_nativeOutgoingProbe_retainedPair_signed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let a : ℂ := (Real.sqrt (s^3 * Q.sqrtDisc) : ℂ)⁻¹
    let B := (decide (w = 1),true)
    let W := (decide (w = 1),false)
    Tendsto (fun L : ℝ =>
      ((s*L : ℝ) : ℂ)^2 * nativeOutgoingProbe D g w L (j+1)
        (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
          packet7C3RetainedPositionProbe c L (s*L) a (β i) (y i)))) atTop
      (𝓝 (nativeCarry D j g * ((s * Q.sqrtDisc : ℝ) : ℂ) *
        (if β 0 = B ∧ β 1 = W then 1 else if β 0 = W ∧ β 1 = B then -1 else 0))) := by
  classical
  intro Q c s a B W
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  let O (i : Fin 2) (p : Bool) : ℂ :=
    if decide (w = 1) = (β i).1 ∧ p = !(β i).2 then
      if (β i).2 then -a⁻¹ else a⁻¹ else 0
  let E (L : ℝ) (i : Fin 2) : ℂ :=
    Complex.exp (referenceDensityTorusRawFourierPhase (s*L) (0,0)
      (if (β i).2 then y i else -y i))
  have hE (i : Fin 2) : Tendsto (fun L : ℝ => E L i) atTop (𝓝 1) := by
    have hperiod : Tendsto (fun L : ℝ => s*L) atTop atTop :=
      tendsto_id.const_mul_atTop hs
    let z := if (β i).2 then y i else -y i
    have hcoord (q : ℝ) : Tendsto (fun T : ℝ => 2 * Real.pi / T * q) atTop (𝓝 0) := by
      have hr := (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop (tendsto_id (α := ℝ))
      simpa using hr.mul_const q
    have hm' : Tendsto (fun T : ℝ => adaptedMode T (0,0)) atTop (𝓝 0) :=
      (hcoord _).prodMk_nhds (hcoord _)
    have hm := hm'.comp hperiod
    have hc : Continuous (fun p : ℝ × ℝ => Complex.exp
        (-Complex.I * (momentumPairing p z : ℂ))) := by
      unfold momentumPairing
      fun_prop
    have hp := (hc.tendsto 0).comp hm
    have hmode (T : ℝ) : referenceDensityShellMomentum T (0,0) = adaptedMode T (0,0) := rfl
    simpa [E, z, referenceDensityTorusRawFourierPhase, hmode, momentumPairing,
      Function.comp_def] using hp
  let M : ℂ := -(nativeCarry D j g) * ((s : ℂ)^2)⁻¹
  let C : ℂ := M * (O 0 false * O 1 true - O 0 true * O 1 false)
  have hlim : Tendsto (fun L : ℝ => C * (E L 0 * E L 1)) atTop (𝓝 C) := by
    simpa only [mul_one] using ((hE 0).mul (hE 1)).const_mul C
  have hexact : ∀ᶠ L : ℝ in atTop,
      C * (E L 0 * E L 1) =
        ((s*L : ℝ) : ℂ)^2 * nativeOutgoingProbe D g w L (j+1)
          (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
            packet7C3RetainedPositionProbe c L (s*L) a (β i) (y i))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_zeroMode_mem D] with L hL hn
    let T := s*L
    let k := irEquiv c L (⟨(0,0),hn⟩,w)
    let e := (phiIdx k false)
    let f := (phiIdx k true)
    let X (i : Fin 2) := packet7C3RetainedPositionProbe c L T a (β i) (y i)
    have hcoord :
        (basis (irDim c L)).coord {f,e} (ExteriorAlgebra.ιMulti ℂ 2 X) =
          X 0 e * X 1 f - X 0 f * X 1 e := by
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
      rw [ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true k).le)]
    have hfield (i : Fin 2) (p : Bool) : (T : ℂ)^2 * X i (phiIdx k p) = O i p * E L i := by
      have hv := retainedProbe_scaled_at_mode c L T (mul_pos hs hL) a w (0,0) hn (β i) (y i) p
      dsimp only [O, E]
      rw [ite_mul, zero_mul]
      exact hv
    have hT : (T : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_pos hs hL).ne')
    have he (i : Fin 2) (p : Bool) : X i (phiIdx k p) = (O i p * E L i) / ((T : ℂ)^2) :=
      (eq_div_iff hT).mpr (by rw [mul_comm, hfield])
    change _ = (T : ℂ)^2 * nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2 X)
    rw [hread, hcoord]
    dsimp only [C, M, e, f]
    simp_rw [he]
    dsimp only [T]
    push_cast
    have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
    have hL' := Complex.ofReal_ne_zero.mpr hL.ne'
    field_simp [hs', hL']
  have ha : (a⁻¹)^2 = (s : ℂ)^3 * Q.sqrtDisc := by
    dsimp only [a]
    rw [inv_inv, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity [Q.sqrtDisc_pos])]
    push_cast
    rfl
  have hC : C = nativeCarry D j g * ((s * Q.sqrtDisc : ℝ) : ℂ) *
      (if β 0 = B ∧ β 1 = W then 1 else if β 0 = W ∧ β 1 = B then -1 else 0) := by
    have hs' := Complex.ofReal_ne_zero.mpr hs.ne'
    have hOB (i : Fin 2) : O i false = if β i = B then -a⁻¹ else 0 := by
      rcases h : β i with ⟨χ,b⟩
      by_cases hc : χ = decide (w = 1)
      · subst χ
        cases b <;> simp [O, h, B]
      · have hd := Ne.symm hc
        cases b <;> simp [O, h, B, hc, hd]
    have hOW (i : Fin 2) : O i true = if β i = W then a⁻¹ else 0 := by
      rcases h : β i with ⟨χ,b⟩
      by_cases hc : χ = decide (w = 1)
      · subst χ
        cases b <;> simp [O, h, W]
      · have hd := Ne.symm hc
        cases b <;> simp [O, h, W, hc, hd]
    have hBW : B ≠ W := by simp [B, W]
    have hscale : M * (a⁻¹)^2 = -(nativeCarry D j g * ((s * Q.sqrtDisc : ℝ) : ℂ)) := by
      rw [ha]
      dsimp only [M]
      push_cast
      field_simp [hs']
    simp only [C, hOB, hOW]
    by_cases h₀ : β 0 = B
    · have hn₀ : β 0 ≠ W := h₀.trans_ne hBW
      by_cases h₁ : β 1 = W
      · simpa [h₀, hn₀, h₁, hBW, hBW.symm, ← pow_two] using congrArg Neg.neg hscale
      · simp [h₀, hn₀, h₁, hBW, hBW.symm]
    · by_cases hn₀ : β 0 = W
      · by_cases h₁ : β 1 = B
        · simpa [h₀, hn₀, h₁, hBW, hBW.symm, ← pow_two] using hscale
        · simp [h₀, hn₀, h₁, hBW, hBW.symm]
      · simp [h₀, hn₀]
  simpa only [hC] using hlim.congr' hexact

end TiltedIsing.Impl.Reference.Packet7R1

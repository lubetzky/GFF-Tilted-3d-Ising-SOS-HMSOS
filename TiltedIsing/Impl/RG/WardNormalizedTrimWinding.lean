-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.RG.WardFirstTrimWinding
import TiltedIsing.Impl.RG.WardQuadraticTrimWinding
import all TiltedIsing.Impl.Reference.PositionUniformTrimBranch
import all TiltedIsing.Impl.Reference.SquareChartFirstTrimMasked
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

private noncomputable def wardQuadraticTrim_inputConstant (κ : ℝ) (p : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ)/(κ/2)^(2*p)))

private noncomputable def wardQuadraticTrim_planeConstant (κ : ℝ) (p : ℕ) : ℝ≥0∞ :=
  wardQuadraticTrim_inputConstant κ p + ENNReal.ofReal ((1/2 : ℝ)^p *
    (4 * ((2*p+4).factorial : ℝ)/(κ/2)^(2*p+4) * Real.exp (2*κ)))

private theorem wardQuadraticTrim_scaledWinding_le
    (t r κ κ' : ℝ) [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
    (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ') (k p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤) :
    let A := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor t (.inl 0))
      (nativeSquareQuadraticDisplacement t) k moment
    let B := nativePositionQuadraticTaylorRowP k moment
    ENNReal.ofReal ((r/2)^p) *
      (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A U-B V).variation) ≤
      wardQuadraticTrim_inputConstant κ p *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation) +
      wardQuadraticTrim_planeConstant κ p *
        (ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t))) *
          ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  intro A B
  let s := r/2
  let E := ENNReal.ofReal ((Real.sqrt s)^2 * s^p/s^2)
  let F := ENNReal.ofReal ((Real.sqrt s)^2/s^2)
  let K := wardQuadraticTrim_inputConstant κ p
  let D := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ)/(κ/2)^(2*p+4)*Real.exp (2*κ)))
  let Z := ENNReal.ofReal (s^p)
  let I := ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation
  let P := ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation
  let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t)))
  have ht : 0 < t := Fact.out
  have hWind : ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (r*(t/4)))) = wind := by
    dsimp only [wind]
    rw [show r*(t/4) = (r*t)/4 by ring, Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 by norm_num]
    congr 2
    ring
  have hE : E = Z*F := by
    dsimp only [E, Z, F]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hMul : Z*(E⁻¹*K*F) = K := by
    have hE₀ : E ≠ 0 := (ENNReal.ofReal_pos.mpr (by dsimp only [s]; positivity)).ne'
    rw [show Z*(E⁻¹*K*F) = E*E⁻¹*K by rw [hE]; ac_rfl]
    rw [ENNReal.mul_inv_cancel hE₀ ENNReal.ofReal_ne_top, one_mul]
  have hD : K+Z*D = wardQuadraticTrim_planeConstant κ p := by
    let d := 4 * ((2*p+4).factorial : ℝ)/(κ/2)^(2*p+4)*Real.exp (2*κ)
    change K + ENNReal.ofReal (s^p) * ENNReal.ofReal (r⁻¹^p*d) =
      K + ENNReal.ofReal ((1/2 : ℝ)^p*d)
    rw [← ENNReal.ofReal_mul (pow_nonneg (half_pos hr).le _)]
    congr 2
    rw [← mul_assoc, ← mul_pow, show s*r⁻¹ = 1/2 by dsimp only [s]; field_simp [hr.ne']]
  have h := wardQuadraticTrim_winding_le t r κ κ' hr hκ hκ' k p moment hm hMom U V hStrong
  change (∫⁻ x, referenceUV_torusSteinerWeight (s*t) κ (s • x) ∂(A U-B V).variation) ≤
    (E⁻¹*K*F)*I + (E⁻¹*K*F+D)*(ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (r*(t/4))))*P) at h
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  rw [hWind]
  change Z*((E⁻¹*K*F)*I+(E⁻¹*K*F+D)*(wind*P)) =
    K*I + wardQuadraticTrim_planeConstant κ p*(wind*P)
  rw [mul_add, ← mul_assoc Z (E⁻¹*K*F) I, ← mul_assoc Z (E⁻¹*K*F+D) (wind*P),
    mul_add, hMul, hD]

private noncomputable def wardFirstTrim_inputConstant (κ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2880 / (κ/2)^6 * Real.exp (2*κ))/2)

private noncomputable def wardFirstTrim_planeConstant (κ κ' : ℝ) : ℝ≥0∞ :=
  (wardFirstTrim_inputConstant κ + wardFirstTrim_inputConstant κ) *
    ENNReal.ofReal (Real.exp (2*(κ'-κ)))

private theorem wardFirstTrim_scaledWinding_le
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (t r κ κ' : ℝ)
    [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
    (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂U.variation) < ⊤)
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤)
    (b : Fin f × Fin 2) :
    let G := nativePositionTrimGeometryT t r hr
    let A := nativePositionFirstTaylorRow (G.firstLift pin) (G.firstSigned pin U) b
    let B := nativePositionFirstTaylorRow (referenceUV_reanchor pin) V b
    ENNReal.ofReal (r/2) *
      (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A-B).variation) ≤
      wardFirstTrim_inputConstant κ *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation) +
      wardFirstTrim_planeConstant κ κ' *
        (ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t))) *
          ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  intro G A B
  let δ := κ'-κ
  let C := ENNReal.ofReal (r⁻¹*(2880/(κ/2)^6*Real.exp (2*κ)))
  let Z := ENNReal.ofReal (r/2)
  let I := ∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation
  let P := ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation
  let wind := ENNReal.ofReal (Real.exp (-δ*Real.sqrt (r*t)))
  have ht : 0 < t := Fact.out
  have hRoot : Real.sqrt (r*t) ≤ 2*Real.sqrt (r*t/2) := by
    have hTwo : Real.sqrt 2 ≤ 2 := by
      simpa only [show Real.sqrt 4 = 2 by norm_num] using Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 4)
    calc
      _ = Real.sqrt 2 * Real.sqrt (r*t/2) := by
        rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTwo (Real.sqrt_nonneg _)
  have hWind : ENNReal.ofReal (Real.exp (-2*δ*(Real.sqrt (r*t/2)-1))) ≤
      ENNReal.ofReal (Real.exp (2*δ))*wind := by
    rw [show wind = ENNReal.ofReal (Real.exp (-δ*Real.sqrt (r*t))) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hRoot (sub_pos.mpr hκ').le]
  have hMul : Z*C = wardFirstTrim_inputConstant κ := by
    dsimp only [Z, C, wardFirstTrim_inputConstant]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hr.ne']
  have h := wardFirstTrim_winding_le pin t r κ κ' hr hκ hκ' U V hU hStrong b
  change (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A-B).variation) ≤
    C*I+(C+C)*(ENNReal.ofReal (Real.exp (-2*δ*(Real.sqrt (r*t/2)-1)))*P) at h
  refine (mul_le_mul' le_rfl h).trans ?_
  change Z*(C*I+(C+C)*(ENNReal.ofReal (Real.exp (-2*δ*(Real.sqrt (r*t/2)-1)))*P)) ≤
    wardFirstTrim_inputConstant κ*I + wardFirstTrim_planeConstant κ κ'*(wind*P)
  let tail := ENNReal.ofReal (Real.exp (-2*δ*(Real.sqrt (r*t/2)-1)))
  change Z*(C*I+(C+C)*(tail*P)) ≤ _
  rw [mul_add, ← mul_assoc Z C I, ← mul_assoc Z (C+C) (tail*P), mul_add, hMul]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' hWind le_rfl))).trans_eq
    (by dsimp only [wardFirstTrim_planeConstant, δ]; congr 1; ac_rfl)

/-- All retained Taylor branches obey a common winding estimate after
the extra jet order is paid at the outgoing shell scale. -/
theorem wardTrim_scaledWinding_le (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ {f m : ℕ} [Nonempty (Fin f ⊕ Fin m)]
        (t r : ℝ) [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)] (hr : 0 < r)
        {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs) (b : trim.Branch)
        (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation],
      (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂U.variation) < ⊤ →
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤ →
      let A := trim.measure (nativePositionTrimGeometryT t r hr) U b
      let B := trim.measure nativePositionTrimGeometryP V b
      ∃ p ≤ 2, ordinaryJetOrder (trim.directions b) = ordinaryJetOrder dirs+p ∧
        ENNReal.ofReal ((r/2)^p) *
          (∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*t) κ ((r/2) • x) ∂(A-B).variation) ≤
          C * (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation) +
          C * (ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (r*t))) *
            ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  let K (p : ℕ) := wardQuadraticTrim_inputConstant κ p
  let P (p : ℕ) := wardQuadraticTrim_planeConstant κ p
  let F := wardFirstTrim_inputConstant κ
  let G := wardFirstTrim_planeConstant κ κ'
  let C := max 1 (max (max (K 1) (P 1)) (max (max (K 2) (P 2)) (max F G)))
  have h₁ : K 1 ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ : P 1 ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₃ : K 2 ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h₄ : P 2 ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hF : F ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hG : G ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C, K, P, F, G, wardQuadraticTrim_inputConstant, wardQuadraticTrim_planeConstant,
      wardFirstTrim_inputConstant, wardFirstTrim_planeConstant]
    finiteness
  intro f m hSlots t r _ _ _ hr dirs trim b U V _ _ hU hV A B
  cases trim with
  | keep _ =>
    refine ⟨0, by omega, by simp [NativePositionTrim.directions], ?_⟩
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, A, B, NativePositionTrim.measure]
    exact (lintegral_mono fun x => referencePlanar_scaledTorusSteinerWeight_mono t (r/2) r κ Fact.out
      (half_pos hr) hr (by linarith) hκ.le x).trans
        ((le_mul_of_one_le_left' (le_max_left _ _)).trans le_self_add)
  | quadratic hf hm hOrder =>
    subst f m
    refine ⟨2, le_rfl, ?_, ?_⟩
    · rw [hOrder, zero_add]
      simp [NativePositionTrim.directions, nativeSquareQuadraticDirs, ordinaryJetOrder, Fin.sum_univ_two]
    · exact (wardQuadraticTrim_scaledWinding_le t r κ κ' hr hκ hκ' 1 2
        (fun v => nativePositionQuadraticComponent v b.1 * nativePositionQuadraticComponent v b.2)
        ((quadraticComponent_measurable b.1).mul (quadraticComponent_measurable b.2))
        (fun v => by
          rw [norm_mul, pow_two]
          exact mul_le_mul (quadraticComponent_norm_le v b.1) (quadraticComponent_norm_le v b.2)
            (norm_nonneg _) (norm_nonneg _)) U V hV).trans
        (add_le_add (mul_le_mul' h₃ le_rfl) (mul_le_mul' h₄ le_rfl))
  | slope hf hm hOrder =>
    subst f m
    change Fin 2 at b
    refine ⟨1, by omega, ?_, ?_⟩
    · simp only [NativePositionTrim.directions, ordinaryJetOrder, Fin.sum_univ_two,
        nativeSquareQuadraticSlopeDirs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [List.length_cons, Nat.add_assoc]
    · have hPlaneAnchor : referenceUV_reanchor (.inl 0 : Fin 2 ⊕ Fin 0) =
          (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => fun i => x i - x (.inl 0)) := rfl
      simpa only [pow_one, A, B, NativePositionTrim.measure, nativePositionTrimGeometryT,
        nativePositionTrimGeometryP, nativePositionQuadraticTaylorRowP, hPlaneAnchor] using
        (wardQuadraticTrim_scaledWinding_le t r κ κ' hr hκ hκ' 0 1
          (fun v => nativePositionQuadraticComponent v b) (quadraticComponent_measurable b)
          (fun v => by simpa only [pow_one] using quadraticComponent_norm_le v b) U V hV).trans
          (add_le_add (mul_le_mul' h₁ le_rfl) (mul_le_mul' h₂ le_rfl))
  | quartic hf hm hOrder =>
    subst f m
    refine ⟨1, by omega, ?_, ?_⟩
    · simpa only [NativePositionTrim.directions, hOrder, zero_add] using nativeSquareFirstTrimDirs_order b
    · simpa only [pow_one, A, B, NativePositionTrim.measure, Fin.cast_eq_self,
        nativePositionTrimGeometryP, AddMonoidHom.id_apply] using (wardFirstTrim_scaledWinding_le (.inl 0) t r κ κ'
        hr hκ hκ' U V hU hV b).trans (add_le_add (mul_le_mul' hF le_rfl) (mul_le_mul' hG le_rfl))
  | marked hf hm hOrder =>
    subst f m
    refine ⟨1, by omega, ?_, ?_⟩
    · simpa only [NativePositionTrim.directions, hOrder, zero_add] using nativeSquareFirstTrimDirs_order b
    · simpa only [pow_one, A, B, NativePositionTrim.measure, Fin.cast_eq_self,
        nativePositionTrimGeometryP, AddMonoidHom.id_apply] using (wardFirstTrim_scaledWinding_le (.inr 0) t r κ κ'
        hr hκ hκ' U V hU hV b).trans (add_le_add (mul_le_mul' hF le_rfl) (mul_le_mul' hG le_rfl))

end TiltedIsing.Impl.RG.Weak51.WardMerger

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarShapeRead
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicTest
import Mathlib.Tactic

/-! # Normalized opposite transfers on the selected scalar shape -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The normalized single-mode factors on the vertices multiply to the
ordered periodic displacement test. The identity also holds when the
two marks are on one vertex or occupy the same position. -/
theorem packet8_finiteWindowScalarModeTests (w : Window) (d : SelectedP180ScalarShape) (q : ℤ × ℤ) :
    let s := packet7InitialRadius w.D / 2
    let p := packet7C3WardPeriodicMode w.L q
    let F (l : Fin 2) (x : ℝ × ℝ) :=
      (w.L : ℂ)⁻¹ * Complex.exp (Complex.I *
        (dot (if l = 0 then p else -p) (s⁻¹ • x) : ℂ))
    let G (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
      ∏ k : Fin (d.sources i), F (d.sourceSlots.symm ⟨i,k⟩) (y (.inr k))
    let φ (k : ℝ × ℝ) := if k = p then (w.L : ℂ)^2 else 0
    let τ := packet8PeriodicShellTest s w.L φ
    (∀ i, Measurable (G i)) ∧
    (∀ i y, ‖G i y‖ = ‖(w.L : ℂ)⁻¹‖^(d.sources i)) ∧
    (∀ x, τ x = Complex.exp (Complex.I * (dot p (s⁻¹ • x) : ℂ))) ∧
    (∀ y : ∀ i, Pos (d.fields i) (d.sources i), let x (l : Fin 2) := y (d.sourceSlots l).1 (.inr (d.sourceSlots l).2)
      (∏ i, G i (y i)) = ((w.L : ℂ)^2)⁻¹ * τ (x 0 - x 1)) := by
  classical
  intro s p F G φ τ
  have hL : (w.L : ℂ) ≠ 0 := by exact_mod_cast w.pos.ne'
  have hmode : Function.Injective (packet7C3WardPeriodicMode w.L) := by
    intro a b hab
    let k := 2 * Real.pi / w.L
    have hk : k ≠ 0 := (div_pos (mul_pos (by norm_num) Real.pi_pos) w.pos).ne'
    change (k * (a.1 : ℝ), k * (a.2 : ℝ)) = (k * (b.1 : ℝ), k * (b.2 : ℝ)) at hab
    exact Prod.ext (by exact_mod_cast mul_left_cancel₀ hk (congrArg Prod.fst hab))
      (by exact_mod_cast mul_left_cancel₀ hk (congrArg Prod.snd hab))
  have hτ (x : ℝ × ℝ) : τ x =
      Complex.exp (Complex.I * (dot p (s⁻¹ • x) : ℂ)) := by
    unfold τ packet8PeriodicShellTest
    rw [tsum_eq_single q]
    · have hdot : (p.1 * x.1 + p.2 * x.2) / s = dot p (s⁻¹ • x) := by
        simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
        ring
      change ((w.L : ℂ)^2)⁻¹ * (φ p * Complex.exp (Complex.I * _)) = _
      rw [hdot, show φ p = (w.L : ℂ)^2 by simp [φ], ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hL), one_mul]
    · intro k hk
      have hne : packet7C3WardPeriodicMode w.L k ≠ p := fun h => hk (hmode h)
      simp only [φ, ite_eq_right hne, zero_mul]
  refine ⟨?_, ?_, hτ, ?_⟩
  · intro i
    apply Finset.measurable_prod
    intro k _
    apply Continuous.measurable
    unfold F dot
    fun_prop
  · intro i y
    unfold G
    rw [norm_prod]
    simp only [F, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · intro y x
    let P (v : Σ i, Fin (d.sources i)) := F (d.sourceSlots.symm v) (y v.1 (.inr v.2))
    have hProd : (∏ i, G i (y i)) = ∏ l : Fin 2, F l (x l) := by
      rw [← Fintype.prod_sigma']
      simpa only [P, Equiv.symm_apply_apply] using (d.sourceSlots.prod_comp P).symm
    rw [hProd, Fin.prod_univ_two, hτ]
    simp only [F, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have he (x₀ x₁ : ℝ × ℝ) :
        dot p (s⁻¹ • x₀) + dot (-p) (s⁻¹ • x₁) = dot p (s⁻¹ • (x₀ - x₁)) := by
      simp only [dot, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      ring
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, he, pow_two, mul_inv]

/-- The scalar read of a fixed compatible shape, tested by opposite
normalized Fourier modes, is its signed placed-history sum at that
transfer. The test at zero displacement is one. -/
theorem packet8_finiteWindowScalarModeShape_read_eq_placed
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Fin 2 → Fin 3) (q : ℤ × ℤ) :
    let c := packet7InitialRadius w.D
    let s := c/2
    let T := s*w.L
    let p := packet7C3WardPeriodicMode w.L q
    let F (l : Fin 2) (x : ℝ × ℝ) :=
      (w.L : ℂ)⁻¹ * Complex.exp (Complex.I * (dot (if l = 0 then p else -p) (s⁻¹ • x) : ℂ))
    let G (i : Fin (d.r+1)) (y : Pos (d.fields i) (d.sources i)) :=
      ∏ k : Fin (d.sources i), F (d.sourceSlots.symm ⟨i,k⟩) (y (.inr k))
    let A := selectedPlaneOccurrenceFamily d
    let V := selectedPlaneVertexInput d U col
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let W i (y : Pos (d.fields i) (d.sources i)) :=
      ExteriorAlgebra.ιMulti ℂ (d.fields i) (fun l =>
        nativeOrdinaryOccurrenceJet c w.L T a (d.legs i l).1
          ((selectedPlaneDirections (d.legs i l)).map E) (y (.inl l)))
    let Q i := ∑ u : Finset (Fin (4*irDim c w.L)),
      (∫ᵛ y, G i y * (basis _).coord u (W i y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T (V i)]) • basis _ u
    (∀ i, IsFiniteMeasure (V i).variation) →
    selectedPlaneOccurrenceFactor d * scalarPart (phiEmbed
      (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (Q i))))) =
      ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        (s : ℂ)^2 * ∫ᵛ x, Complex.exp (Complex.I * (dot p (s⁻¹ • (x (.inr 0) - x (.inr 1))) : ℂ))
          ∂[ContinuousLinearMap.mul ℝ ℂ; selectedP180FiniteWindowOccurrenceTerm w g j U ⟨col,d,H⟩] := by
  classical
  intro c s T p F G A V a C E W Q hV
  let φ (k : ℝ × ℝ) := if k = p then (w.L : ℂ)^2 else 0
  obtain ⟨hG,hB,hMode,hProd⟩ := packet8_finiteWindowScalarModeTests w d q
  have hτ : Measurable (packet8PeriodicShellTest s w.L φ) ∧
      ∀ x, ‖packet8PeriodicShellTest s w.L φ x‖ ≤ 1 := by
    have he : packet8PeriodicShellTest s w.L φ =
        fun x => Complex.exp (Complex.I * (dot p (s⁻¹ • x) : ℂ)) := funext hMode
    rw [he]
    refine ⟨Continuous.measurable (by unfold dot; fun_prop), fun x => ?_⟩
    rw [Complex.norm_exp_I_mul_ofReal]
  have h := packet8_finiteWindowScalarShape_read_eq_placed w g j d U col G hG
    (fun i => ‖(w.L : ℂ)⁻¹‖^(d.sources i)) (fun i y => (hB i y).le)
    φ 1 hV hτ hProd
  refine h.trans (Finset.sum_congr rfl fun H _ => congrArg ((s : ℂ)^2 * ·) ?_)
  exact VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => hMode _ )

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

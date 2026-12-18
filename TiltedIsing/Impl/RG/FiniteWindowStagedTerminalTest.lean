-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalCumulant
import TiltedIsing.Impl.RG.FiniteWindowStagedRootPlacement
import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalUnary
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple

/-! # The terminal scalar order on the staged term presentations -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

/-- The normalized multilinear connected coefficient of the terminal
covariance, evaluated at exterior degree zero. -/
noncomputable def stagedTerminalCumulantTest (w : Window) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => PreparedCoords w) ℂ :=
  ((n.factorial : ℂ)⁻¹) •
    ((scalarPart.comp phiEmbed.toLinearMap).compMultilinearMap
      ((firstSourceCumulantMultilinear (V := Fin n)
        (externalCovarianceFunctional (Matrix.diagonal (low w (jointStop w))))).compLinearMap
        (fun _ => splitAlg.toLinearMap.comp (substitute.toLinearMap.comp (stagedShellLin w)))))

theorem stagedTerminalCumulantTest_apply (w : Window) (n : ℕ) (Z : Fin n → PreparedCoords w) :
    stagedTerminalCumulantTest w n Z = ((n.factorial : ℂ)⁻¹) *
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (low w (jointStop w)))
        (fun i => splitAlg (substitute (packet9ShellOfCoordinates (Z i)))))) := by
  simp only [stagedTerminalCumulantTest, MultilinearMap.smul_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, smul_eq_mul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, stagedShellLin_apply, firstSourceCumulantMultilinear_gaussian]

theorem stagedTerminalCumulantTest_diag (w : Window) (n : ℕ) (X : PreparedCoords w) :
    stagedTerminalCumulantTest w n (fun _ => X) =
      scalarPart (stepLogCoefficient (low w (jointStop w)) (substitute (packet9ShellOfCoordinates X)) n) := by
  simp only [stagedTerminalCumulantTest_apply, stepLogCoefficient_eq_cumulant, map_smul,
    smul_eq_mul]

/-- Integrating the fixed-position estimate over the independent input
kernels retains the connected-order factorial and each kernel variation. -/
theorem stagedTerminalCumulantTest_terms_le
    (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) {r : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (H : ℝ)
    (hH : 16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H) :
    ‖stagedTerminalCumulantTest w (r+1) (fun i => (tt i).value)‖ₑ ≤
      ∏ i, (tt i).mass H (jointStop w) := by
  classical
  let j := jointStop w
  let R := stagedScale j
  let M := stagedTerminalCumulantTest w (r+1)
  let μ (i : Fin (r+1)) := (tt i).kernel
  letI (i : Fin (r+1)) : IsFiniteMeasure (μ i).variation := (tt i).finite_variation
  letI : IsFiniteMeasure (referenceUV_coefficientProduct μ).variation :=
    referenceUV_coefficientProduct_finite μ
  let U := Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))
  let b := Pi.basisFun ℂ U
  let v (i : Fin (r+1)) (y : Pos (tt i).f 0) : PreparedCoords w :=
    fun S => (basis _).coord S (stagedWedge w (tt i).β (tt i).rdirs (y ∘ Sum.inl))
  have hInt (i : Fin (r+1)) (u : U) : (μ i).Integrable (fun y => b.coord u (v i y)) := by
    obtain ⟨h, c, hc⟩ := stagedWedge_coord_measurable_bounded w (tt i).β (tt i).rdirs u
    simp only [b, Pi.basisFun_repr]
    exact Integrable.of_bound h.aestronglyMeasurable c (Filter.Eventually.of_forall hc)
  let F (y : ∀ i, Pos (tt i).f 0) := M (fun i => v i (y i))
  let a (i : Fin (r+1)) : PreparedCoords w := fun u =>
      ∫ᵛ y, v i y u ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]
  have hSum (i : Fin (r+1)) :
      (∑ u, (∫ᵛ y, v i y u ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b u) = a i := by
    simpa [b, a, Pi.basisFun_repr] using b.sum_repr (a i)
  have hPair := referenceUV_coefficientProduct_pair_multilinear μ b M v hInt
  simp only [b, Pi.basisFun_repr] at hPair
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]) =
    M (fun i => ∑ u, (∫ᵛ y, v i y u ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b u) at hPair
  simp only [hSum] at hPair
  have hVal : (fun i => (tt i).value) = fun i => (tt i).coeff • a i := rfl
  have hShell (i : Fin (r+1)) (y : Pos (tt i).f 0) :
      packet9ShellOfCoordinates (v i y) = stagedWedge w (tt i).β (tt i).rdirs (y ∘ Sum.inl) := by
    apply (basis _).repr.injective
    apply Finsupp.ext
    intro u
    exact stagedShell_coord w (v i y) u
  let weight (i : Fin (r+1)) := (H * Real.sqrt R)^(tt i).f * R^ordinaryJetOrder (tt i).dirs
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 16 * Real.sqrt (max 1 (169 / (4 * Real.pi)))).trans hH
  have hR : 0 < R := stagedScale_pos _
  have hW (i : Fin (r+1)) : 0 ≤ weight i := by unfold weight; positivity
  have hFBound (y : ∀ i, Pos (tt i).f 0) : ‖F y‖ₑ ≤ ∏ i, ENNReal.ofReal (weight i) := by
    by_cases hr : 0 < r
    ·
      unfold F M
      rw [stagedTerminalCumulantTest_apply]
      simp only [hShell]
      rw [stagedWedge_scalarCumulant_eq_emptyPlacement, enorm_mul, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hW i)]
      refine (mul_le_mul' le_rfl (stagedTerminalCumulant_enorm_le w hSize hr tt y H hH)).trans ?_
      rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hFac : (↑(r-1).factorial : ℝ) ≤ (r+1).factorial := by
        exact_mod_cast Nat.factorial_le (by omega : r-1 ≤ r+1)
      have h : ((r+1).factorial : ℝ)⁻¹ * (r-1).factorial ≤ 1 := by
        rw [← div_eq_inv_mul]
        exact (div_le_one (by positivity)).2 hFac
      have hWeight : ∏ i, weight i = (H * Real.sqrt R)^(∑ i, (tt i).f) *
          R^(∑ i, ordinaryJetOrder (tt i).dirs) := by
        simp only [weight, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hWeight, ← mul_assoc, ← mul_assoc]
      calc
        _ = (((r+1).factorial : ℝ)⁻¹ * (r-1).factorial) *
            ((H * Real.sqrt R)^(∑ i, (tt i).f) * R^(∑ i, ordinaryJetOrder (tt i).dirs)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) h
    · obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr
      unfold F M
      rw [show (fun i : Fin (0+1) => v i (y i)) = (fun _ => v 0 (y 0)) from
        funext fun i => congrArg (fun i => v i (y i)) ((Fin.fin_one_eq_zero i)),
        stagedTerminalCumulantTest_diag, stepLogCoefficient_one', hShell]
      change _ ≤ ∏ i : Fin 1, ENNReal.ofReal (weight i)
      rw [Fin.prod_univ_one]
      exact stagedTerminalWick_word_le w hSize (tt 0) (y 0 ∘ Sum.inl) H hH
  let P := referenceUV_coefficientProduct μ
  have hPrice := VectorMeasure.enorm_integral_le_of_enorm_le_const (μ := P)
    (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hFBound)
  simp only [ContinuousLinearMap.opENorm_mul, mul_one] at hPrice
  have hVariation : P.variation Set.univ ≤ ∏ i, (μ i).variation Set.univ := by
    exact (referenceUV_coefficientProduct_variation_le μ Set.univ).trans_eq (Measure.pi_univ _)
  have hCoeff : ‖∏ i, (tt i).coeff‖ₑ = ∏ i, ‖(tt i).coeff‖ₑ := by
    simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [hVal, MultilinearMap.map_smul_univ, smul_eq_mul, ← hPair, enorm_mul, hCoeff]
  refine (mul_le_mul' le_rfl (hPrice.trans (mul_le_mul' le_rfl hVariation))).trans_eq ?_
  simp only [StagedTerm.mass, weight, μ, Finset.prod_mul_distrib]
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

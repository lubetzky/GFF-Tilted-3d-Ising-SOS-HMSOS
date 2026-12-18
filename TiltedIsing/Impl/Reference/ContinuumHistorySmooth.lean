-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumHistoryDisplacement
import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDerivatives
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Smooth signed densities in the absorbed continuum shell -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The full signed history is smooth in smooth position covariances.
The forest integral has fixed interpolation coefficients, so the finite
determinant expansion gives a polynomial for differentiation. The
history still uses the original residual determinant for its mass bound
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem contDiff_referenceUV_markedDensity
    {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ} {m : WithTop ℕ∞}
    (A : GaussianOccurrenceFamily V (q + q + n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2 * d))) (C : X → Matrix (Fin q) (Fin q) ℂ)
    (hC : ∀ i l, ContDiff ℝ m (fun x => C x i l))
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) :
    ContDiff ℝ m (fun x => referenceUV_markedDensity A id id e (C x) u S H) := by
  classical
  let I := Fin (q - S.toList.length)
  let b := contractionResidualBlack H
  let w := contractionResidualWhite H
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let T (t : S → ℝ) (i l : I) := wickResidualMatrix S A.blackVertex A.whiteVertex
    (fun _ _ => 1) t H i l
  have hT (i l : I) : Continuous (fun t => T t i l) := by
    simp only [T, wickResidualMatrix, mul_one]
    exact Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
        (continuous_forestEdgeParameters _ _ S))
  let Q (σ : Equiv.Perm I) (t : S → ℝ) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, T t (σ i) i
  let R (σ : Equiv.Perm I) (x : X) := ∏ i, C x (b (σ i)) (w i)
  have hQ (σ : Equiv.Perm I) : Continuous (Q σ) :=
    continuous_const.mul (continuous_finsetProd _ fun i _ => hT (σ i) i)
  have hR (σ : Equiv.Perm I) : ContDiff ℝ m (R σ) :=
    contDiff_prod (fun i _ => hC (b (σ i)) (w i))
  have hdet (x : X) (t : S → ℝ) :
      (wickResidualMatrix S A.blackVertex A.whiteVertex (C x) t H).det = ∑ σ, Q σ t * R σ x := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    have hentry (i : I) : wickResidualMatrix S A.blackVertex A.whiteVertex (C x) t H (σ i) i =
        T t (σ i) i * C x (b (σ i)) (w i) := by simp [T, wickResidualMatrix, b, w]
    simp_rw [hentry, Finset.prod_mul_distrib]
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((∏ i, T t (σ i) i) * R σ x) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, T t (σ i) i) * R σ x
    exact (mul_assoc _ _ _).symm
  have hI (x : X) :
      (∫ t in cube, (wickResidualMatrix S A.blackVertex A.whiteVertex (C x) t H).det) =
        ∑ σ, (∫ t in cube, Q σ t) * R σ x := by
    simp_rw [hdet]
    rw [integral_finsetSum]
    · simp only [integral_mul_const]
    · intro σ _
      exact ((hQ σ).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  simp only [cube] at hI
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul, hI]
  refine ((contDiff_const.mul ?_).mul (ContDiff.sum fun σ _ =>
    contDiff_const.mul (hR σ))).mul contDiff_const
  rw [show (fun x => contractionCovarianceProduct (C x) H) =
      fun x => ∏ i, C x (jetKernelOneStepHistoryBlackEmbedding H i)
        (jetKernelOneStepHistoryWhiteEmbedding H i) by
    funext x; exact jetKernelOneStep_history_covariance_prod (C x) H]
  exact contDiff_prod (fun _ _ => hC _ _)

private theorem contDiff_one_shellInverseFourierInterpolation
    {f : ℝ × ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ContDiff ℝ 1 (shellInverseFourierInterpolation f) := by
  let G := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
    momentumPairingCLM.toLinearMap₁₂ f
  have hG : ContDiff ℝ 1 G := by
    apply VectorFourier.contDiff_fourierIntegral momentumPairingCLM
    intro n _
    exact ((continuous_norm.pow n).mul hf.norm).integrable_of_hasCompactSupport (hc.norm.mul_left)
  have heq : shellInverseFourierInterpolation f =
      fun y => ((2 * Real.pi) ^ 2)⁻¹ • G ((-1 / (2 * Real.pi) : ℝ) • y) := by
    funext y
    rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
    congr 2
    ext <;> simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (hG.comp (contDiff_id.const_smul _)).const_smul _

/-- A black-minus-white displacement of any prescribed smooth positions
is a smooth entry of the same absorbed planar covariance. The chirality
test is fixed throughout the differentiation (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem contDiff_one_absorbedPlanarShellCovariance
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) (j : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    {q : ℕ} (χ ψ : Fin q → ℤˣ) (b w : Fin q → X → ℝ × ℝ)
    (hb : ∀ i, ContDiff ℝ 1 (b i)) (hw : ∀ i, ContDiff ℝ 1 (w i)) (i l : Fin q) :
    ContDiff ℝ 1 (fun x => absorbedPlanarShellCovariance P c j z
      (fun k => (χ k, b k x)) (fun k => (ψ k, w k x)) i l) := by
  simp only [absorbedPlanarShellCovariance, Matrix.of_apply, absorbedPlanarShellEntry]
  split_ifs
  · exact ((contDiff_one_shellInverseFourierInterpolation
        (P.contDiff_shellMultiplier c hc j hz (χ i)).continuous
        (P.hasCompactSupport_shellMultiplier c hc j z (χ i))).comp ((hb i).sub (hw l))).neg
  · exact contDiff_const

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellHistoryBound
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellResidualGram
import Mathlib.Tactic

/-! # Weighted variation bound for the full spatial BBF sum -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Once a placement is read as a marked tree coefficient, the
residual Gram bound and integration of the compatible histories pay
exactly one weighted Haar line mass per tree edge. -/
theorem referenceUV_torusShellBBF_integral_le
    {n m d t : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J] [Nonempty J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (κ : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (B W : Fin m → Σ i, I i) (χ ψ : Fin m → Bool)
    (A : GaussianOccurrenceFamily (Fin (n+1)) (m+m+t))
    (hB : A.blackVertex = fun j => (B j).1) (hW : A.whiteVertex = fun j => (W j).1)
    (E : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (keep : J → Σ i, I i) (μ : ∀ i, Measure (I i → ℝ × ℝ))
    [∀ i, IsFiniteMeasure (μ i)] (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω κ z ∂volume) ≤ η) :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    let C := fun c => referenceUV_torusOccurrenceCovariance L hL M (h-1) 1 χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList
        A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
          ((volume : Measure G) Set.univ * η^n)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-n) *
            ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E)‖) := by
  classical
  intro G R C
  let X := (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)
  let ν := (Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)
  let g := fun (c : X) => referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2)
  let AΓ := fun (k : ℕ) => (1000 * (2 : ℝ)^h)^(m-k) *
    ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t E)‖
  have hn (k : ℕ) : 0 ≤ AΓ k := by unfold AΓ; positivity
  have hR (i : Fin (n+1)) : Measurable (fun c : X => R c i) :=
    (referenceUV_restoreLift_measurable L).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hg : Measurable g := (referenceUV_torusSteinerWeight_measurable L κ).comp
    (Measurable.of_eval fun j => (measurable_pi_apply (keep j).2).comp (hR (keep j).1))
  have hC (i j : Fin m) : Measurable (fun c : X => C c i j) := by
    unfold C referenceUV_torusOccurrenceCovariance
    simp only [Matrix.of_apply]
    split
    · have hs : h - 1 + 1 = h := by omega
      simp only [referenceUV_spatialBand, Finset.sum_range_one, Nat.cast_zero, add_zero, hs]
      have hk : Continuous (referenceDensityFiniteTorusShellKernel L hL M h (χ i)) := by
        unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
        fun_prop
      exact (hk.measurable.comp (((measurable_pi_apply (B i).2).comp (hR (B i).1)).sub
        ((measurable_pi_apply (W j).2).comp (hR (W j).1)))).neg
    · exact measurable_const
  let Q (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
      (c : X) := g c * ‖contractionCovarianceProduct (C c) H‖ₑ
  have hQ (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
      Measurable (Q S H) := by
    unfold Q
    simp_rw [jetKernelOneStep_history_covariance_prod]
    exact hg.mul ((Finset.measurable_prod _ fun k _ => hC _ _).enorm)
  have hdom (c : X) : g c * ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ₑ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        Q S H c * ENNReal.ofReal (AΓ S.toList.length) := by
    have hp := referenceUV_torusShellMarkedCoefficient_le L hL hL₁ M h hh χ ψ
      (fun j => R c (B j).1 (B j).2) (fun j => R c (W j).1 (W j).2) A E u
    change ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ ≤ _ at hp
    have hnon (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
        0 ≤ ‖contractionCovarianceProduct (C c) H‖ * AΓ S.toList.length :=
      mul_nonneg (norm_nonneg _) (hn _)
    have hZ : ‖gaussianMarkedTreeCoefficient A id id E (C c) u‖ ≤
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          ‖contractionCovarianceProduct (C c) H‖ * AΓ S.toList.length := by
      simpa only [mul_assoc, AΓ] using hp
    have he := ENNReal.ofReal_le_ofReal hZ
    rw [ofReal_norm, ENNReal.ofReal_sum_of_nonneg
      (fun S _ => Finset.sum_nonneg fun H _ => hnon S H)] at he
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun H _ => hnon _ H),
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm] at he
    calc
      _ ≤ g c * ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex, ‖contractionCovarianceProduct (C c) H‖ₑ *
            ENNReal.ofReal (AΓ S.toList.length) := mul_le_mul' le_rfl he
      _ = _ := by simp only [Finset.mul_sum, Q, mul_assoc]
  let P (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
      (c : X) := Q S H c * ENNReal.ofReal (AΓ S.toList.length)
  let hP (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length) :
      Measurable (P S H) := (hQ S H).mul measurable_const
  let Wt (S : Finset (ForestPair (Fin (n+1)))) (c : X) :=
    ∑ H ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex, P S H c
  have hWt (S : Finset (ForestPair (Fin (n+1)))) : Measurable (Wt S) :=
    Finset.measurable_sum _ (fun H _ => hP S H)
  refine (lintegral_mono hdom).trans ?_
  change (∫⁻ c, ∑ S ∈ wickSpanningTrees, Wt S c ∂ν) ≤ _
  rw [lintegral_finsetSum _ (fun S _ => hWt S)]
  refine Finset.sum_le_sum fun S hS => ?_
  unfold Wt
  rw [lintegral_finsetSum _ (fun H _ => hP S H)]
  refine Finset.sum_le_sum fun H hH => ?_
  have hc : S.toList.length = n := by
    have hs := wickSpanningTrees_card hS
    simpa using hs
  unfold P
  rw [lintegral_mul_const _ (hQ S H)]
  refine mul_le_mul' ?_ (le_of_eq (congrArg (ENNReal.ofReal ∘ AΓ) hc))
  have hH' : H ∈ compatibleContractionHistories S.toList (fun j => (B j).1) (fun j => (W j).1) := by
    rwa [← hB, ← hW]
  let H' : JetKernelOneStepCompatibleHistories S.toList (fun j => (B j).1) (fun j => (W j).1) :=
    ⟨H,hH'⟩
  apply (referenceUV_torusShellHistory_integral_le L hL M h hM κ hκ root S hS B W χ ψ H' keep μ).trans
  have hm : (∏ k : Fin S.toList.length, ∫⁻ z, referenceUV_torusShellEdgeMass L hL M h
      (χ (jetKernelOneStepHistoryBlackEmbedding H k)) κ z ∂volume) ≤ η^n := by
    refine (Finset.prod_le_prod' fun _ _ => hη _).trans_eq ?_
    simp [hc]
  gcongr

end TiltedIsing.Impl.RG

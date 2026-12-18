-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Signed covariance decomposition for the Appendix C.3 UV step -/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Subtracting two integrated bands on the same upper carrier gives exactly
the newly integrated Appendix C.3 shell multiplier. -/
theorem nativeUVC3BandMultiplier_step (L : ℝ) (h M : ℤ) (ω : Bool) (n : ℤ × ℤ) :
    nativeUVC3BandMultiplier L (h-1) M ω n - nativeUVC3BandMultiplier L h M ω n =
      nativeUVC3ShellPropagator h ω (referenceDensityShellMomentum L n) := by
  unfold nativeUVC3BandMultiplier
  rw [← sub_div]
  change _ = (nativeUVC3ShellCutoff L h n : ℂ) / _
  unfold nativeUVC3ShellCutoff
  push_cast
  congr 1
  ring

/-- The same subtraction at the signed spatial kernel, before integration
against any field or source test. -/
theorem nativeUVC3SpatialBand_step (L : ℝ) (hL : 0 < L) (h : ℤ)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3SpatialBand L hL (h-1) M ω x =
      nativeUVC3SpatialBand L hL h M ω x + nativeUVC3FiniteShellKernel L hL M h ω x := by
  classical
  have hdiff : nativeUVC3SpatialBand L hL (h-1) M ω x -
      nativeUVC3SpatialBand L hL h M ω x = nativeUVC3FiniteShellKernel L hL M h ω x := by
    unfold nativeUVC3SpatialBand nativeUVC3FiniteShellKernel nativeUVC3ShellActive
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← sub_mul, nativeUVC3BandMultiplier_step]
    by_cases hn : nativeUVC3ShellCutoff L h n.1 ≠ 0
    · rw [ite_eq_left hn]
    · have hz : nativeUVC3ShellPropagator h ω (referenceDensityShellMomentum L n.1) = 0 := by
        change (nativeUVC3ShellCutoff L h n.1 : ℂ) / _ = 0
        simp [not_ne_iff.mp hn]
      simp [hn, hz]
  rw [← hdiff]
  abel

/-- One newly integrated C.3 shell in the signed occurrence coordinates. -/
@[expose] noncomputable def nativeUVC3ShellOccurrenceCovariance {q : ℕ}
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    if χ i = χ' j then -nativeUVC3FiniteShellKernel L hL M h (χ i) (x i - y j) else 0

/-- The C.3 covariance gain has the same source labels and orientation on
every pinned contraction. -/
theorem nativeUVC3OccurrenceCovariance_step {q : ℕ}
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    nativeUVC3OccurrenceCovariance L hL (h-1) M χ χ' x y =
      nativeUVC3ShellOccurrenceCovariance L hL h M χ χ' x y +
        nativeUVC3OccurrenceCovariance L hL h M χ χ' x y := by
  ext i j
  simp only [nativeUVC3OccurrenceCovariance, nativeUVC3ShellOccurrenceCovariance,
    Matrix.of_apply, Matrix.add_apply]
  split_ifs
  · rw [nativeUVC3SpatialBand_step, neg_add_rev]
  · rw [zero_add]

/-- Integrating the C.3 shell independently before taking the coefficient
keeps the same ordered labels, Wick signs, and anchored pushforward. -/
theorem nativeUVC3OrderedCoefficient_step {r f m : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (h : ℤ) (M : ℕ) (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin m) :
    nativeUVC3OrderedCoefficient (r := r) L hL v (h-1) M χ α j =
      (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) •
        ∑ i ∈ Finset.univ.filter
            (fun s : {s // s ∈ referenceUV_bareSelections r m f} =>
              referenceUV_bareRetainedWord χ s = α),
          let a := referenceUV_bareSelectedCoefficient L v χ i j
          let F x :=
            let C := nativeUVC3ShellOccurrenceCovariance L hL h M a.blackChirality a.whiteChirality
              (a.blackPosition x) (a.whitePosition x)
            let D := nativeUVC3OccurrenceCovariance L hL h M a.blackChirality a.whiteChirality
              (a.blackPosition x) (a.whitePosition x)
            (monomialBasis a.probeSize).coord a.monomial
              (gaussianCovarianceJointCumulant (firstStepGaussianAdditionDirectSumCovariance C D)
                (fun i => ExteriorAlgebra.map
                  (firstStepGaussianAdditionExternalFieldMap a.contractedPairs a.probeSize)
                  (a.occurrences.insertion
                    (gaussianPhysicalSourceVectors id id (a.retainedProbes x)) i)))
          (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
            (referenceUV_reanchor j ∘ a.positions) := by
  classical
  simp only [nativeUVC3OrderedCoefficient, nativeUVC3OccurrenceCovariance_step,
    referenceUV_gaussianCumulant_split]

/-- Opposite chiralities occupy orthogonal copies of the same
finite-mode Gram space. The black–white sign is included in the
white vector. -/
theorem nativeUVC3ShellOccurrence_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let ρ := infraredDiscreteMomentumMeasure (nativeUVC3ShellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 ρ)
    let R := Real.sqrt (1000 * (2 : ℝ)^j)
    ∃ U V : Fin m → H,
      nativeUVC3ShellOccurrenceCovariance L hL j M χ ψ x y =
        Matrix.of (fun i k => ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ R) ∧ (∀ i, ‖V i‖ ≤ R) := by
  classical
  intro ρ H R
  choose A B hpair hA hB using nativeUVC3FiniteShell_gram L hL hL₁ M j hj
  let U : Fin m → H := fun i => PiLp.single 2 (χ i) (A (χ i) (x i))
  let V : Fin m → H := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (y i))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R^2 = 1000 * (2 : ℝ)^j := Real.sq_sqrt (by positivity)
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i k
    have hp (ω) : nativeUVC3FiniteShellKernel L hL M j ω (x i-y k) =
        ⟪A ω (x i), B ω (y k)⟫_ℂ := hpair ω _ _
    simp only [nativeUVC3ShellOccurrenceCovariance, Matrix.of_apply, hp]
    rw [PiLp.inner_apply (f := fun _ : Bool => Lp ℂ 2 ρ) (U i) (V k)]
    cases hc : χ i <;> cases hd : ψ k <;>
      simp [U, V, hc, hd, PiLp.single_apply, Fintype.sum_bool]
  · intro i
    have hu : ‖U i‖ = ‖A (χ i) (x i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (χ i) _
    rw [hu]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hA (χ i) (x i)
  · intro i
    have hv : ‖V i‖ = ‖-B (ψ i) (y i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (ψ i) _
    rw [hv, norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hB (ψ i) (y i)

/-- The integrated residual determinant of an actual spatial shell
history pays one shell Gram factor for each uncontracted pair.
The bound is uniform on the full position carrier, including collisions. -/
theorem nativeUVC3ShellResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := nativeUVC3ShellOccurrenceCovariance L hL j M χ ψ x y
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
      (1000 * (2 : ℝ)^j)^(m-S.toList.length) := by
  intro C
  obtain ⟨u, v, hC, hu, hv⟩ := nativeUVC3ShellOccurrence_gram L hL hL₁ M j hj χ ψ x y
  change C = _ at hC
  rw [hC]
  let R := Real.sqrt (1000 * (2 : ℝ)^j)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R*R = 1000 * (2 : ℝ)^j := Real.mul_self_sqrt (by positivity)
  have h1 := firstTreeResidualIntegral_le S b w u v H
  refine h1.trans ?_
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _ : Fin (m - S.toList.length), R) *
        (∏ _ : Fin (m - S.toList.length), R) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp [← mul_pow, hsq]

/-- The signed BBF coefficient is bounded by its exact tree-line
covariances and a Gram factor for each pair in the residual determinant.
The surviving wedge coefficient is kept in the bound. -/
theorem nativeUVC3ShellMarkedCoefficient_le
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (a : GaussianOccurrenceFamily V (m+m+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := nativeUVC3ShellOccurrenceCovariance L hL j M χ ψ x y
    ‖gaussianMarkedTreeCoefficient a id id e C u‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.blackVertex a.whiteVertex,
        (‖contractionCovarianceProduct C H‖ * (1000 * (2 : ℝ)^j)^(m-S.toList.length)) *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  classical
  intro C
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold gaussianMarkedTreeCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  have hH : ‖(contractionHistorySign H : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign H)
  simp only [Matrix.submatrix_id_id, map_smul, norm_smul, norm_mul, hwick, hH, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (nativeUVC3ShellResidualIntegral_le L hL hL₁ M j hj χ ψ x y S a.blackVertex a.whiteVertex H)
    (norm_nonneg _)

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesForestComparison
public import TiltedIsing.Impl.RG.TorusFirstStepImageGramBudget
import TiltedIsing.Impl.RG.ForestFormulaTensor
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.Tactic

/-! # Signed and absolute image sums for a BBF forest amplitude -/

public section
open MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The recursive BBF covariance product uses the original selected
row and column occurrences, in the order of the contraction history. -/
theorem torusFirstStep_contractionCovarianceProduct_eq_selectedLines {q r : ℕ}
    (C : Matrix (Fin q) (Fin q) ℂ) (h : ContractionHistory q r) :
    contractionCovarianceProduct C h =
      ∏ i : Fin r, C
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i)) := by
  induction r generalizing q with
  | zero =>
    simp [contractionCovarianceProduct]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨a, b, h⟩
      rw [contractionCovarianceProduct, ih, Fin.prod_univ_succ]
      simp [contractionHistoryBlack, contractionHistoryWhite, Matrix.submatrix_apply,
        List.get_eq_getElem, Fin.cast, Fin.succ]

/-- Exact signed expansion and absolute image bound for one actual
BBF amplitude. The tree lines carry the lift variables. The residual
factor is the full forest-interpolated determinant integral, whose
cube has volume one (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_bbfAmplitude_imageBudget_of_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ)
    (u v : Fin q → H) (hgram : ∀ i j, C i j = ⟪u i, v j⟫_ℂ)
    (S : Finset (ForestPair (Fin s))) (h : ContractionHistory q S.toList.length)
    {I : Fin S.toList.length → Type*}
    (line : (i : Fin S.toList.length) → I i → ℂ)
    (weight : (i : Fin S.toList.length) → I i → ℝ)
    (hw : ∀ i z, 0 ≤ weight i z)
    (hs : ∀ i, Summable (fun z => ‖line i z‖))
    (hws : ∀ i, Summable (fun z => weight i z * ‖line i z‖))
    (hline : ∀ i, HasSum (line i)
      (C ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i)))) :
    let resid := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C t h).det
    let output := (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    let signed (p : (i : Fin S.toList.length) → I i) :=
      a.wickSign * (contractionHistorySign h : ℂ) * (∏ i, line i (p i)) * resid * output
    let mass (p : (i : Fin S.toList.length) → I i) :=
      (∏ i, weight i (p i)) * ‖signed p‖
    HasSum signed (torusFirstTreesSignedForestAmplitude a C S h) ∧
    Summable mass ∧
    (∑' p, mass p) ≤ firstTreeResidualGramWeight u v h *
      (∏ i, ∑' z, weight i z * ‖line i z‖) := by
  intro resid output signed mass
  have hc : C = (fun i j => ⟪u i, v j⟫_ℂ) := funext fun i => funext (hgram i)
  have hres : ‖resid‖ ≤ firstTreeResidualGramWeight u v h := by
    unfold resid
    rw [hc]
    exact firstTreeResidualIntegral_le S a.blackVertex a.whiteVertex u v h
  have hout : ‖output‖ = 1 := by
    unfold output
    exact renormalizedExternalExtractionCost_eq_one n
  have ha : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hsigned : HasSum signed (torusFirstTreesSignedForestAmplitude a C S h) := by
    unfold signed torusFirstTreesSignedForestAmplitude
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact (((jetWick_split_product_hasSum line _ hs hline).mul_left
      (a.wickSign * (contractionHistorySign h : ℂ))).mul_right resid).mul_right output
  let row (i : Fin S.toList.length) (z : I i) := weight i z * ‖line i z‖
  have hrows i z : 0 ≤ row i z := mul_nonneg (hw i z) (norm_nonneg _)
  have hp := jetKernelOneStep_fintype_product_rows row (fun i => ∑' z, row i z)
    hrows hws (fun _ => le_rfl)
  have heq : mass = fun p => ‖resid‖ * ∏ i, row i (p i) := by
    funext p
    simp only [mass, signed, norm_mul, ha, firstTree_unitSign_norm, hout, one_mul, mul_one,
      norm_prod, row, Finset.prod_mul_distrib]
    ring
  rw [heq]
  refine ⟨hsigned, hp.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  have hg : 0 ≤ firstTreeResidualGramWeight u v h := by
    unfold firstTreeResidualGramWeight
    positivity
  exact mul_le_mul hres hp.2
    (tsum_nonneg fun p => Finset.prod_nonneg fun i _ => hrows i (p i)) hg

/-- The forest-interpolated cofactor retains the individual Gram costs
of the surviving selected columns and rows. In particular the interior
and exceptional costs may be different on the same fat patch. -/
theorem torusFirstStep_forestCofactor_le_of_slotGram
    {H E V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype V]
    {q : ℕ} (G : SimpleGraph V) (s : Sym2 V → ℝ)
    (b w : Fin (q + 1) → V) (u v : Fin (q + 1) → H) (u' v' : Fin (q + 1) → E)
    (R S : Fin (q + 1) → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ R i) (hv : ∀ j, ‖v j‖ ≤ S j)
    (hu' : ∀ i, ‖u' i‖ ≤ R i) (hv' : ∀ j, ‖v' j‖ ≤ S j)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (q + 1)) :
    let M := Matrix.of fun k l => ⟪u k, v l⟫_ℂ * (forestInterpolation G s (b k) (w l) : ℂ)
    let M' := Matrix.of fun k l => ⟪u' k, v' l⟫_ℂ * (forestInterpolation G s (b k) (w l) : ℂ)
    ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤
      (∏ k, R (i.succAbove k)) * ∏ k, S (j.succAbove k) := by
  intro M M'
  obtain ⟨f, hf, hfn⟩ := forestInterpolation_tensor_gram (H := H) G s
  obtain ⟨g, hg, hgn⟩ := forestInterpolation_tensor_gram (H := E) G s
  let a k := u k ⊗ₜ[ℂ] f (b k)
  let c l := v l ⊗ₜ[ℂ] f (w l)
  let a' k := u' k ⊗ₜ[ℂ] g (b k)
  let c' l := v' l ⊗ₜ[ℂ] g (w l)
  have hM : M = Matrix.of (fun k l => ⟪a k, c l⟫_ℂ) := by
    ext k l
    exact (hf (b k) (w l) (u k) (v l)).symm
  have hM' : M' = Matrix.of (fun k l => ⟪a' k, c' l⟫_ℂ) := by
    ext k l
    exact (hg (b k) (w l) (u' k) (v' l)).symm
  rw [hM, hM']
  exact torusFirstStep_interpolatedCofactor_le_of_slotGram a c a' c' R S
    (fun k => (hfn (b k) (u k)).trans_le (hu k))
    (fun l => (hfn (w l) (v l)).trans_le (hv l))
    (fun k => (hgn (b k) (u' k)).trans_le (hu' k))
    (fun l => (hgn (w l) (v' l)).trans_le (hv' l)) t ht i j

/-- The forest interpolation and the straight planar-to-torus
interpolation both preserve the Gram norm of the vectors left by a
marked entry. The bound is uniform over the two interpolation
parameters (the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_forestCofactor_le_of_gram
    {H E V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype V]
    {q : ℕ} (G : SimpleGraph V) (s : Sym2 V → ℝ)
    (b w : Fin (q + 1) → V) (u v : Fin (q + 1) → H) (u' v' : Fin (q + 1) → E)
    (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ R)
    (hu' : ∀ i, ‖u' i‖ ≤ R) (hv' : ∀ j, ‖v' j‖ ≤ R)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (q + 1)) :
    let M := Matrix.of fun k l => ⟪u k, v l⟫_ℂ * (forestInterpolation G s (b k) (w l) : ℂ)
    let M' := Matrix.of fun k l => ⟪u' k, v' l⟫_ℂ * (forestInterpolation G s (b k) (w l) : ℂ)
    ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤
      R ^ (2 * q) := by
  clear hR
  simpa [← pow_add, two_mul] using
    torusFirstStep_forestCofactor_le_of_slotGram G s b w u v u' v' (fun _ => R) (fun _ => R)
      hu hv hu' hv' t ht i j

/-- The signed amplitude on the actual twisted torus has a weighted
absolute sum over tree-line lifts. The contraction degree only enters
through the number of weighted rows and the power for the intact
forest-interpolated Gram minor. -/
theorem torusFirstStep_actualBBF_imageBudget (D : TorusFirstStepCutoff) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (s q n : ℕ)
      (A : GaussianOccurrenceFamily (Fin s) (q + q + n))
      (b w : Fin q → HexCoord)
      (S : Finset (ForestPair (Fin s))) (h : ContractionHistory q S.toList.length),
    let r := S.toList.length
    let Γ := torusFirstStepModePeriodLattice T
    let F := Matrix.of fun i j => torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w j - b i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
    let x (i : Fin r) := b ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let z (i : Fin r) := w ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let line (i : Fin r) (γ : Γ) := torusFirstStepFastPairImage T D y (x i) (z i) γ
    let weight (i : Fin r) (γ : Γ) := firstIntegrationSpatialWeight a
      (torusFirstStepModeCoordinates (z i - x i) + γ.val)
    let resid := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S A.blackVertex A.whiteVertex F t h).det
    let signed (p : Fin r → Γ) :=
      A.wickSign * (contractionHistorySign h : ℂ) * (∏ i, line i (p i)) * resid *
        (monomialBasis n).coord (renormalizedExternalMonomial n)
          (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
    let mass (p : Fin r → Γ) := (∏ i, weight i (p i)) * ‖signed p‖
    HasSum signed (torusFirstTreesSignedForestAmplitude A F S h) ∧
    Summable mass ∧
    (∑' p, mass p) ≤ C ^ (q - r) *
      firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) ^ r := by
  obtain ⟨a, ha, hrow⟩ := torusFirstStep_fastPairImage_weightedRow D
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_actualFastPair_gram D
  refine ⟨a, C, ha, hC, ?_⟩
  intro T y s q n A b w S h r Γ F x z line weight resid signed mass
  obtain ⟨U, V, hpair, hU, hV⟩ := hgram T y
  let u := U ∘ b
  let v := V ∘ w
  have hb := torusFirstStep_bbfAmplitude_imageBudget_of_gram A F u v
    (fun i j => hpair (b i) (w j)) S h line weight
    (fun _ _ => Real.exp_nonneg _)
    (fun i => (torusFirstStep_fastPairImage_hasSum T D y (x i) (z i)).1)
    (fun i => (hrow T y (x i) (z i)).1)
    (fun i => (torusFirstStep_fastPairImage_hasSum T D y (x i) (z i)).2)
  refine ⟨hb.1, hb.2.1, hb.2.2.trans ?_⟩
  have hg : firstTreeResidualGramWeight u v h ≤ C ^ (q - r) := by
    unfold firstTreeResidualGramWeight
    calc
      _ ≤ (∏ _ : Fin (q - r), Real.sqrt C) * (∏ _ : Fin (q - r), Real.sqrt C) :=
        mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hU (b (contractionResidualBlack h j))))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hV (w (contractionResidualWhite h j))))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = _ := by simp [← mul_pow, Real.mul_self_sqrt hC.le]
  refine mul_le_mul hg ?_ (Finset.prod_nonneg (fun i _ =>
    tsum_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))) (pow_nonneg hC.le _)
  calc
    _ ≤ ∏ _ : Fin r, firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) :=
      Finset.prod_le_prod₀ (fun i _ => tsum_nonneg (fun _ =>
        mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))) (fun i _ => (hrow T y (x i) (z i)).2)
    _ = _ := by simp

end TiltedIsing.Impl.RG

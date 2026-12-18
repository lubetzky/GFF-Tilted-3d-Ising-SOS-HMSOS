-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageGramBudget
import TiltedIsing.Impl.RG.CorrectGramCutoff
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # Single-image marks on the residual determinant -/

public section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- Integral of a signed cofactor along the straight segment between
the common planar minor and the torus minor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def torusFirstStepIntegratedCofactor {n : ℕ}
    (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i j : Fin (n+1)) : ℂ :=
  (-1) ^ (i.val + j.val) *
    ∫ t in (0 : ℝ)..1, ((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det

private theorem continuous_interpolatedCofactor {n : ℕ}
    (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i j : Fin (n+1)) :
    Continuous (fun t : ℝ => ((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro a b
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- A uniform cofactor bound on the interpolation segment controls
the signed integrated cofactor. -/
theorem torusFirstStep_integratedCofactor_norm_le_at {n : ℕ}
    (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i j : Fin (n+1)) (G : ℝ)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ G) : ‖torusFirstStepIntegratedCofactor M M' i j‖ ≤ G := by
  simp only [torusFirstStepIntegratedCofactor, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  let C (t : ℝ) := ((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det
  have hC : Continuous C := continuous_interpolatedCofactor M M' i j
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖C t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, G := intervalIntegral.integral_mono_on zero_le_one
      (hC.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      hG
    _ = G := by simp

/-- A uniform cofactor bound on the interpolation segment controls
the signed integrated cofactor. -/
theorem torusFirstStep_integratedCofactor_norm_le {n : ℕ}
    (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (G : ℝ)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i j : Fin (n+1)),
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ G)
    (i j : Fin (n+1)) : ‖torusFirstStepIntegratedCofactor M M' i j‖ ≤ G :=
  torusFirstStep_integratedCofactor_norm_le_at M M' i j G fun t ht => hG t ht i j

/-- Reindex the determinant difference by the image of a single
marked entry. A common image index can carry the unmarked planar
determinant and these additional torus terms. The entire residual
determinant is inside each cofactor, and the positive mass only pays
the choice of the marked row and column and its absolute image row. -/
theorem torusFirstStep_markedMinor_imageSplit_of_gramBound
    {n : ℕ} {Z : Type*} (M M' : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (line : Fin (n+1) → Fin (n+1) → Z → ℂ)
    (hl : ∀ i j, Summable (fun z => ‖line i j z‖))
    (hdiff : ∀ i j, HasSum (line i j) ((M' - M) i j))
    (G : ℝ) (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (i j : Fin (n+1)),
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ G) :
    let mark (i j : Fin (n+1)) (z : Z) :=
      torusFirstStepIntegratedCofactor M M' i j * line i j z
    M'.det = M.det + ∑ j, ∑ i, ∑' z, mark i j z ∧
    (∀ i j, Summable (fun z => ‖mark i j z‖)) ∧
    (∑ j, ∑ i, ∑' z, ‖mark i j z‖) ≤ G * ∑ j, ∑ i, ∑' z, ‖line i j z‖ := by
  intro mark
  let A (t : ℝ) := M + (t : ℂ) • (M' - M)
  let C (i j : Fin (n+1)) (t : ℝ) := ((A t).submatrix i.succAbove j.succAbove).det
  have hsum (i j : Fin (n+1)) : (∑' z, mark i j z) =
      ∫ t in (0 : ℝ)..1, jetGramEntryMark (A t) (M' - M) i j := by
    dsimp only [mark]
    rw [tsum_mul_left, (hdiff i j).tsum_eq]
    change ((-1) ^ (i.val + j.val) * ∫ t in (0 : ℝ)..1, C i j t) * ((M' - M) i j) =
      ∫ t in (0 : ℝ)..1, (-1) ^ (i.val + j.val) * (M' - M) i j * C i j t
    rw [intervalIntegral.integral_const_mul]
    ring
  have hm (i j : Fin (n+1)) :
      Continuous (fun t => jetGramEntryMark (A t) (M' - M) i j) :=
    continuous_const.mul (continuous_interpolatedCofactor M M' i j)
  constructor
  · have hd := (torusFirstStep_markedCofactors_difference M M' G hG).1
    change M'.det - M.det = ∫ t in (0 : ℝ)..1, ∑ j, ∑ i, jetGramEntryMark (A t) (M' - M) i j at hd
    rw [intervalIntegral.integral_finsetSum
      (fun j _ => (continuous_finsetSum _ fun i _ => hm i j).intervalIntegrable _ _)] at hd
    simp_rw [intervalIntegral.integral_finsetSum (fun i _ => (hm i _).intervalIntegrable _ _)] at hd
    simp_rw [hsum]
    exact eq_add_of_sub_eq' hd
  · constructor
    · intro i j
      simpa only [mark, norm_mul] using (hl i j).mul_left ‖torusFirstStepIntegratedCofactor M M' i j‖
    · simp only [mark, norm_mul, tsum_mul_left, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (torusFirstStep_integratedCofactor_norm_le M M' G hG i j) (tsum_nonneg fun _ => norm_nonneg _)

/-- The actual fast minor on any common lift has a planar principal
term and a sum over nonprincipal images of one marked entry. The
absolute marked mass pays a weighted lattice row, the Gram power for
the cofactor, and the squared minor size for the choice of entry. -/
theorem torusFirstStep_fastGridMinor_weightedImageSplit (D : TorusFirstStepCutoff) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ)
      (x z : Fin (q + 1) → Lozenge.HexCoord),
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let f := firstIntegrationFastKernel D.cutoff
    let M := Matrix.of (fun i j => f (x j - z i))
    let M' := Matrix.of (fun i j => torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i))
    let mark (i j : Fin (q + 1)) (γ : Γ) :=
      torusFirstStepIntegratedCofactor M M' i j *
        (if γ = 0 then 0 else τ γ.val * f (x j - z i + γ.val))
    let mass (i j : Fin (q + 1)) (γ : Γ) :=
      firstIntegrationSpatialWeight a (x j - z i + γ.val) * ‖mark i j γ‖
    M'.det = M.det + ∑ j, ∑ i, ∑' γ, mark i j γ ∧
    (∀ i j, Summable (mass i j)) ∧
    (∑ j, ∑ i, ∑' γ, mass i j γ) ≤
      R ^ (2 * q) * ((q : ℝ) + 1) ^ 2 * firstStepPlanarWeightedNorm a f := by
  classical
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  obtain ⟨C, hC, htorus⟩ := torusFirstStep_torusGram_node D.cutoff
  obtain ⟨u, v, hplanar, hu, hv⟩ := correctGramFastKernel_gram D.cutoff
  let R := Real.sqrt (max C (1 + fatPatternGramConstant D.cutoff.weights))
  have hR : 0 < R := Real.sqrt_pos.mpr (hC.trans_le (le_max_left _ _))
  refine ⟨a, R, ha, hR, ?_⟩
  intro T y q x z Γ τ f M M' mark mass
  have hτ (p : Lozenge.HexCoord) : ‖τ p‖ = 1 := torusFirstStepOrientationCharacter_norm y (-p)
  obtain ⟨u', v', hgram, hu', hv', _⟩ := htorus Γ τ hτ
  have h₁ : M = Matrix.of (fun i j => ⟪u (z i), v (x j)⟫_ℂ) := by
    ext i j
    exact (hplanar (x j) (z i)).symm
  have h₂ : M' = Matrix.of (fun i j => ⟪u' (z i), v' (x j)⟫_ℂ) := by
    ext i j
    exact hgram (x j) (z i)
  have hcof t (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (q + 1)) :
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ R ^ (2 * q) := by
    rw [h₁, h₂]
    exact torusFirstStep_interpolatedCofactor_le_of_gram (u ∘ z) (v ∘ x) (u' ∘ z) (v' ∘ x)
      R hR.le
      (fun k => (hu (z k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (hv (x k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hu' (z k)).trans (le_max_left _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hv' (x k)).trans (le_max_left _ _))) t ht i j
  have hf₀ : Summable (fun p => ‖f p‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  let shift (i j : Fin (q + 1)) (γ : Γ) := x j - z i + γ.val
  have hinj (i j) : Function.Injective (shift i j) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  let line (i j : Fin (q + 1)) (γ : Γ) := if γ = 0 then 0 else τ γ.val * f (shift i j γ)
  have hentry (i j) : Summable (fun γ : Γ => ‖τ γ.val * f (shift i j γ)‖) := by
    simpa only [norm_mul, hτ, one_mul, Function.comp_def] using hf₀.comp_injective (hinj i j)
  have hline (i j) : Summable (fun γ => ‖line i j γ‖) :=
    (hentry i j).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => by
      dsimp only [line]
      split
      · rw [norm_zero]
        exact norm_nonneg _
      · exact le_rfl
  have hdiff (i j) : HasSum (line i j) ((M' - M) i j) := by
    change HasSum (line i j)
      (torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i) - f (x j - z i))
    rw [firstStepFastGridCovariance_eq_image D.cutoff Γ τ hτ D.insideFourierBoundary hf₀,
      infraredTorusImageCovariance_sub_eq_firstStepImageRemainder Γ τ f _ (hentry i j).of_norm]
    exact (hline i j).of_norm.hasSum
  have hsign := (torusFirstStep_markedMinor_imageSplit_of_gramBound M M' line hline hdiff
    (R ^ (2 * q)) hcof).1
  let row (p : Lozenge.HexCoord) := firstIntegrationSpatialWeight a p * ‖f p‖
  have hrow (p) : 0 ≤ row p := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hdom (i j) (γ : Γ) : mass i j γ ≤ R ^ (2 * q) * row (shift i j γ) := by
    by_cases hz : γ = 0
    · simpa [mass, mark, hz] using mul_nonneg (pow_nonneg hR.le _) (hrow (shift i j γ))
    · simp only [mass, mark, hz, ite_false, norm_mul, hτ, one_mul]
      change firstIntegrationSpatialWeight a (shift i j γ) *
        (‖torusFirstStepIntegratedCofactor M M' i j‖ * ‖f (shift i j γ)‖) ≤ _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right (torusFirstStep_integratedCofactor_norm_le M M' (R ^ (2 * q)) hcof i j) (hrow _)
  have hs (i j) : Summable (mass i j) := ((hf.comp_injective (hinj i j)).mul_left
    (R ^ (2 * q))).of_nonneg_of_le
      (fun γ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (hdom i j)
  refine ⟨hsign, hs, ?_⟩
  calc
    _ ≤ ∑ j : Fin (q + 1), ∑ _i : Fin (q + 1),
        R ^ (2 * q) * firstStepPlanarWeightedNorm a f := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      refine ((hs i j).tsum_le_tsum (hdom i j)
        ((hf.comp_injective (hinj i j)).mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hf hrow (hinj i j))
        (pow_nonneg hR.le _)
    _ = _ := by simp [pow_two]; ring

end TiltedIsing.Impl.RG

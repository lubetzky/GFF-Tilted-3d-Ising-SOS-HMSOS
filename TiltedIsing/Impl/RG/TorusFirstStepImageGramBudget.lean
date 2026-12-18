-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageTreeMinor
public import TiltedIsing.Impl.RG.GramHadamardNode
import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! # Absolute tree-image sums with an intact Gram minor -/

public section
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge

/-- For each lift, keep the remaining contractions in a single Gram
minor. Its vectors may vary with the lift while their norm bounds are
fixed. The absolute sum pays the product of the weighted line rows
and one Gram factor per remaining contracted pair (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_imageTree_absoluteBudget_of_gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q : ℕ} {I : Fin r → Type*}
    (line : (i : Fin r) → I i → ℂ) (weight : (i : Fin r) → I i → ℝ)
    (hweight : ∀ i z, 0 ≤ weight i z)
    (hline : ∀ i, Summable (fun z => weight i z * ‖line i z‖))
    (u v : ((i : Fin r) → I i) → Fin q → H)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ p i, ‖u p i‖ ≤ A) (hv : ∀ p j, ‖v p j‖ ≤ B) :
    let mass (p : (i : Fin r) → I i) :=
      (∏ i, weight i (p i)) *
        ‖(∏ i, line i (p i)) * (Matrix.of fun i j => ⟪u p i, v p j⟫_ℂ).det‖
    Summable mass ∧
      (∑' p, mass p) ≤ (A * B) ^ q * ∏ i, ∑' z, weight i z * ‖line i z‖ := by
  intro mass
  let row (i : Fin r) (z : I i) := weight i z * ‖line i z‖
  let majorant (p : (i : Fin r) → I i) := (A * B) ^ q * ∏ i, row i (p i)
  have hrow i z : 0 ≤ row i z := mul_nonneg (hweight i z) (norm_nonneg _)
  have hprod := jetKernelOneStep_fintype_product_rows row (fun i => ∑' z, row i z)
    hrow hline (fun _ => le_rfl)
  have hm : Summable majorant := hprod.1.mul_left _
  have hpoint (p : (i : Fin r) → I i) : mass p ≤ majorant p := by
    dsimp only [mass, majorant, row]
    rw [norm_mul, norm_prod, ← mul_assoc, ← Finset.prod_mul_distrib, mul_comm ((A * B) ^ q)]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hrow i (p i))
    calc
      _ ≤ (∏ i, ‖u p i‖) * ∏ j, ‖v p j‖ := gramHadamardNode q (u p) (v p)
      _ ≤ (∏ _ : Fin q, A) * ∏ _ : Fin q, B :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hu p i)
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hv p j)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => hA)
      _ = _ := by simp [mul_pow]
  have hs := hm.of_nonneg_of_le (fun p => mul_nonneg
      (Finset.prod_nonneg fun i _ => hweight i (p i)) (norm_nonneg _)) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint hm).trans ?_⟩
  unfold majorant
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hprod.2 (pow_nonneg (mul_nonneg hA hB) _)

/-- Expanding the tree lines of the actual fast contraction is exact
with the remaining torus determinant evaluated as a whole. -/
theorem torusFirstStep_actualFastTree_intactMinor_hasSum
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {r q : ℕ}
    (b w : Fin r → HexCoord) (bm wm : Fin q → HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    let g (x z : HexCoord) := torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((z - x : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
    let M := Matrix.of fun i j => g (bm j) (wm i)
    HasSum (fun p : Fin r → Γ =>
      (∏ i, torusFirstStepFastPairImage T D y (b i) (w i) (p i)) * M.det)
      ((∏ i, g (b i) (w i)) * M.det) := by
  intro Γ g M
  exact (jetWick_split_product_hasSum
    (fun i => torusFirstStepFastPairImage T D y (b i) (w i))
    (fun i => g (b i) (w i))
    (fun i => (torusFirstStep_fastPairImage_hasSum T D y (b i) (w i)).1)
    (fun i => (torusFirstStep_fastPairImage_hasSum T D y (b i) (w i)).2)).mul_right _

private theorem fastModeGauge_norm (y : Fin 3 → ℂ) : ‖torusFirstStepModeGauge y‖ = 1 := by
  unfold torusFirstStepModeGauge
  simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)

/-- The actual fast physical covariance has unit-gauged Gram vectors
with one cutoff-dependent norm bound, at every lifted position. -/
theorem torusFirstStep_actualFastPair_gram (D : TorusFirstStepCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : RGTorusShape) (y : Fin 3 → ℂ),
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    ∃ u v : HexCoord → MeasureTheory.Lp ℂ 2 (torusFirstStepGridMeasure Γ τ),
      (∀ b w, torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) = ⟪u b, v w⟫_ℂ) ∧
      (∀ b, ‖u b‖ ≤ Real.sqrt C) ∧ (∀ w, ‖v w‖ ≤ Real.sqrt C) := by
  obtain ⟨C, hC, htorus⟩ := torusFirstStep_torusGram_node D.cutoff
  obtain ⟨a, ha, hfast⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  have hf : Summable (fun x => ‖firstIntegrationFastKernel D.cutoff x‖) :=
    hfast.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  refine ⟨C, hC, ?_⟩
  intro T y Γ τ
  let R := torusFirstStepModeCoordinates
  have hτ (p : HexCoord) : ‖τ p‖ = 1 := torusFirstStepOrientationCharacter_norm y (-p)
  obtain ⟨A, B, hgram, hA, hB, _⟩ := htorus Γ τ hτ
  let u (b : HexCoord) := (starRingEnd ℂ (torusFirstTreesBlackSiteGauge y b)) • A (R b)
  let v (w : HexCoord) := torusFirstTreesWhiteSiteGauge y w • B (R w)
  have hu b : ‖u b‖ ≤ Real.sqrt C := by
    simpa only [u, norm_smul, RCLike.norm_conj, torusFirstTreesBlackSiteGauge, norm_mul, fastModeGauge_norm,
      torusFirstStepOrientationCharacter_norm, one_mul] using
      (Real.le_sqrt (norm_nonneg _) hC.le).mpr (hA (R b))
  have hv w : ‖v w‖ ≤ Real.sqrt C := by
    simpa only [v, norm_smul, torusFirstTreesWhiteSiteGauge, norm_inv,
      torusFirstStepOrientationCharacter_norm, inv_one, one_mul] using
      (Real.le_sqrt (norm_nonneg _) hC.le).mpr (hB (R w))
  have he b w : torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D.cutoff y
        ((w - b : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) = ⟪u b, v w⟫_ℂ := by
    rw [torusFirstTrees_actualFastPair_eq_gaugedLocalImage (T := T)]
    have hg := firstStepFastGridCovariance_eq_image D.cutoff Γ τ hτ D.insideFourierBoundary hf
      (R w) (R b)
    rw [infraredTorusImageCovariance_eq_image_sum] at hg
    change _ = firstStepTwistedImageSum Γ (τ.compAddMonoidHom Γ.subtype)
      (firstIntegrationFastKernel D.cutoff) (R w - R b) at hg
    rw [map_sub, ← hg, hgram]
    simp only [u, v, inner_smul_left, inner_smul_right, starRingEnd_self_apply, mul_assoc]
  exact ⟨u, v, he, hu, hv⟩

/-- A uniform Gram bound on the actual gauged torus minor, for all lifts
and all degrees. The minor includes every remaining fast pair. -/
theorem torusFirstStep_actualFastMinor_gram (D : TorusFirstStepCutoff) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ) (bm wm : Fin q → HexCoord),
    ‖(Matrix.of (fun i j => torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((wm i - bm j : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis))).det‖ ≤ C ^ q := by
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_actualFastPair_gram D
  refine ⟨C, hC, ?_⟩
  intro T y q bm wm
  obtain ⟨a, b, hinner, ha, hb⟩ := hgram T y
  let u := a ∘ bm
  let v := b ∘ wm
  have hu (i : Fin q) : ‖u i‖ ≤ Real.sqrt C := ha (bm i)
  have hv (j : Fin q) : ‖v j‖ ≤ Real.sqrt C := hb (wm j)
  have he (i j : Fin q) := hinner (bm i) (wm j)
  rw [← Matrix.det_transpose]
  change ‖(Matrix.of (fun i j => torusFirstStepModeGauge y *
    torusFirstStepActualFastPhysicalValue D.cutoff y
      ((wm j - bm i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis))).det‖ ≤ _
  have hm : (Matrix.of (fun i j => torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((wm j - bm i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis))) =
      Matrix.of (fun i j => ⟪u i, v j⟫_ℂ) := by
    ext i j
    exact he i j
  rw [hm]
  calc
    _ ≤ (∏ i, ‖u i‖) * ∏ j, ‖v j‖ := gramHadamardNode q u v
    _ ≤ (∏ _ : Fin q, Real.sqrt C) * ∏ _ : Fin q, Real.sqrt C :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hu i)
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => hv j)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    _ = _ := by simp [← mul_pow, Real.mul_self_sqrt hC.le]

/-- The positive sum over physical lifts of one fast line is bounded by
the planar weighted row norm, uniformly in its endpoints and twist. -/
theorem torusFirstStep_fastPairImage_weightedRow
    (D : TorusFirstStepCutoff) :
    ∃ a : ℝ, 0 < a ∧ ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (b w : HexCoord),
    let Γ := torusFirstStepModePeriodLattice T
    let x := torusFirstStepModeCoordinates (w - b)
    let row (γ : Γ) := firstIntegrationSpatialWeight a (x + γ.val) *
      ‖torusFirstStepFastPairImage T D y b w γ‖
    Summable row ∧ (∑' γ, row γ) ≤
      firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) := by
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  refine ⟨a, ha, ?_⟩
  intro T y b w Γ x row
  let shift (γ : Γ) := x + γ.val
  have hinj : Function.Injective shift := fun _ _ h => Subtype.ext (add_left_cancel h)
  have hτ (γ : Γ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ γ.val‖ = 1 :=
    torusFirstStepOrientationCharacter_norm y (-γ.val)
  have he : row =
      (fun z => firstIntegrationSpatialWeight a z * ‖firstIntegrationFastKernel D.cutoff z‖)
        ∘ shift := by
    funext γ
    simp only [row, Function.comp_apply, shift, torusFirstStepFastPairImage,
      torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge, norm_mul, norm_inv,
      torusFirstStepOrientationCharacter_norm, fastModeGauge_norm, hτ, inv_one, one_mul, x]
  rw [he]
  exact ⟨hf.comp_injective hinj, tsum_comp_le_tsum_of_inj hf
    (fun z => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hinj⟩

/-- One actual fast tree has an absolute weighted image budget obtained
from the whole torus Gram minor and the positive lifted line rows.
Both constants are chosen before the torus, twist and contraction degrees. -/
theorem torusFirstStep_actualFastTree_intactMinor_absoluteBudget
    (D : TorusFirstStepCutoff) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (r q : ℕ)
      (b w : Fin r → HexCoord) (bm wm : Fin q → HexCoord),
    let Γ := torusFirstStepModePeriodLattice T
    let M := Matrix.of fun i j => torusFirstStepModeGauge y *
      torusFirstStepActualFastPhysicalValue D.cutoff y
        ((wm i - bm j : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis)
    let weight (i : Fin r) (γ : Γ) := firstIntegrationSpatialWeight a
      (torusFirstStepModeCoordinates (w i - b i) + γ.val)
    let mass (p : Fin r → Γ) := (∏ i, weight i (p i)) *
      ‖(∏ i, torusFirstStepFastPairImage T D y (b i) (w i) (p i)) * M.det‖
    Summable mass ∧ (∑' p, mass p) ≤ C ^ q *
      firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) ^ r := by
  obtain ⟨a, ha, hrow⟩ := torusFirstStep_fastPairImage_weightedRow D
  obtain ⟨C, hC, hminor⟩ := torusFirstStep_actualFastMinor_gram D
  refine ⟨a, C, ha, hC, ?_⟩
  intro T y r q b w bm wm Γ M weight mass
  let line (i : Fin r) (γ : Γ) := torusFirstStepFastPairImage T D y (b i) (w i) γ
  let row i γ := weight i γ * ‖line i γ‖
  have hrow₀ i γ : 0 ≤ row i γ := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hproduct := jetKernelOneStep_fintype_product_rows row
    (fun _ => firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff))
    hrow₀ (fun i => (hrow T y (b i) (w i)).1) (fun i => (hrow T y (b i) (w i)).2)
  have hmass : mass = fun p => ‖M.det‖ * ∏ i, row i (p i) := by
    funext p
    simp only [mass, row, line, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ring
  rw [hmass]
  refine ⟨hproduct.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ C ^ q * ∏ _ : Fin r, firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D.cutoff) :=
      mul_le_mul (hminor T y q bm wm) hproduct.2
        (tsum_nonneg fun p => Finset.prod_nonneg fun i _ => hrow₀ i (p i)) (pow_nonneg hC.le _)
    _ = _ := by simp

/-- A pointwise Gram bound alone cannot pay independent minor-column
image sums. Even Gram minors built only from unit vectors can have
factorial absolute mass on that carrier. Each permutation matrix
contributes one, as a whole determinant. -/
theorem torusFirstStep_independentMinorImages_factorial_lowerBound (q : ℕ) :
    let u (i : Fin q) := EuclideanSpace.single i (1 : ℂ)
    (∀ i, ‖u i‖ = 1) ∧
    (q.factorial : ℝ) ≤ ∑ p : Fin q → Fin q,
      ‖(Matrix.of fun i j => ⟪u i, u (p j)⟫_ℂ).det‖ := by
  classical
  intro u
  refine ⟨fun i => EuclideanSpace.orthonormal_single.norm_eq_one i, ?_⟩
  let f (p : Fin q → Fin q) := ‖(Matrix.of fun i j => ⟪u i, u (p j)⟫_ℂ).det‖
  let coe (σ : Equiv.Perm (Fin q)) : Fin q → Fin q := σ
  have hinj : Function.Injective coe := fun _ _ h => Equiv.ext (congrFun h)
  have hon (σ : Equiv.Perm (Fin q)) : f (coe σ) = 1 := by
    have hm : (Matrix.of fun i j => ⟪u i, u (coe σ j)⟫_ℂ) = (σ.permMatrix ℂ).transpose := by
      ext i j
      simp [u, coe, Matrix.transpose_apply, EuclideanSpace.inner_single_left,
        PiLp.single_apply, eq_comm]
    unfold f
    rw [hm, Matrix.det_transpose, Matrix.det_permutation]
    change ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1
    simp [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs]
  calc
    _ = ∑ σ : Equiv.Perm (Fin q), f (coe σ) := by simp [hon, Fintype.card_perm]
    _ = ∑ p ∈ Finset.univ.image coe, f p := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG

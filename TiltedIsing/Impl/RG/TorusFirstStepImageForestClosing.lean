-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageForest
public import TiltedIsing.Impl.RG.TorusFirstStepImageJointIndex
import TiltedIsing.Impl.RG.CorrectGramCutoff
import TiltedIsing.Impl.RG.ForestFormulaTensor
import Mathlib.Tactic

/-! # Closing constraints of the forest-interpolated fast minor -/

public section
open scoped BigOperators InnerProductSpace TensorProduct Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A common closing index for the forest-interpolated planar and torus
fast minors at a fixed lift. Its nonprincipal part marks one original
matrix entry. The forest parameter is the same on both sides and the
weighted bound is uniform in that parameter and in the lift. -/
theorem torusFirstStep_forestMinor_commonImage (D : TorusFirstStepCutoff) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
    Summable (fun p => firstIntegrationSpatialWeight a p * ‖firstIntegrationFastKernel D.cutoff p‖) ∧
    ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (q : ℕ)
      (x z : Fin (q + 1) → HexCoord) {V : Type} [Fintype V]
      (G : SimpleGraph V) (s : Sym2 V → ℝ) (b w : Fin (q + 1) → V),
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let f := firstIntegrationFastKernel D.cutoff
    let α (i j : Fin (q + 1)) : ℂ := forestInterpolation G s (b i) (w j)
    let M := Matrix.of (fun i j => f (x j - z i) * α i j)
    let M' := Matrix.of (fun i j => torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i) * α i j)
    let weight (i j : Fin (q + 1)) (γ : Γ) := firstIntegrationSpatialWeight a (x j - z i + γ.val)
    let mark (i j : Fin (q + 1)) (γ : Γ) := torusFirstStepIntegratedCofactor M M' i j *
      (if γ = 0 then 0 else τ γ.val * f (x j - z i + γ.val) * α i j)
    let signed : TorusFirstStepMinorImageIndex Γ (q + 1) → ℂ :=
      Sum.elim (fun _ => M.det) (fun p => mark p.1.1 p.1.2 p.2)
    let mass : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ :=
      Sum.elim (fun _ => ‖M.det‖) (fun p =>
        weight p.1.1 p.1.2 p.2 * ‖mark p.1.1 p.1.2 p.2‖)
    HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0
      then signed i else 0) M'.det ∧
    HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0) M.det ∧
    Summable mass ∧
    (∑' i, mass i) ≤ ‖M.det‖ +
      R ^ (2 * q) * ((q : ℝ) + 1) ^ 2 * firstStepPlanarWeightedNorm a f ∧
    ∀ i, mass i ≤ Sum.elim (fun _ => R ^ (2 * (q + 1)))
      (fun p => R ^ (2 * q) * firstIntegrationSpatialWeight a
        (x p.1.2 - z p.1.1 + p.2.val) * ‖f (x p.1.2 - z p.1.1 + p.2.val)‖) i := by
  obtain ⟨a, ha, hf⟩ :=
    firstIntegrationFastKernel_weightedSummable D.cutoff D.insideFourierBoundary
  obtain ⟨C, hC, htorus⟩ := torusFirstStep_torusGram_node D.cutoff
  obtain ⟨u, v, hplanar, hu, hv⟩ := correctGramFastKernel_gram D.cutoff
  let R := Real.sqrt (max C (1 + fatPatternGramConstant D.cutoff.weights))
  have hR : 0 < R := Real.sqrt_pos.mpr (hC.trans_le (le_max_left _ _))
  refine ⟨a, R, ha, hR, hf, ?_⟩
  intro T y q x z V _ G s b w Γ τ f α M M' weight mark signed mass
  have hτ (p : HexCoord) : ‖τ p‖ = 1 := torusFirstStepOrientationCharacter_norm y (-p)
  obtain ⟨u', v', hgram, hu', hv', _⟩ := htorus Γ τ hτ
  obtain ⟨fG, hfG, hfGn⟩ := forestInterpolation_exists_unit_gram G s
  have hα (i j : Fin (q + 1)) : ‖α i j‖ ≤ 1 := by
    change ‖(forestInterpolation G s (b i) (w j) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, ← hfG]
    simpa only [hfGn, one_mul] using (norm_inner_le_norm (fG (b i)) (fG (w j)))
  have h₁ : M = Matrix.of (fun i j => ⟪u (z i), v (x j)⟫_ℂ * α i j) := by
    ext i j
    exact congrArg (fun c : ℂ => c * α i j) (hplanar (x j) (z i)).symm
  have h₂ : M' = Matrix.of (fun i j => ⟪u' (z i), v' (x j)⟫_ℂ * α i j) := by
    ext i j
    exact congrArg (fun c : ℂ => c * α i j) (hgram (x j) (z i))
  have huR (k : Fin (q + 1)) : ‖u (z k)‖ ≤ R :=
    (hu (z k)).trans (Real.sqrt_le_sqrt (le_max_right _ _))
  have hvR (k : Fin (q + 1)) : ‖v (x k)‖ ≤ R :=
    (hv (x k)).trans (Real.sqrt_le_sqrt (le_max_right _ _))
  have hprincipal : ‖M.det‖ ≤ R ^ (2 * (q + 1)) := by
    obtain ⟨g, hg, hgn⟩ := forestInterpolation_tensor_gram G s
      (H := MeasureTheory.Lp ℂ 2 fatPatternMomentumMeasure)
    let U k := u (z k) ⊗ₜ[ℂ] g (b k)
    let W k := v (x k) ⊗ₜ[ℂ] g (w k)
    have hM : M = Matrix.of (fun i j => ⟪U i, W j⟫_ℂ) := by
      rw [h₁]
      ext i j
      exact (hg (b i) (w j) (u (z i)) (v (x j))).symm
    rw [hM]
    refine (gramHadamardNode (q + 1) U W).trans ?_
    simp only [U, W, hgn]
    calc
      _ ≤ (∏ _ : Fin (q + 1), R) * (∏ _ : Fin (q + 1), R) :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => huR i))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hvR i))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = _ := by simp [two_mul, pow_add]
  let B := R ^ (2 * q)
  have hB : 0 ≤ B := pow_nonneg hR.le _
  have hcof t (ht : t ∈ Set.Icc (0 : ℝ) 1) (i j : Fin (q + 1)) :
      ‖((M + (t : ℂ) • (M' - M)).submatrix i.succAbove j.succAbove).det‖ ≤ B := by
    rw [h₁, h₂]
    exact torusFirstStep_forestCofactor_le_of_gram G s b w (u ∘ z) (v ∘ x)
      (u' ∘ z) (v' ∘ x) R hR.le
      (fun k => (hu (z k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (hv (x k)).trans (Real.sqrt_le_sqrt (le_max_right _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hu' (z k)).trans (le_max_left _ _)))
      (fun k => (Real.le_sqrt (norm_nonneg _) (hC.le.trans (le_max_left _ _))).mpr
        ((hv' (x k)).trans (le_max_left _ _))) t ht i j
  let pos (i j : Fin (q + 1)) (γ : Γ) := x j - z i + γ.val
  have hinj (i j : Fin (q + 1)) : Function.Injective (pos i j) :=
    fun _ _ h => Subtype.ext (add_left_cancel h)
  let row (p : HexCoord) := firstIntegrationSpatialWeight a p * ‖f p‖
  have hr p : 0 ≤ row p := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hw (i j : Fin (q + 1)) (γ : Γ) : 1 ≤ weight i j γ :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hf₀ : Summable (fun p => ‖f p‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  let image (i j : Fin (q + 1)) (γ : Γ) := τ γ.val * f (pos i j γ)
  have himage (i j : Fin (q + 1)) : Summable (fun γ => ‖image i j γ‖) := by
    simpa only [image, norm_mul, hτ, one_mul, Function.comp_def] using
      hf₀.comp_injective (hinj i j)
  let rest (i j : Fin (q + 1)) (γ : Γ) := if γ = 0 then 0 else image i j γ
  have hrest (i j : Fin (q + 1)) : Summable (fun γ => ‖rest i j γ‖) :=
    (himage i j).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => by
      dsimp only [rest]
      split
      · simpa only [norm_zero] using norm_nonneg (image i j γ)
      · exact le_rfl
  let line (i j : Fin (q + 1)) (γ : Γ) := rest i j γ * α i j
  have hline (i j : Fin (q + 1)) : Summable (fun γ => ‖line i j γ‖) := by
    simpa only [line, norm_mul] using (hrest i j).mul_right ‖α i j‖
  have hdiff (i j : Fin (q + 1)) : HasSum (line i j) ((M' - M) i j) := by
    have h : HasSum (rest i j) (torusFirstStepFastGridCovariance D.cutoff Γ τ (x j) (z i) -
        f (x j - z i)) := by
      rw [firstStepFastGridCovariance_eq_image D.cutoff Γ τ hτ D.insideFourierBoundary hf₀,
        infraredTorusImageCovariance_sub_eq_firstStepImageRemainder Γ τ f _ (himage i j).of_norm]
      exact (hrest i j).of_norm.hasSum
    simpa only [M, M', Matrix.sub_apply, Matrix.of_apply, sub_mul, line] using h.mul_right (α i j)
  have hmark (i j : Fin (q + 1)) (γ : Γ) :
      mark i j γ = torusFirstStepIntegratedCofactor M M' i j * line i j γ := by
    simp only [line, rest, ite_mul, zero_mul, image, pos, mark]
  have hmajor (i j : Fin (q + 1)) (γ : Γ) :
      weight i j γ * ‖mark i j γ‖ ≤ B * row (pos i j γ) := by
    rw [hmark, norm_mul]
    have hsmall : ‖line i j γ‖ ≤ ‖f (pos i j γ)‖ := by
      dsimp only [line, rest]
      split
      · simp
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hα i j) (norm_nonneg _)).trans_eq
          (by simp [image, hτ])
    calc
      _ ≤ weight i j γ * (B * ‖f (pos i j γ)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (torusFirstStep_integratedCofactor_norm_le M M' B hcof i j) hsmall
          (norm_nonneg _) hB) (zero_le_one.trans (hw i j γ))
      _ = _ := by simp only [row, weight, pos]; ring
  have hs (i j : Fin (q + 1)) : Summable (fun γ => weight i j γ * ‖mark i j γ‖) :=
    ((hf.comp_injective (hinj i j)).mul_left B).of_nonneg_of_le
      (fun γ => mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg _)) (hmajor i j)
  have hb : (∑ j, ∑ i, ∑' γ, weight i j γ * ‖mark i j γ‖) ≤
      B * ((q : ℝ) + 1) ^ 2 * firstStepPlanarWeightedNorm a f := by
    calc
      _ ≤ ∑ j : Fin (q + 1), ∑ i : Fin (q + 1), B * firstStepPlanarWeightedNorm a f := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        refine ((hs i j).tsum_le_tsum (hmajor i j)
          ((hf.comp_injective (hinj i j)).mul_left B)).trans ?_
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hf hr (hinj i j)) hB
      _ = _ := by simp [pow_two]; ring
  have hd := (torusFirstStep_markedMinor_imageSplit_of_gramBound M M' line hline hdiff B hcof).1
  simp_rw [← hmark] at hd
  have H := torusFirstStep_minorClosing_hasSum_of_markedRows M.det M'.det mark weight _
    hw (fun i j => by simp [mark]) hd hs hb
  refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2, ?_⟩
  rintro (u | ⟨⟨i, j⟩, γ⟩)
  · exact hprincipal
  · simpa only [mass, Sum.elim_inr, B, row, pos, weight, mul_assoc] using hmajor i j γ

end TiltedIsing.Impl.RG

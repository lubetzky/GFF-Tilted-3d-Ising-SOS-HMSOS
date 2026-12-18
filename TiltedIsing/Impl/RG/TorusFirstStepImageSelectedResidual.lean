-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageForestIntegral
import TiltedIsing.Impl.RG.ForestFormulaTensor

/-! # Closing a selected-column residual minor

The image row of a marked entry can be a complete selected column.
The cofactor retains all unmarked rows and columns and pays their
individual Gram costs, also after the forest integration.
-/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The two signed closing sums for a selected-column determinant with
absolutely summable entry images. The planar matrix uses the zero images,
and the torus matrix uses all images. The residual Gram estimate charges
each retained row and column separately in both closing sums. -/
theorem torusFirstStep_selectedResidual_commonImage_of_slotGram
    {Γ : AddSubgroup HexCoord} {V X H H' : Type*} [Fintype V]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {q : ℕ} (G : SimpleGraph V) (hG : G.IsAcyclic) (s : X → Sym2 V → ℝ)
    (hs : Continuous s) (μ : Measure X) [IsProbabilityMeasure μ]
    (b w : Fin (q + 1) → V) (u v : Fin (q + 1) → H) (u' v' : Fin (q + 1) → H')
    (R S : Fin (q + 1) → ℝ)
    (hu : ∀ i, ‖u i‖ ≤ R i) (hv : ∀ j, ‖v j‖ ≤ S j)
    (hu' : ∀ i, ‖u' i‖ ≤ R i) (hv' : ∀ j, ‖v' j‖ ≤ S j)
    (entry : Fin (q + 1) → Fin (q + 1) → Γ → ℂ)
    (weight : Fin (q + 1) → Fin (q + 1) → Γ → ℝ)
    (hw : ∀ i j γ, 1 ≤ weight i j γ)
    (hrow : ∀ i j, Summable (fun γ => weight i j γ * ‖entry i j γ‖))
    (hzero : ∀ i j, entry i j 0 = ⟪u i, v j⟫_ℂ)
    (htotal : ∀ i j, HasSum (entry i j) ⟪u' i, v' j⟫_ℂ) :
    let α (x : X) (i j : Fin (q + 1)) : ℂ := forestInterpolation G (s x) (b i) (w j)
    let M (x : X) := Matrix.of fun i j => ⟪u i, v j⟫_ℂ * α x i j
    let N (x : X) := Matrix.of fun i j => ⟪u' i, v' j⟫_ℂ * α x i j
    let row (i j : Fin (q + 1)) (γ : Γ) := if γ = 0 then 0 else entry i j γ
    let value (k : TorusFirstStepMinorImageIndex Γ (q + 1)) (x : X) :=
      Sum.elim (fun _ => (M x).det) (fun p =>
        torusFirstStepIntegratedCofactor (M x) (N x) p.1.1 p.1.2 *
          (row p.1.1 p.1.2 p.2 * α x p.1.1 p.1.2)) k
    let wt : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun p => weight p.1.1 p.1.2 p.2)
    let cost (i j : Fin (q + 1)) :=
      (∏ k, R (i.succAbove k)) * ∏ k, S (j.succAbove k)
    let bound : TorusFirstStepMinorImageIndex Γ (q + 1) → ℝ :=
      Sum.elim (fun _ => (∏ i, R i) * ∏ j, S j) (fun p =>
        cost p.1.1 p.1.2 * (weight p.1.1 p.1.2 p.2 * ‖row p.1.1 p.1.2 p.2‖))
    let signed k := ∫ x, value k x ∂μ
    HasSum (fun k => if (torusFirstStepMinorClosing k : HexCoord ⧸ Γ) = 0
      then signed k else 0) (∫ x, (N x).det ∂μ) ∧
    HasSum (fun k => if torusFirstStepMinorClosing k = 0 then signed k else 0)
      (∫ x, (M x).det ∂μ) ∧
    Summable (fun k => wt k * ‖signed k‖) ∧ (∑' k, wt k * ‖signed k‖) ≤ ∑' k, bound k := by
  intro α M N row value wt cost bound signed
  let I := TorusFirstStepMinorImageIndex Γ (q + 1)
  let cor (x : X) (i j : Fin (q + 1)) := torusFirstStepIntegratedCofactor (M x) (N x) i j
  let mark (x : X) (i j : Fin (q + 1)) (γ : Γ) := cor x i j * (row i j γ * α x i j)
  let D := (Fin (q + 1) × Fin (q + 1)) × Γ
  let major (p : D) := cost p.1.1 p.1.2 * (weight p.1.1 p.1.2 p.2 * ‖row p.1.1 p.1.2 p.2‖)
  have hR i : 0 ≤ R i := (norm_nonneg _).trans (hu i)
  have hS j : 0 ≤ S j := (norm_nonneg _).trans (hv j)
  have hcost i j : 0 ≤ cost i j :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => hR _) (Finset.prod_nonneg fun _ _ => hS _)
  have hcut i j : Summable (fun γ => weight i j γ * ‖row i j γ‖) :=
    (hrow i j).of_nonneg_of_le
      (fun γ => mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg _)) fun γ => by
        by_cases h : γ = 0
        · simpa only [row, h, ite_true, norm_zero, mul_zero] using
            mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg (entry i j γ))
        · simp only [row, h, ite_false, le_refl]
  have hmajor : Summable major :=
    (summable_prod_of_nonneg (fun p : D => mul_nonneg (hcost _ _)
      (mul_nonneg (zero_le_one.trans (hw _ _ _)) (norm_nonneg _)))).2
      ⟨fun ij => (hcut ij.1 ij.2).mul_left (cost ij.1 ij.2), Summable.of_finite⟩
  have hbound : Summable bound := Summable.sum bound Summable.of_finite hmajor
  have hα i j : Continuous (fun x => α x i j) :=
    Complex.continuous_ofReal.comp ((continuous_forestInterpolation hG (b i) (w j)).comp hs)
  have hM : Continuous M := continuous_matrix fun _ _ => continuous_const.mul (hα _ _)
  have hN : Continuous N := continuous_matrix fun _ _ => continuous_const.mul (hα _ _)
  have hmeas (k : I) : AEStronglyMeasurable (value k) μ := by
    rcases k with p | ⟨⟨i, j⟩, γ⟩
    · exact hM.matrix_det.aestronglyMeasurable
    · exact (torusFirstStep_integratedCofactor_measurable μ M N hM hN i j).mul
        (continuous_const.mul (hα i j)).aestronglyMeasurable
  have hgram (x : X) (i j : Fin (q + 1)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖((M x + (t : ℂ) • (N x - M x)).submatrix i.succAbove j.succAbove).det‖ ≤ cost i j :=
    torusFirstStep_forestCofactor_le_of_slotGram G (s x) b w u v u' v' R S
      hu hv hu' hv' t ht i j
  have hcor x i j : ‖cor x i j‖ ≤ cost i j :=
    torusFirstStep_integratedCofactor_norm_le_at (M x) (N x) i j _ (fun t ht => hgram x i j t ht)
  have hαle x i j : ‖α x i j‖ ≤ 1 := by
    obtain ⟨F, hF, hFn⟩ := forestInterpolation_exists_unit_gram G (s x)
    change ‖(forestInterpolation G (s x) (b i) (w j) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, ← hF]
    simpa only [hFn, one_mul] using norm_inner_le_norm (F (b i)) (F (w j))
  have hMle x : ‖(M x).det‖ ≤ (∏ i, R i) * ∏ j, S j := by
    obtain ⟨F, hF, hFn⟩ := forestInterpolation_tensor_gram G (s x) (H := H)
    have he : M x = Matrix.of (fun i j => ⟪u i ⊗ₜ[ℂ] F (b i), v j ⊗ₜ[ℂ] F (w j)⟫_ℂ) := by
      ext i j
      exact (hF (b i) (w j) (u i) (v j)).symm
    rw [he]
    apply (gramHadamardNode (q + 1) _ _).trans
    simp only [hFn]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu i))
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun i _ => hR i)
  have habs x (k : I) : wt k * ‖value k x‖ ≤ bound k := by
    rcases k with p | ⟨⟨i, j⟩, γ⟩
    · simpa only [wt, value, bound, Sum.elim_inl, one_mul] using hMle x
    · change weight i j γ * ‖mark x i j γ‖ ≤ major ((i, j), γ)
      have hscale : ‖row i j γ‖ * ‖α x i j‖ ≤ ‖row i j γ‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hαle x i j)
      have h := mul_le_mul (hcor x i j) hscale (by positivity) (hcost i j)
      simpa only [mark, norm_mul, major, mul_left_comm (weight i j γ)] using
        mul_le_mul_of_nonneg_left h (zero_le_one.trans (hw i j γ))
  have hpoint x :
      HasSum (fun k => if (torusFirstStepMinorClosing k : HexCoord ⧸ Γ) = 0
        then value k x else 0) (N x).det ∧
      HasSum (fun k => if torusFirstStepMinorClosing k = 0 then value k x else 0) (M x).det := by
    let line i j γ := row i j γ * α x i j
    have htail i j : HasSum (row i j) (⟪u' i, v' j⟫_ℂ - ⟪u i, v j⟫_ℂ) := by
      have hm : Summable (fun γ => ‖row i j γ‖) :=
        (hcut i j).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ =>
          le_mul_of_one_le_left (norm_nonneg _) (hw i j γ)
      have h := (htotal i j).summable.tsum_eq_add_tsum_ite (0 : Γ)
      rw [(htotal i j).tsum_eq, hzero] at h
      apply hm.of_norm.hasSum_iff.mpr
      exact eq_sub_of_add_eq' h.symm
    have hline i j : HasSum (line i j) ((N x - M x) i j) := by
      simpa only [line, M, N, Matrix.sub_apply, Matrix.of_apply, sub_mul] using
        (htail i j).mul_right (α x i j)
    have hab i j : Summable (fun γ => ‖line i j γ‖) := by
      apply (hcut i j).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro γ
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hαle x i j)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (hw i j γ))
    let B := ∑ j : Fin (q + 1), ∑ i : Fin (q + 1), cost i j
    have hB i j : cost i j ≤ B := by
      calc
        _ ≤ ∑ k, cost k j := Finset.single_le_sum
          (f := fun k => cost k j) (fun k _ => hcost k j) (Finset.mem_univ i)
        _ ≤ B := Finset.single_le_sum (f := fun l => ∑ k, cost k l)
          (fun l _ => Finset.sum_nonneg (fun k _ => hcost k l)) (Finset.mem_univ j)
    have hdet := (torusFirstStep_markedMinor_imageSplit_of_gramBound (M x) (N x)
      line hab hline B (fun t ht i j => (hgram x i j t ht).trans (hB i j))).1
    have hsm i j : Summable (fun γ => weight i j γ * ‖mark x i j γ‖) :=
      ((hcut i j).mul_left (cost i j)).of_nonneg_of_le
        (fun γ => mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg _))
        (fun γ => habs x (.inr ((i, j), γ)))
    have H := torusFirstStep_minorClosing_hasSum_of_markedRows (M x).det (N x).det
      (mark x) weight _ hw (fun i j => by simp [mark, row]) hdet hsm le_rfl
    exact ⟨H.1, H.2.1⟩
  have hwt (k : I) : 1 ≤ wt k := by
    rcases k with p | ⟨⟨i, j⟩, γ⟩
    · exact le_rfl
    · exact hw i j γ
  have HE := torusFirstStep_closingImage_hasSum_integral μ
    (fun k => (torusFirstStepMinorClosing k : HexCoord ⧸ Γ) = 0) value
    (fun x => (N x).det) bound wt hwt hmeas
    (fun k => Filter.Eventually.of_forall fun x => habs x k) hbound
    (Filter.Eventually.of_forall fun x => (hpoint x).1.congr_fun fun k => by
      by_cases hk : (torusFirstStepMinorClosing k : HexCoord ⧸ Γ) = 0 <;> simp [hk])
  have HP := torusFirstStep_closingImage_hasSum_integral μ
    (fun k => torusFirstStepMinorClosing k = 0) value
    (fun x => (M x).det) bound wt hwt hmeas
    (fun k => Filter.Eventually.of_forall fun x => habs x k) hbound
    (Filter.Eventually.of_forall fun x => (hpoint x).2.congr_fun fun k => by
      by_cases hk : torusFirstStepMinorClosing k = 0 <;> simp [hk])
  refine ⟨HE.1.congr_fun (fun k => ?_), HP.1.congr_fun (fun k => ?_), HE.2⟩
  · by_cases hk : (torusFirstStepMinorClosing k : HexCoord ⧸ Γ) = 0 <;> simp [hk, signed]
  · by_cases hk : torusFirstStepMinorClosing k = 0 <;> simp [hk, signed]

end TiltedIsing.Impl.RG

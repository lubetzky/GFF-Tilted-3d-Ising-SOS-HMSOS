-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestLinear
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarProductConvolution
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitPinning
import Mathlib.Tactic

/-! # Signed source projection for tested quadratic scalars -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem permuted_testNorm_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :
    referenceUV_torusScalarTestNorm L F ((μ.map (fun x => x ∘ p.sumCongr t)).map
      (referenceUV_torusScalarDisplacement L)) ≤
      referenceUV_torusScalarTestNorm L F (μ.map (referenceUV_torusScalarDisplacement L)) := by
  let X := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let D := referenceUV_torusScalarDisplacement L
  let P (x : X) := x ∘ p.sumCongr t
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  rw [referenceUV_vectorMeasure_map_comp μ P D hP hD]
  have hchoice (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  have hne : t 0 ≠ t 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (t.injective he)
  have hcases : (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 0) := by
    rcases hchoice (t 0) with h₀ | h₀ <;> rcases hchoice (t 1) with h₁ | h₁
    · exact (hne (h₀.trans h₁.symm)).elim
    · exact Or.inl ⟨h₀,h₁⟩
    · exact Or.inr ⟨h₀,h₁⟩
    · exact (hne (h₀.trans h₁.symm)).elim
  rcases hcases with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have he : D ∘ P = D := by
      funext x
      simp [Function.comp_apply, D, P, referenceUV_torusScalarDisplacement, h₀, h₁]
    rw [he]
  · have he : D ∘ P = Neg.neg ∘ D := by
      funext x
      let Q := referenceUV_toSquareTorus L
      change Q (x (.inr (t 1))-x (.inr (t 0))) = -Q (x (.inr 1)-x (.inr 0))
      rw [h₀,h₁]
      change Q (x (.inr 0)-x (.inr 1)) = Q (-(x (.inr 1)-x (.inr 0)))
      rw [neg_sub]
    rw [he, ← referenceUV_vectorMeasure_map_comp μ D Neg.neg hD measurable_neg]
    exact referenceUV_torusScalarTestNorm_map_neg_le L F hF _

/-- The averaged scalar projection preserves a uniform tested
bound on the ordered measures, including after taking a cutoff difference. -/
theorem referenceUV_torusScalarTestNorm_project_le
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (hF : Continuous F)
    (W : (Fin 2 → Bool) → (Fin 0 → Bool × Bool) → (Fin 0 ⊕ Fin 2) →
      VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (E : ℝ≥0∞) (hfinite : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (hW : ∀ χ α j, referenceUV_torusScalarTestNorm L F
      ((W χ α j).map (referenceUV_torusScalarDisplacement L)) ≤ E)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    referenceUV_torusScalarTestNorm L F
      ((referenceUV_symmetrizeCoefficient W χ α j).map (referenceUV_torusScalarDisplacement L)) ≤ E := by
  classical
  let D := referenceUV_torusScalarDisplacement L
  let M (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :=
    ((W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t)).map D
  have hf p t : IsFiniteMeasure (M p t).variation := by
    unfold M
    have := hfinite (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
    infer_instance
  have hf' p : IsFiniteMeasure (∑ t, M p t).variation := by
    have : IsFiniteMeasure (∑ t : Equiv.Perm (Fin 2), (M p t).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun t _ => (hf p t).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  have h (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :
      referenceUV_torusScalarTestNorm L F (M p t) ≤ E := by
    have := hfinite (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
    exact (permuted_testNorm_le L F hF _ p t).trans (hW _ _ _)
  have hs (p : Equiv.Perm (Fin 0)) : (p.sign : ℂ) = 1 := by
    rw [Subsingleton.elim p 1, Equiv.Perm.sign_one]
    simp
  have hc : ((↑(0 : ℕ).factorial : ℂ) * ↑(2 : ℕ).factorial)⁻¹ = (2 : ℂ)⁻¹ := by norm_num [Nat.factorial]
  unfold referenceUV_symmetrizeCoefficient
  have hsum {ι : Type} [Fintype ι] (U : ι → VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :
      (∑ i, U i).map D = ∑ i, (U i).map D := map_sum (VectorMeasure.mapGm D) U Finset.univ
  simp only [VectorMeasure.map_smul, hs, one_smul, hc]
  let U (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :=
    (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t)
  change referenceUV_torusScalarTestNorm L F ((2 : ℂ)⁻¹ • ((∑ p, ∑ t, U p t).map D)) ≤ E
  rw [hsum]
  simp_rw [hsum]
  change referenceUV_torusScalarTestNorm L F ((2 : ℂ)⁻¹ • (∑ p, ∑ t, M p t)) ≤ E
  have hcoeff (Z : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
      (2 : ℂ)⁻¹ • Z = (2 : ℝ)⁻¹ • Z := by
    ext U hU
    simp only [VectorMeasure.smul_apply, Complex.real_smul]
    norm_num
  rw [hcoeff, referenceUV_torusScalarTestNorm_real_smul]
  have hb := referenceUV_torusScalarTestNorm_finsetSum_le L F hF Finset.univ
    (fun p => ∑ t, M p t) (fun p _ => hf' p)
  have hq (p : Equiv.Perm (Fin 0)) := referenceUV_torusScalarTestNorm_finsetSum_le L F hF Finset.univ
    (M p) (fun t _ => hf p t)
  calc
    _ ≤ ENNReal.ofReal |(2 : ℝ)⁻¹| * ∑ _ : Equiv.Perm (Fin 0), ∑ _ : Equiv.Perm (Fin 2), E :=
      mul_le_mul' le_rfl (hb.trans (Finset.sum_le_sum fun p _ =>
        (hq p).trans (Finset.sum_le_sum fun t _ => h p t)))
    _ = _ := by
      rw [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_zero, Nat.factorial_two, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.RG

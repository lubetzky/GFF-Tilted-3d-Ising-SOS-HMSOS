-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAllocatedRows
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction

/-! # Counting the exact outgoing label assignments -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

/-- The two- and four-field coordinates see only bijections of their
emitted occurrences with the specified output generators. The output
mass of one fixed assignment has no factor depending on the grid size. -/
theorem torusFieldOutgoingAssignment_norm_le
    {d t : ℕ} (v : Fin t → GeneratorSpace d) (label : Fin t → Fin (2*d))
    (U : Finset (Fin (2*d))) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ j, ‖v j (label j)‖ ≤ K) :
    ‖(∏ j, v j (label j)) * (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))‖ ≤
      if Function.Injective label ∧ U = Finset.univ.image label
        then K^U.card else 0 := by
  have hlabel : (fun j => (Pi.single (label j) 1 : GeneratorSpace d)) =
      (Pi.basisFun ℂ (Fin (2*d))) ∘ label := by
    funext j
    simp [Pi.basisFun_apply]
  rw [hlabel]
  by_cases hinj : Function.Injective label
  · by_cases he : U = Finset.univ.image label
    · have hc : U.card = t := by rw [he, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [if_pos ⟨hinj,he⟩, hc, norm_mul, norm_prod]
      have hm := firstTreeExternalBasisWord_coord_norm label U
      rw [if_pos he] at hm
      refine (mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hm).trans ?_
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (g := fun _ => K) (fun j (_ : j ∈ Finset.univ) => norm_nonneg (v j (label j)))
          (fun j _ => hv j))
    · rw [if_neg (fun h => he h.2), norm_mul]
      have hm := firstTreeExternalBasisWord_coord_norm label U
      rw [ite_eq_right he] at hm
      rw [norm_le_zero_iff.mp hm, norm_zero, mul_zero]
  · rw [if_neg (fun h => hinj h.1)]
    have hz : ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2*d))) ∘ label) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _ (fun h => hinj (Function.Injective.of_comp h))
    rw [hz, map_zero, mul_zero, norm_zero]

/-- The absolute emitted mass at output degree `n` has the
`n!` choices of the output labels. This bound is used before the
summation of contractions, for a fixed choice of the emitted slots. -/
theorem torusFieldOutgoingAssignment_sum_norm_le
    {d t : ℕ} (v : Fin t → GeneratorSpace d)
    (U : Finset (Fin (2*d))) {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ j i, i ∈ U → ‖v j i‖ ≤ K) :
    (∑ label : Fin t → Fin (2*d), ‖(∏ j, v j (label j)) * (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))‖) ≤ (U.card.factorial : ℝ) * K^U.card := by
  let n := U.card
  let g : Fin n → Fin (2*d) := Subtype.val ∘ (U.orderIsoOfFin rfl).toEquiv
  have hg : Function.Injective g := Subtype.val_injective.comp (U.orderIsoOfFin rfl).toEquiv.injective
  have hU : Finset.univ.image g = U := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ ((U.orderIsoOfFin rfl) i).property,
      fun h => ⟨(U.orderIsoOfFin rfl).symm ⟨x,h⟩, congrArg Subtype.val ((U.orderIsoOfFin rfl).apply_symm_apply _)⟩⟩
  let term (label : Fin t → Fin (2*d)) :=
    (∏ j, v j (label j)) * (monomialBasis d).coord (Finset.univ.image g)
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))
  have hlabel (label : Fin t → Fin (2*d)) (hz : (monomialBasis d).coord (Finset.univ.image g)
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1)) = 0) :
      (‖term label‖ : ℂ) = 0 := by rw [show term label = 0 by unfold term; rw [hz, mul_zero], norm_zero, Complex.ofReal_zero]
  have hsum := sum_labels_eq_sum_perm g hg (fun label => (‖term label‖ : ℂ)) hlabel
  have hsum' := congrArg Complex.re hsum
  simp only [Complex.re_sum, Complex.ofReal_re] at hsum'
  have hmass : (∑ label : Fin t → Fin (2*d), ‖(∏ j, v j (label j)) * (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (label j) 1))‖) =
      ∑ σ : Fin t ≃ Fin n, ‖term (g ∘ σ)‖ := by
    simpa only [term, hU] using hsum'
  rw [hmass]
  have ht (σ : Fin t ≃ Fin n) : ‖term (g ∘ σ)‖ ≤ K^U.card := by
    have hmem (j : Fin t) : g (σ j) ∈ U := by
      rw [← hU]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h := torusFieldOutgoingAssignment_norm_le v (g ∘ σ) U hK (fun j => hv j _ (hmem j))
    have h' : (if Function.Injective (g ∘ σ) ∧ U = Finset.univ.image (g ∘ σ)
      then K^U.card else 0) ≤ K^U.card := by
      split
      · exact le_rfl
      · exact pow_nonneg hK _
    simpa only [term,hU] using h.trans h'
  calc
    _ ≤ ∑ _ : Fin t ≃ Fin n, K^U.card := Finset.sum_le_sum fun σ _ => ht σ
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hK _)
      by_cases h : t = n
      · subst t
        rw [Fintype.card_perm, Fintype.card_fin]
      · let _ : IsEmpty (Fin t ≃ Fin n) :=
          ⟨fun σ => h (by simpa only [Fintype.card_fin] using Fintype.card_congr σ)⟩
        simp

end TiltedIsing.Impl.RG.Packet3


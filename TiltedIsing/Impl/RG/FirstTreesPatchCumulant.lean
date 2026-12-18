-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesAllChoices
public import TiltedIsing.Impl.RG.FirstTreesPatchProducts
public import TiltedIsing.Impl.RG.FirstTreesVertexWeights
import Mathlib.Tactic

/-! # Finite actual transformed-fat cumulants and their node envelopes

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Complete vertices are the exterior
products of the actual white rows and selected-matrix black columns,
with their actual coefficient/determinant weights. The estimate sums
all output coefficients and all fast/external choices.
-/

@[expose] public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Fast plus external at an actual white row or transformed black column. -/
noncomputable def firstTreePatchFullVector {n : V → ℕ} {d : ℕ}
    (e : FirstTreePatchLabel n → GeneratorSpace d) (x : FirstTreePatchLabel n) :
    GeneratorSpace (Fintype.card (Σ i : V, Fin (n i))) × GeneratorSpace d :=
  (if x.2 then blackVector ((firstTreePatchEnum n).symm x.1)
    else whiteVector ((firstTreePatchEnum n).symm x.1),e x)

/-- The complete transformed monomial, retaining the ordered two blocks. -/
noncomputable def firstTreePatchFullInput {n : V → ℕ} {d : ℕ}
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) :
    GaussianExternalAlgebra (Fintype.card (Σ i : V, Fin (n i))) d :=
  ExteriorAlgebra.ιMulti ℂ (n v)
    (fun j => firstTreePatchFullVector e (⟨v,j⟩,true)) *
  ExteriorAlgebra.ιMulti ℂ (n v)
    (fun j => firstTreePatchFullVector e (⟨v,j⟩,false))

/-- Exact occurrence representation of each complete transformed input. -/
theorem firstTreePatchFullInput_insertion {n : V → ℕ} {d : ℕ}
    (e : FirstTreePatchLabel n → GeneratorSpace d) :
    (firstTreeInputWordFamily (firstTreePatchWord n)).insertion
      (firstTreeOriginalFastVectors
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2)
        (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) +
        (fun j => (0,e (firstTreeInputSlotLabel (firstTreePatchWord n) j)))) =
      firstTreePatchFullInput e := by
  have hv : (firstTreeOriginalFastVectors
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2)
        (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) +
        (fun j => (0,e (firstTreeInputSlotLabel (firstTreePatchWord n) j)))) =
      firstTreePatchFullVector e ∘ firstTreeInputSlotLabel (firstTreePatchWord n) := by
    funext j
    simp [firstTreeOriginalFastVectors,firstTreePatchFullVector,firstTreePatchSlotIndex]
  rw [hv]
  funext v
  rw [firstTreeInputWordFamily_insertion]
  simp [firstTreePatchWord,firstTreePatchFullInput,ExteriorAlgebra.ιMulti_apply,
    Function.comp_def]

/-- The connected coefficient is taken from the actual normalized
Berezin cumulant of the weighted transformed complete vertices. -/
noncomputable def firstTreePatchCumulant {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (coefficient : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d) : Algebra d :=
  gaussianCovarianceJointCumulant (firstTreePatchCovariance S D)
    (fun v => (coefficient v/(selectedPatchMatrix (S v) D.weights).det) •
      firstTreePatchFullInput e v)

/-- Actual finite cumulants satisfy the product of padded node
envelopes times the labelled support-tree sum. External vectors are
estimated in their own output coordinates before their leg budgets
are used. No per-choice Gram or support hypotheses remain. -/
theorem firstTreePatchCumulant_envelope_bound {r : ℕ} {n t : Fin (r+1) → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (coefficient : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (hleg : ∀ x, (∑ j : Fin (2*d), ‖e x j‖) ≤
      firstTreePatchExternalBudget S D ζ radius a c x) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖(monomialBasis d).coord U (firstTreePatchCumulant S D coefficient e)‖) ≤
      ENNReal.ofReal (∏ v,
        firstTreePaddedPatchEnvelope (S v) D ζ radius a c (coefficient v) W B) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstTreeFastEndpointEdges D a)
            (firstTreePatchSupport (S (firstTreeLabelledParent T j)))
            (firstTreePatchSupport (S j.succ)) := by
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour := fun j => (label j).2
  let idx := firstTreePatchSlotIndex n
  let u := fun j => W (firstTreePatchRows S (idx j))
  let v := fun j => B (firstTreePatchForms S D (idx j))
  let position := fun j => firstTreePatchLabelPosition S (label j)
  let ext := fun j => firstTreePatchExternalBudget S D ζ radius a c (label j)
  have hcov (i j) (hi : colour i = true) (hj : colour j = false) :
      ENNReal.ofReal ‖firstTreePatchCovariance S D (idx i) (idx j)‖ ≤
        firstTreePatchEdges D a (position i) (position j) := by
    dsimp [firstTreePatchCovariance,firstTreeFastCovariance,firstTreePatchForms,
      firstTreePatchRows,idx,firstTreePatchSlotIndex]
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    simpa only [position,firstTreePatchLabelPosition,colour,hi,hj,
      Bool.false_eq_true,ite_true,ite_false,label] using
      firstTreePatchCovariance_edge (S (label j).1.1) D a ha (label j).1.2
        (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2)
  have hbudget (j) : 0 ≤ ext j := by
    unfold ext firstTreePatchExternalBudget
    split_ifs
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hc _
  have hbound := firstTreeAllChoices_weighted_support_bound
    (firstTreePatchCovariance S D) (firstTreeInputWordFamily words) colour idx idx
    (e ∘ label) u v (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j _ _ => hgram.1 _ _) position
    (fun i => firstTreePatchSupport (S i)) (firstTreePatchEdges D a)
    (firstTreePatchEdges_symm D a) (firstTreePatchSlotPosition_injOn S true)
    (firstTreePatchSlotPosition_injOn S false) (firstTreePatchSlotPosition_mem S)
    hcov (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => 1) ext hbudget (fun E h f => by simp)
    (fun j => by simpa only [Function.comp_apply,mul_one] using hleg (label j))
    (fun j => Finset.sum_nonneg (fun x hx => by simp))
  simp only [mul_one] at hbound
  dsimp only [words,colour,idx,label,Function.comp_apply] at hbound
  rw [firstTreePatchFullInput_insertion e] at hbound
  let A := ∏ v, ‖coefficient v/(selectedPatchMatrix (S v) D.weights).det‖
  have hA : 0 ≤ A := Finset.prod_nonneg (fun i hi => norm_nonneg _)
  have heq (U : Finset (Fin (2*d))) :
      ENNReal.ofReal ‖(monomialBasis d).coord U (firstTreePatchCumulant S D coefficient e)‖ =
        ENNReal.ofReal A * ENNReal.ofReal
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
            (firstTreePatchCovariance S D) (firstTreePatchFullInput e))‖ := by
    rw [firstTreePatchCumulant,firstTreeCovarianceCumulant_smul_inputs,map_smul,norm_smul,
      norm_prod,ENNReal.ofReal_mul (by positivity)]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hbound (bot_le : 0 ≤ ENNReal.ofReal A)).trans_eq
  rw [← mul_assoc,← ENNReal.ofReal_mul hA,
    firstTreePatchEnvelope_product S D ζ radius a c coefficient W B]
  rfl

end TiltedIsing.Impl.RG

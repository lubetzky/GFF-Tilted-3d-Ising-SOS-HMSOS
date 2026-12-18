-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
public import TiltedIsing.Impl.RG.FirstStepFamilySpatial
public import TiltedIsing.Impl.RG.FirstTreesAllChoices
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
public import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot

import Mathlib.Tactic

/-!
# The unmarked and input-rooted bounds of the moving mixed-source series

Step 5 of the proof of Proposition 5.12 [`st:first-trees`] (the first-step tree estimate, "Root at an external occurrence (or at an input site for the constant coefficient)"), Theorem 5.13 [`thm:bulk-first-step`] (eq. (5.10) [`eq:source-marked-norm`]) and Lemma 5.27 [`lem:moving-first-integration`] (the moving fast
covariance). The source-dependent coefficient of the empty support (`S = ∅`, the
source constant `C(A) - C(0)`) has no output field, so the output-rooted marked
bound (`firstStepFamilySourceCombinedSeries_marked_bound_of_rooted_bound`) does
not apply to it. Every tuple contributing to a source-dependent coefficient has
an input meeting a source edge; rooting at that input (Step 5 of the proof of Proposition 5.12 [`st:first-trees`], the
volume factor of the fixed step, here the finite support of the source) gives a
bound by the input-rooted tree series of the family criterion.

This file is the family analogue of `FirstTreesSeparateEnvelope`,
`FirstTreesCanonicalUnmarked` and `FirstTreesCanonicalVolume`:

* `firstStepFamilyPatchCumulant_separateEnvelope_bound`: all external
  coefficients (including `U = ∅`) of one actual transformed family cumulant;
* `firstStepFamilySourceCombinedCumulant_unmarked_bound`: the same for the
  original mixed-source cumulant, by the padded tuple weight of the criterion;
* `firstStepFamilySourceCombinedSeries_inputRooted_bound`: the sum over all
  tuples having an input that meets a finite vertex set `X` is at most
  `|X| · δ` when the rooted tree series is at most `δ`.

All three are PROVEN (conditional helpers in the sense that their premises are
the finite comparison inputs — Gram representation, determinants, rooted
series bound — which the family criterion supplies).
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- **All external coefficients of the actual family patch cumulant** (PROVEN):
the product of padded node envelopes times the labelled support-tree sum, with
the empty coefficient retained (family analogue of
`firstTreePatchCumulant_separateEnvelope_bound`). -/
theorem firstStepFamilyPatchCumulant_separateEnvelope_bound {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (coefficient : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (hleg : ∀ x, (∑ j : Fin (2*d), ‖e x j‖) ≤
      firstStepFamilyPatchExternalBudget S D member c x) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant S D member coefficient e)‖) ≤
      ENNReal.ofReal (∏ v,
        firstStepFamilyPaddedPatchEnvelope D member (S v) c (coefficient v) W B) *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (firstStepFamilyEndpointEdges D a)
            (firstTreePatchSupport (S (firstTreeLabelledParent T j)))
            (firstTreePatchSupport (S j.succ)) := by
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour := fun j => (label j).2
  let idx := firstTreePatchSlotIndex n
  let u := fun j => W (firstTreePatchRows S (idx j))
  let v := fun j => B (firstStepFamilyPatchForms S D (idx j))
  let position := fun j => firstTreePatchLabelPosition S (label j)
  let ext := fun j => firstStepFamilyPatchExternalBudget S D member c (label j)
  have hcov (i j) (hi : colour i = true) (hj : colour j = false) :
      ENNReal.ofReal ‖firstStepFamilyPatchCovariance S D member (idx i) (idx j)‖ ≤
        firstStepFamilyPatchEdges D a (position i) (position j) := by
    change (label i).2 = true at hi
    change (label j).2 = false at hj
    have hedge := firstStepFamilyPatchCovariance_weighted_edge (S (label j).1.1) D member a
      (label j).1.2 (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2) 0 0
    have hpi : position i = firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2 := by
      simp only [position, firstTreePatchLabelPosition, hi, ite_true]
    have hpj : position j = firstTreePatchBlackPosition (S (label j).1.1) (label j).1.2 := by
      simp only [position, firstTreePatchLabelPosition, hj, Bool.false_eq_true, ite_false]
    rw [hpi, hpj]
    dsimp only [firstStepFamilyPatchCovariance, firstStepFamilyPatchForms,
      firstTreePatchRows, idx, firstTreePatchSlotIndex] at ⊢
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change ENNReal.ofReal ‖firstStepFamilyCovariance D.covariance D.weights member
      (firstNodePatchForm (S (label j).1.1) D.weights (label j).1.2)
      (firstTreePatchWhitePosition (S (label i).1.1) (label i).1.2).1‖ ≤ _
    refine le_trans ?_ hedge
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg ha (by unfold occurrenceEdgeCost; positivity)))
  have hbudget (j) : 0 ≤ ext j := by
    unfold ext firstStepFamilyPatchExternalBudget
    split_ifs
    · exact firstStepFamilyWhiteCost_nonneg D member c hc
    · exact firstStepFamilyBlackCost_nonneg D member _ c hc _
  have hbound := firstTreeAllChoices_weighted_support_bound
    (firstStepFamilyPatchCovariance S D member) (firstTreeInputWordFamily words) colour idx idx
    (e ∘ label) u v (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))
    (fun i j _ _ => hgram.1 _ _) position
    (fun i => firstTreePatchSupport (S i)) (firstStepFamilyPatchEdges D a)
    (firstStepFamilyPatchEdges_symm D a) (firstTreePatchSlotPosition_injOn S true)
    (firstTreePatchSlotPosition_injOn S false) (firstTreePatchSlotPosition_mem S)
    hcov (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => 1) ext hbudget (fun E h f => by simp)
    (fun j => by simpa only [Function.comp_apply, mul_one] using hleg (label j))
    (fun j => Finset.sum_nonneg (fun x hx => by simp))
  simp only [mul_one] at hbound
  dsimp only [words, colour, idx, label, Function.comp_apply] at hbound
  rw [firstTreePatchFullInput_insertion e] at hbound
  let A := ∏ v, ‖coefficient v/(selectedPatchMatrix (S v) D.weights).det‖
  have hA : 0 ≤ A := Finset.prod_nonneg (fun i hi => norm_nonneg _)
  have heq (U : Finset (Fin (2*d))) :
      ENNReal.ofReal ‖(monomialBasis d).coord U
          (firstStepFamilyPatchCumulant S D member coefficient e)‖ =
        ENNReal.ofReal A * ENNReal.ofReal
          ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
            (firstStepFamilyPatchCovariance S D member) (firstTreePatchFullInput e))‖ := by
    rw [firstStepFamilyPatchCumulant, firstTreeCovarianceCumulant_smul_inputs, map_smul,
      norm_smul, norm_prod, ENNReal.ofReal_mul (by positivity)]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hbound (bot_le : 0 ≤ ENNReal.ofReal A)).trans_eq
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA,
    firstStepFamilyPatchEnvelope_product S D member c coefficient W B]
  rfl

/-- **All external coefficients of the original mixed-source family cumulant**
(PROVEN): bounded by the padded tuple weight with the spatial activity and edges
of the family criterion (the empty coefficient included). -/
theorem firstStepFamilySourceCombinedCumulant_unmarked_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D member c site
        (input ∘ p) (coefficient ∘ p))‖) ≤
      firstTreePatternTupleWeight
        (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
          firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
        (firstStepFamilyEndpointEdges D (2*a)) p := by
  simp_rw [firstStepFamilySourceCombinedCumulant_coordinate_norm L T D member c site (input ∘ p)
    (coefficient ∘ p) hdet]
  let S := fun v => (firstSourceCombinedData L T (input (p v))).2.2
  have hleg (x : FirstTreePatchLabel (fun v => (firstSourceCombinedData L T (input (p v))).1)) :
      (∑ j : Fin (2*d), ‖firstStepFamilyPatchConvolutionVector S D member c site x j‖) ≤
        firstStepFamilyPatchExternalBudget S D member (2*Real.exp 1*c) x := by
    have h := firstStepFamilyPatchConvolutionVector_weighted_budget S D member 0 c hn le_rfl hn
      hc hs site hinj x
    have h2 := firstStepFamilyPatchExternalBudget_enlarge S D member 0 c hc zero_le_one x
    simp only [zero_mul, Real.exp_zero, mul_one] at h h2
    exact h.trans h2
  have hb := firstStepFamilyPatchCumulant_separateEnvelope_bound S D member (2*a)
    (2*Real.exp 1*c) (by positivity) (by positivity) (coefficient ∘ p)
    (firstStepFamilyPatchConvolutionVector S D member c site) Cg u₀ W B hgram hleg
  apply hb.trans
  have hsupp (v : Fin (r+1)) : firstTreePatchSupport (S v) =
      (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image
        firstTreePatchVertexEquiv := firstSourceCombinedPattern_support L T (input (p v))
  simp only [hsupp]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T' _
  refine mul_le_mul_of_nonneg_right ?_ bot_le
  have hE (v : Fin (r+1)) : 0 ≤ firstStepFamilyPaddedPatchEnvelope D member (S v)
      (2*Real.exp 1*c) ((coefficient ∘ p) v) W B :=
    firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _ (by positivity) _ _ _
  rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => hE v)]
  apply Finset.prod_le_prod'
  intro v _
  unfold firstStepFamilySourceCombinedSpatialActivity
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_right (hE v) (Real.one_le_exp (by positivity))

/-- **The input-rooted bound** (PROVEN): the coefficients of all tuples having an
input whose support meets the finite vertex set `X` — every external
coefficient, the empty one included — sum to at most `|X| δ` when the rooted
pattern-tree series of the criterion is at most `δ` (Step 5 of the proof of Proposition 5.12 [`st:first-trees`], rooted at
an input instead of an output). -/
theorem firstStepFamilySourceCombinedSeries_inputRooted_bound
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (X : Finset HexVertex) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : P => (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image
        firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
      (firstStepFamilyEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P,
      if ∃ v, ∃ x ∈ X, x ∈ (rgPlanarPatternSupportFinset
          (firstSourceCombinedPattern (input (i.2 v)))).image firstTreePatchVertexEquiv then
        ∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
          (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i)‖
      else 0) ≤ (X.card : ℝ≥0∞) * δ := by
  set support := fun p : P => (rgPlanarPatternSupportFinset
    (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv with hsupport
  set activity := firstStepFamilySourceCombinedSpatialActivity input L T D member a c
    coefficient W B with hactivity
  set k := firstStepFamilyEndpointEdges D (2*a) with hkdef
  have hk : ∀ x y, k x y = k y x := firstStepFamilyEndpointEdges_symm D (2*a)
  set mark : P → ℝ≥0∞ := fun q => ∑ x ∈ X, if x ∈ support q then 1 else 0 with hmark
  have hterm (r : ℕ) (p : Fin (r+1) → P) :
      (if ∃ v, ∃ x ∈ X, x ∈ support (p v) then
        ∑ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
          (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site ⟨r, p⟩)‖
      else 0) ≤
        firstTreePatternTupleWeight support activity k p * (∑ v, mark (p v)) *
          (((r+1).factorial : ℝ≥0∞))⁻¹ := by
    split_ifs with h
    · obtain ⟨v, x, hx, hxv⟩ := h
      have h1 : (1 : ℝ≥0∞) ≤ ∑ v, mark (p v) := by
        have hm : (1 : ℝ≥0∞) ≤ mark (p v) := by
          have hs1 := Finset.single_le_sum
            (f := fun y => if y ∈ support (p v) then (1 : ℝ≥0∞) else 0)
            (fun _ _ => bot_le) hx
          simpa only [hxv, ite_true, hmark] using hs1
        exact hm.trans (Finset.single_le_sum (f := fun v => mark (p v)) (fun _ _ => bot_le)
          (Finset.mem_univ v))
      have heq : ∀ U : Finset (Fin (2*d)), ENNReal.ofReal ‖(monomialBasis d).coord U
          (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site ⟨r, p⟩)‖ =
          ENNReal.ofReal ‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D
            member c site (input ∘ p) (coefficient ∘ p))‖ * (((r+1).factorial : ℝ≥0∞))⁻¹ := by
        intro U
        rw [firstStepFamilySourceCombinedSeriesTerm, map_smul, smul_eq_mul, norm_mul, norm_inv,
          Complex.norm_natCast, mul_comm, ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      simp_rw [heq]
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      calc _ ≤ firstTreePatternTupleWeight support activity k p :=
            firstStepFamilySourceCombinedCumulant_unmarked_bound input L T D member a c ha hn hc
              hs site hinj Cg u₀ W B hgram p coefficient (fun v => hdet (p v))
        _ = firstTreePatternTupleWeight support activity k p * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 bot_le
    · exact bot_le
  rw [ENNReal.tsum_sigma']
  -- the parent terms at a root of the first input
  have hpt (r : ℕ) (p : Fin (r+1) → P) :
      firstTreePatternTupleWeight support activity k p * mark (p 0) =
        ∑ x ∈ X, ∑ T' : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          firstTreePatternParentTerm (firstTreeLabelledParent T') support activity k x p := by
    rw [hmark]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold firstTreePatternTupleWeight
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T' _ => ?_
    simp only [firstTreePatternParentTerm, firstTreePatternUnrootedTerm]
    split_ifs <;> simp
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → P,
        firstTreePatternTupleWeight support activity k p * (∑ v, mark (p v)) *
          (((r+1).factorial : ℝ≥0∞))⁻¹ :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun p => hterm r p
    _ = ∑' r : ℕ, (∑' p : Fin (r+1) → P,
        firstTreePatternTupleWeight support activity k p * mark (p 0)) / (r.factorial : ℝ≥0∞) := by
      congr 1
      funext r
      rw [← firstTreePatternMarkedInput_factorial support activity k hk mark, div_eq_mul_inv,
        ENNReal.tsum_mul_right]
    _ = ∑ x ∈ X, firstTreePatternSeries support activity k x := by
      unfold firstTreePatternSeries
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      congr 1
      funext r
      simp_rw [hpt, div_eq_mul_inv]
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), tsum_fintype]
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := X) (fun x _ => hrooted x)

end TiltedIsing.Impl.RG

/-!
## `firstStepFamilySourceCombinedSeries_inputRooted_bound` (PROVEN)

```lean
theorem firstStepFamilySourceCombinedSeries_inputRooted_bound
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L T D member) (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent) (hc : 0 ≤ c)
    (hs : Summable …) {d} (site) (hinj : Function.Injective site) (Cg u₀ W B)
    (hgram : FirstStepFamilyGramRepresentation …) (hdet : ∀ p, coefficient p ≠ 0 → det ≠ 0)
    (X : Finset HexVertex) (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries support activity (firstStepFamilyEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i, if ∃ v, ∃ x ∈ X, x ∈ support (i.2 v) then
        ∑ U, ENNReal.ofReal ‖coord U (firstStepFamilySourceCombinedSeriesTerm … i)‖ else 0)
      ≤ X.card * δ
```

* Source: Step 5 of the proof of Proposition 5.12 [`st:first-trees`] (tree estimate with the empty external coefficient
  retained; rooting at an input gives one volume factor), used here with the
  finite source support `X` in place of a window. A conditional helper: the
  premises (`hgram`, `hdet`, `hrooted`) are exactly the outputs of
  `firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs`
  (with `firstSourceCombinedPattern_support` for the support form).
* Constants: `δ` is the criterion's `M` (before `β`); the bound is linear in `|X|`.
* Ingredients: `firstStepFamilyPatchCumulant_separateEnvelope_bound` (family
  analogue of `firstTreePatchCumulant_separateEnvelope_bound`),
  `firstStepFamilySourceCombinedCumulant_unmarked_bound`,
  `firstTreePatternMarkedInput_factorial` (symmetrization: "some input meets `X`"
  costs `Σ_v`, cancelled by `(r+1)!/r!`).
-/

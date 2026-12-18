-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSeparateEnvelope
public import TiltedIsing.Impl.RG.FirstTreesCanonicalCumulants
import Mathlib.Tactic

/-! # All coefficients, including the empty set, of actual canonical inputs

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The unmarked finite comparison retains the empty
external coefficient and separates the edge exponent from the fixed
external budget. This is needed for rooting the constant term in space.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

theorem firstTreePatchExternalBudget_mono_cost
    {V : Type*} [Fintype V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius b : ℝ) {c c' : ℝ} (hcc : c ≤ c')
    (x : FirstTreePatchLabel n) :
    firstTreePatchExternalBudget S D ζ radius b c x ≤
      firstTreePatchExternalBudget S D ζ radius b c' x := by
  have hn (f : ℤ × ℤ → ℂ) : 0 ≤ firstIntegrationExternalWeightedL1 b f := by
    apply tsum_nonneg
    intro z
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  unfold firstTreePatchExternalBudget
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (hn _)) (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc (hn _)) (Real.sqrt_nonneg _)

/-- All external coefficients of one actual canonical cumulant obey the
same tuple weight used in the marked estimate. In particular this bound
does not discard the constant coefficient. -/
theorem firstTreeCanonicalCumulant_unmarked_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ)
    (radius nodeExponent a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ nodeExponent) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u₀ W B)
    (p : Fin (r+1) → FirstTreeCanonicalInput) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal
      ‖(monomialBasis d).coord U (firstTreeCanonicalCumulant Q L T D twist ζ radius c site p)‖) ≤
      firstTreePatternTupleWeight
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        (firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B)
        (firstTreeFastEndpointEdges D (2*a)) p := by
  let S := fun v => (firstTreeCanonicalInputData L T (p v)).2.2
  have hcc : c ≤ 2*Real.exp 1*c := by
    have he := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hbudget (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L T (p v)).1)) :
      (∑ j : Fin (2*d), ‖firstTreePatchConvolutionVector S D ζ radius c site x j‖) ≤
        firstTreePatchExternalBudget S D ζ radius nodeExponent (2*Real.exp 1*c) x := by
    apply (firstTreePatchConvolutionVector_budget S D ζ radius nodeExponent c hn hc site hinj
      hs (fun v i => (firstBalanceBlackKernel_weightedL1_le (S v) D.weights ζ
        (2*radius) i nodeExponent hn hs).1) x).trans
    exact firstTreePatchExternalBudget_mono_cost S D ζ radius nodeExponent hcc x
  have h := firstTreePatchCumulant_separateEnvelope_bound S D ζ radius (2*a) nodeExponent
    (2*Real.exp 1*c) (by positivity) (by positivity)
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v))
    (firstTreePatchConvolutionVector S D ζ radius c site) Cg u₀ W B hgram hbudget
  change _ ≤ _ at h
  apply h.trans
  let E := fun v => firstTreePaddedPatchEnvelope (S v) D ζ radius nodeExponent
    (2*Real.exp 1*c) (firstTreeCanonicalInputCoefficient Q D.weights twist (p v)) W B
  have hE (v) : 0 ≤ E v := firstTreePaddedPatchEnvelope_nonneg _ _ _ _ _ _
    (by positivity) _ _ _
  have hprod : ENNReal.ofReal (∏ v, E v) ≤
      ∏ v, firstTreeCanonicalNodeActivity Q L T D twist ζ radius nodeExponent a c W B (p v) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => hE v)]
    apply Finset.prod_le_prod
    intro v hv
    apply ENNReal.ofReal_le_ofReal
    exact le_mul_of_one_le_right (hE v) (Real.one_le_exp (by positivity))
  simp only [firstTreePatternTupleWeight,firstTreePatternUnrootedTerm,
    ← Finset.mul_sum,← firstTreeCanonicalInputData_support L T] at ⊢
  exact mul_le_mul_of_nonneg_right hprod bot_le

end TiltedIsing.Impl.RG

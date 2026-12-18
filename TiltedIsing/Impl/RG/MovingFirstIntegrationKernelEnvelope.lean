-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationTermContinuity
public import TiltedIsing.Impl.RG.FirstStepFamilyKernelBounds
import TiltedIsing.Impl.RG.MovingFirstIntegrationEndpointContinuityHelper
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointDiameter
import Mathlib.Tactic

/-! # Common envelopes for the actual moving first-step coefficients

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The envelope uses the family edge kernel, the common
external profile, and a common bound on the thin and fat activities. The
domination is termwise on labelled input tuples, so it passes continuity
to the sum even at parameters where many coefficients vanish.
-/

public section
open Classical Filter
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- At every nonempty monomial, the actual series is continuous if the
family's canonical tree activity has one summable rooted majorant.
All pointwise frozen-position estimates use the same profile. -/
theorem firstStepFamilyCanonicalSourceCoefficient_continuous_of_rootedEnvelope
    {ι : Type*} {Ξ : Type} [TopologicalSpace ι] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y₀ : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ)
    (a c Cg u : ℝ) (ha : 0 ≤ a) (hab : 2*a ≤ C.externalExponent)
    (haone : 2*a ≤ 1) (hc : 0 ≤ c)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (activity : FirstTreeCanonicalInput → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hactivity : ∀ y, ∃ W B,
      FirstStepFamilyGramRepresentation D.covariance D.weights y Cg u W B ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B p ≤ activity p)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      activity (firstStepFamilyEndpointEdges D (2*a)) x ≤ δ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (U : Finset (Fin (2*d))) (hU : U.Nonempty) :
    Continuous fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i) := by
  obtain ⟨root, hr⟩ := hU
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let output : Fin (2*d) → FieldOccurrence := fun j => (0, firstTreeOutputCoordinate site j)
  let k := firstStepFamilyEndpointEdges D (2*a)
  let mark := firstStepFamilyCommonRootLeg D.weights (D.externalKernel y₀)
    C.externalExponent (2*a) (output root)
  let M (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    2 * ((firstTreePatternTupleWeight support activity k i.2 *
      ∑ v, ∑ x ∈ support (i.2 v), mark x) / ((i.1 + 1).factorial : ℝ≥0∞))
  have hM : (∑' i, M i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2*a)))))
    · finiteness
    rw [ENNReal.tsum_sigma']
    simp only [M, ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
    exact mul_le_mul_of_nonneg_left
      (firstStepFamilyCommonOutputRootSeries_bound support activity k
        (firstStepFamilyEndpointEdges_symm D (2*a)) D.weights (D.externalKernel y₀)
        C.externalExponent (2*a) C.externalExponent_pos.le (D.external_summable y₀)
        (output root) δ hrooted) bot_le
  have hMfinite (i) : M i ≠ ∞ :=
    ne_top_of_le_ne_top hM (ENNReal.le_tsum i)
  apply movingFirstIntegration_uniformSeriesContinuous _ (fun i => (M i).toReal)
  · intro i
    exact firstStepFamilyCanonicalSourceSeriesTerm_continuous Q D y₀ hfast hext L T twist c site i U
  · exact ENNReal.summable_toReal hM
  · intro y i
    apply (ENNReal.ofReal_le_iff_le_toReal (hMfinite i)).mp
    rw [firstStepFamilyCanonicalSourceSeriesTerm_coordinate_norm Q L T D y twist c site hdet]
    obtain ⟨W, B, hgram, hA⟩ := hactivity y
    have hmem : output root ∈ U.image output := Finset.mem_image_of_mem output hr
    have hlength := (Real.sqrt_nonneg _).trans
      (initialEndpoint_stretchedDistance_le_support (U.image output)
        (output root) (output root) hmem hmem)
    have hcoord :
        ENNReal.ofReal ‖(monomialBasis d).coord U
          (firstStepFamilyCanonicalSeriesTerm Q L T D y twist c site i)‖ ≤
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSeriesTerm Q L T D y twist c site i) output a root := by
      apply le_trans ?_ (Finset.single_le_sum (f := fun V : Finset (Fin (2*d)) =>
        ENNReal.ofReal (if root ∈ V then ‖(monomialBasis d).coord V
          (firstStepFamilyCanonicalSeriesTerm Q L T D y twist c site i)‖ *
          Real.exp (a * anchoredTreeLength (V.image output)) else 0))
        (fun _ _ => bot_le) (Finset.mem_univ U))
      simp only [hr, ite_true]
      apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha hlength))
    apply hcoord.trans
    rcases i with ⟨r, p⟩
    rw [firstStepFamilyCanonicalSeriesTerm, firstTreeMarkedPolynomialNorm_factorial]
    have hb := firstStepFamilyCanonicalCumulant_spatial_bound Q L T D y twist a c
      ha C.externalExponent_pos.le hab haone hc (D.external_summable y) site hinj
      (fun _ => 0) root Cg u W B hgram p
    apply (ENNReal.div_le_div_right hb _).trans
    have hker : D.externalKernel y = D.externalKernel y₀ := by
      funext x
      rw [D.external_fourier, D.external_fourier, hext y]
    rw [hker]
    have ht : firstTreePatternTupleWeight support
        (firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B) k p ≤
        firstTreePatternTupleWeight support activity k p := by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      apply Finset.sum_le_sum
      intro T' _
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact Finset.prod_le_prod (fun j _ => hA (p j))
    let v : ℝ≥0∞ := ∑ j, ∑ x ∈ support (p j), mark x
    let f : ℝ≥0∞ := ((r+1).factorial : ℝ≥0∞)
    change (firstTreePatternTupleWeight support
      (firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B) k p * (2*v))/f ≤
        2*((firstTreePatternTupleWeight support activity k p * v)/f)
    refine (ENNReal.div_le_div_right (mul_le_mul_left ht (2*v)) f).trans_eq ?_
    simp only [div_eq_mul_inv]
    ac_rfl

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilyCanonicalSourceCoefficient_continuous_of_rootedEnvelope`

```lean
theorem firstStepFamilyCanonicalSourceCoefficient_continuous_of_rootedEnvelope
    {ι : Type*} {Ξ : Type} [TopologicalSpace ι] [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y₀ : ι)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (twist : Fin 3 → ℂ)
    (a c Cg u : ℝ) (ha : 0 ≤ a) (hab : 2*a ≤ C.externalExponent)
    (haone : 2*a ≤ 1) (hc : 0 ≤ c)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (activity : FirstTreeCanonicalInput → ℝ≥0∞) (δ : ℝ≥0∞) (hδ : δ ≠ ∞)
    (hactivity : ∀ y, ∃ W B,
      FirstStepFamilyGramRepresentation D.covariance D.weights y Cg u W B ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B p ≤ activity p)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      activity (firstStepFamilyEndpointEdges D (2*a)) x ≤ δ)
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (U : Finset (Fin (2*d))) (hU : U.Nonempty) :
    Continuous fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      (monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i)
```

The common rooted envelope is `activity` with finite budget `δ`. It dominates each member by `hactivity` and carries the common root estimate `hrooted`. The conclusion passes continuity to the actual signed coefficient series at `U`.
-/

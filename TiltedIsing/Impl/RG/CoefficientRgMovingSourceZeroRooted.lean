-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedExhaustion
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedNorm
public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.FirstStepFamilyKernelBounds
import Mathlib.Tactic

/-! # The zero-source norm from the same moving rooted criterion -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped BigOperators ENNReal Topology

variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- Restricting the carrier and decreasing the nonnegative activity
can only decrease the labelled rooted series. -/
private theorem firstTreePatternSeries_le_of_activityEmbedding
    {P Q X : Type*} (f : P → Q) (hf : Function.Injective f) (support : Q → Finset X)
    (a : P → ℝ≥0∞) (b : Q → ℝ≥0∞) (hab : ∀ p, a p ≤ b (f p))
    (k : X → X → ℝ≥0∞) (root : X) :
    firstTreePatternSeries (support ∘ f) a k root ≤ firstTreePatternSeries support b k root := by
  unfold firstTreePatternSeries
  apply ENNReal.tsum_le_tsum
  intro r
  apply ENNReal.div_le_div_right
  apply ENNReal.tsum_le_tsum
  intro tree
  let lift (p : Fin (r+1) → P) : Fin (r+1) → Q := f ∘ p
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (f := lift) (fun p q h => funext fun v => hf (congrFun h v)) _)
  apply ENNReal.tsum_le_tsum
  intro p
  unfold firstTreePatternParentTerm
  simp only [Function.comp_apply, lift]
  apply mul_le_mul_of_nonneg_right _ bot_le
  split_ifs
  · exact Finset.prod_le_prod (fun v _ => hab (p v))
  · rfl

/-- The positive source radius only enlarges each canonical activity,
and preserves the active selected-matrix condition. -/
private theorem movingFirstStepCanonicalActivity_le_of_sourceMajorant
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : ι) (a c : {x : ℝ // 0 < x}) (R : ℝ) (hR : 0 ≤ R)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hdet : ∀ p, movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0) :
    (∀ p, firstStepFamilyCanonicalNodeActivity Q L T K y (fun _ => 1) a.val c.val W B p ≤
      firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B (.inl p)) ∧
    (∀ p, firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 K.weights).det ≠ 0) := by
  let extra (p : FirstTreeCanonicalInput) := ∏ e ∈ movingSourcePatternEdges p.1, Real.exp R
  have hextra (p : FirstTreeCanonicalInput) : 1 ≤ extra p :=
    Finset.one_le_prod₀ (fun _ _ => Real.one_le_exp hR)
  have hnorm (p : FirstTreeCanonicalInput) :
      movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) (.inl p) =
        ‖firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p‖ * extra p := by
    simp only [movingSourceVertexMajorant, extra, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  refine ⟨?_, ?_⟩
  · intro p
    unfold firstStepFamilyCanonicalNodeActivity
      firstStepFamilySourceCombinedSpatialActivity
    change _ ≤ ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope K y
      (firstTreeCanonicalInputData L T p).2.2 (2*Real.exp 1*c.val)
      (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) (.inl p) : ℂ) W B *
      Real.exp (12*a.val*(rgPlanarPatternSize p.1 : ℝ)))
    have he :
        firstStepFamilyPaddedPatchEnvelope K y (firstTreeCanonicalInputData L T p).2.2
          (2*Real.exp 1*c.val) (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) (.inl p) : ℂ) W B =
        firstStepFamilyPaddedPatchEnvelope K y (firstTreeCanonicalInputData L T p).2.2
          (2*Real.exp 1*c.val) (firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p) W B * extra p := by
      have hpos := mul_nonneg (norm_nonneg (firstTreeCanonicalInputCoefficient Q K.weights
        (fun _ => 1) p)) (zero_le_one.trans (hextra p))
      simp only [firstStepFamilyPaddedPatchEnvelope, norm_div, Complex.norm_real,
        Real.norm_eq_abs, hnorm, abs_of_nonneg hpos]
      ring
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact le_mul_of_one_le_right
      (firstStepFamilyPaddedPatchEnvelope_nonneg K y _ _
        (mul_nonneg (by positivity) c.property.le) _ _ _) (hextra p)
  · intro p hp
    apply hdet (.inl p)
    rw [hnorm]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hp) (ne_of_gt (zero_lt_one.trans_le (hextra p)))

/-- The ordinary rooted budget transfers to the signed global kernel
through the canonical finite-window coefficient estimate. -/
private theorem movingFirstStepSignedKernel_anchoredNorm_le_of_canonicalRooted
    [LinearOrder FieldOccurrence]
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (a c : {x : ℝ // 0 < x})
    (han : 2*a.val ≤ C.externalExponent) (ha₁ : 2*a.val ≤ 1)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y Cg u₀ W B)
    (hd : ∀ p, firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 K.weights).det ≠ 0)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hcanonical : ∀ root, firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput => (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      (firstStepFamilyCanonicalNodeActivity Q L T K y (fun _ => 1) a.val c.val W B)
      (firstStepFamilyEndpointEdges K (2*a.val)) root ≤ M) :
    anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≤
      2 * (M * (18 * ENNReal.ofReal (Real.exp (2*a.val)))) := by
  have hfinite : (2 : ℝ≥0∞) * (M * (18 * ENNReal.ofReal (Real.exp (2*a.val)))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := 2))
      (ENNReal.mul_ne_top hM (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := 18))
        ENNReal.ofReal_ne_top))
  apply movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L T K y sites a c _ hfinite
  intro n root
  let site := firstTreeWindowSite sites n
  let colour := fun j => (firstTreeWindowOutput sites n j).1
  have hb := firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L T K y
    (fun _ => 1) a.val c.val a.property.le C.externalExponent_pos.le han ha₁ c.property.le
    (K.external_summable y) site (sites.injective.comp Fin.val_injective) colour root
    Cg u₀ W B hgram M hcanonical
  have hout : (fun j => (colour j, firstTreeOutputCoordinate site j)) = firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  rw [hout] at hb
  refine le_trans (le_of_eq (tsum_congr fun i =>
    firstStepFamilySourceSeries_markedNorm_eq Q L T K y (fun _ => 1) a.val c.val
      site (firstTreeWindowOutput sites n) root hd i)) hb

/-- Deleting pure-source vertices and reducing each interaction to
its zero-source amplitude uses the same positive rooted tree budget. -/
theorem movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    [LinearOrder FieldOccurrence]
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (a c : {x : ℝ // 0 < x}) (R : ℝ) (hR : 0 ≤ R)
    (han : 2*a.val ≤ C.externalExponent) (ha₁ : 2*a.val ≤ 1)
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation K.covariance K.weights y Cg u₀ W B)
    (hdet : ∀ p, movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hrooted : ∀ root, firstTreePatternSeries
      (fun p : FirstSourceCombinedInput =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B)
      (firstStepFamilyEndpointEdges K (2*a.val)) root ≤ M) :
    anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≤
      2 * (M * (18 * ENNReal.ofReal (Real.exp (2*a.val)))) := by
  let support (p : FirstSourceCombinedInput) :=
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv
  let activity := firstStepFamilySourceCombinedSpatialActivity id L T K y a.val c.val
    (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B
  let canonical := firstStepFamilyCanonicalNodeActivity Q L T K y (fun _ => 1) a.val c.val W B
  let k := firstStepFamilyEndpointEdges K (2*a.val)
  obtain ⟨hactive, hd⟩ := movingFirstStepCanonicalActivity_le_of_sourceMajorant
    Q K L T y a c R hR W B hdet
  have hcanonical (root : HexVertex) :
      firstTreePatternSeries (fun p => support (.inl p)) canonical k root ≤ M := by
    exact (firstTreePatternSeries_le_of_activityEmbedding Sum.inl Sum.inl_injective support
      canonical activity hactive k root).trans (hrooted root)
  exact movingFirstStepSignedKernel_anchoredNorm_le_of_canonicalRooted Q K L T sites y a c
    han ha₁ Cg u₀ W B hgram hd hM hcanonical

end TiltedIsing.Impl.RG

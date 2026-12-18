-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedExhaustion
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceRootedNorm
public import TiltedIsing.Impl.RG.CoefficientRgMovingSliceSummable
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceZeroRooted
import Mathlib.Tactic

/-! # The source-marked norm uniformly on the physical temperature slices -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped BigOperators ENNReal Topology

variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- The modulus of the physical constant-source vertex equals its
Taylor majorant. The interacting source is supported on the physical
edge image, while every included pure-source edge sees the same radius. -/
private theorem movingSliceSourceVertexMajorant_eq_norm
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (R : ℝ) (hR : 0 ≤ R)
    (J : Finset FirstSourceEdge) (p : FirstSourceFiniteInput J) :
    movingSourceVertexMajorant Q w (fun _ => (R : ℂ)) (firstSourceFiniteInputMap J p) =
      ‖firstSourceCombinedCoefficient Q w (fun _ => 1)
        (fun edge => if edge ∈ Set.range torusFirstStepSourceEdge then (R : ℂ) else 0)
        J (fun _ => (R : ℂ)) (firstSourceFiniteInputMap J p)‖ := by
  cases p with
  | inl p =>
    rw [show firstSourceFiniteInputMap J (.inl p) = .inl p from rfl]
    simp only [firstSourceCombinedCoefficient, movingSourceVertexMajorant,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [mul_comm, rgPlanarPatternSourceMultiplier]
    rw [← Finset.prod_preimage torusFirstStepSourceEdge (rgPlanarPatternEdges p.1)
      torusFirstStepSourceEdge_injective.injOn]
    · simp only [Set.mem_range_self, ite_true, norm_prod, Complex.norm_exp, Complex.ofReal_re,
        movingSourcePatternEdges]
    · intro edge hedge hnot
      simp [hnot]
  | inr e =>
    rw [show firstSourceFiniteInputMap J (.inr e) = .inr e.val from rfl]
    simp only [firstSourceCombinedCoefficient, e.property, ite_true,
      firstSourceFreeCoefficient, movingSourceVertexMajorant, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hR))]
    rfl

/-- Exhaust the physical source edges in the finite-carrier criterion.
The positive activity is the Taylor majorant of the actual finite source
of the same radius (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingFirstStepRootedCriterion_of_finiteCarriers
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : ι) (a c : ℝ) {R : ℝ} (hR : 0 < R) {M : ℝ≥0∞}
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q K.weights (fun _ => 1) p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 K.weights).det ≠ 0)
    (hseries :
      ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
        (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) → ∀ root : HexVertex,
          firstTreePatternSeries
            (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
              (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
            (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T K y a c
              (firstSourceCombinedCoefficient Q K.weights (fun _ => 1) A J Afree ∘
                firstSourceFiniteInputMap J) W B)
            (firstStepFamilyEndpointEdges K (2 * a)) root ≤ M) :
    (∀ p, movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0) ∧
    (∀ root, firstTreePatternSeries
      (fun p : FirstSourceCombinedInput =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity id L T K y a c
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B)
      (firstStepFamilyEndpointEdges K (2 * a)) root ≤ M) := by
  let A : HexVertex × HexVertex → ℂ :=
    fun edge => if edge ∈ Set.range torusFirstStepSourceEdge then (R : ℂ) else 0
  have hA (edge : HexVertex × HexVertex) : ‖A edge‖ ≤ R := by
    unfold A
    split_ifs <;> simp [abs_of_pos hR, hR.le]
  refine ⟨?_, ?_⟩
  · intro p hp
    cases p with
    | inl p =>
      apply hdet p
      intro hz
      exact hp (by simp [movingSourceVertexMajorant,hz])
    | inr e =>
      simp [firstSourceCombinedData, firstSourceFreePatch_matrix]
  intro root
  apply firstTreePatternSeries_le_of_finiteSourceCarriers
  intro J
  have hb := hseries J A (fun _ => (R : ℂ)) hA (fun _ _ => by simp [abs_of_pos hR]) root
  have hsupport (p : FirstSourceFiniteInput J) :=
    firstSourceCombinedPattern_support L T (firstSourceFiniteInputMap J p)
  have hact :
      (firstStepFamilySourceCombinedSpatialActivity id L T K y a c
        (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B) ∘
          firstSourceFiniteInputMap J =
      firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T K y a c
        (firstSourceCombinedCoefficient Q K.weights (fun _ => 1) A J (fun _ => (R : ℂ)) ∘
          firstSourceFiniteInputMap J) W B := by
    funext p
    simp only [Function.comp_apply, firstStepFamilySourceCombinedSpatialActivity,
      firstStepFamilyPaddedPatchEnvelope, id_eq, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (movingSourceVertexMajorant_nonneg Q K.weights _ _)]
    rw [movingSliceSourceVertexMajorant_eq_norm Q K.weights R hR.le J p]
  rw [hact]
  simp only [hsupport] at hb
  exact hb

/-- The existing cutoff-class criterion supplies a bound for the
complete moving pattern series, uniformly in the chosen member and
at a common source radius. The positive majorants use the same
selected patch data as the actual complex coefficients. -/
theorem movingFirstStepRootedCriterion_slice_of_smallScale_and_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : FirstStepFamilyData ι C) (family : TemperatureIndexedFamily Ξ)
    (c : {x : ℝ // 0 < x})
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c.val)*Real.sqrt C.scale ≤
      freeDimerPressure K.weights/32) :
    ∃ u a R : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < R ∧ R ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (family.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ, ∀ y : ι,
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      FirstStepFamilyGramRepresentation K.covariance K.weights y (3*C.ordinaryMass) u W B →
      (∀ p, movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p ≠ 0 →
        (selectedPatchMatrix (firstSourceCombinedData L T p).2.2 K.weights).det ≠ 0) ∧
      (∀ root, firstTreePatternSeries
        (fun p : FirstSourceCombinedInput =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern p)).image firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity id L T K y a c.val
          (fun p => (movingSourceVertexMajorant Q K.weights (fun _ => (R : ℂ)) p : ℂ)) W B)
        (firstStepFamilyEndpointEdges K (2*a)) root ≤ M) := by
  obtain ⟨u,a,R,hu,ha,han,ha₁,hR,hR₁,L,T,M,hM,hev⟩ :=
    firstStepFamilySourceCombinedSpatialCriterion_slice_of_smallScale_and_externalInputs
      hexistence hparity K family c.val c.property.le hsmall
  refine ⟨u,a,R,hu,ha,han,ha₁,hR,hR₁,L,T,M,hM,?_⟩
  filter_upwards [hev] with β hβev
  intro hβ ξ hξ Q y W B hgram
  obtain ⟨hdet,hseries⟩ := hβev hβ ξ hξ Q y W B hgram (fun _ => 1) (fun _ => by simp)
  exact movingFirstStepRootedCriterion_of_finiteCarriers Q K L T y a c.val hR W B hdet hseries

/-- For one moving cutoff class satisfying the fat-node margin at field
weight (c ge 1), the first-step signed bulk kernel has a finite
source-marked norm. The source radius, spatial exponent and bound
precede the temperature, its slice parameters and the member. The kernel
may use any packing or site enumeration (Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstStepBulkKernel_markedNorm_slice_of_smallScale_and_externalInputs
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : FirstStepFamilyData ι C) (family : TemperatureIndexedFamily Ξ)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c.val)*Real.sqrt C.scale ≤
      freeDimerPressure K.weights/32) :
    ∃ (a : {x : ℝ // 0 < x}) (ρ : NNReal) (B : ℝ≥0∞), 0 < ρ ∧ B < ⊤ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange, ∀ ξ : Ξ, ∀ hξ : ξ ∈ (family.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ, ∀ y : ι,
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)),
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L T sites y) a c ρ ≤ B := by
  obtain ⟨u,a,R,hu,ha,han,ha₁,hR,_,L,T,M,hM,hroot⟩ :=
    movingFirstStepRootedCriterion_slice_of_smallScale_and_externalInputs hexistence hparity K family c hsmall
  have hsmall₁ : firstStepFamilyExternalCostConstant C (2*Real.exp 1*1)*Real.sqrt C.scale ≤
      freeDimerPressure K.weights/32 :=
    (mul_le_mul_of_nonneg_right (firstStepFamilyExternalCostConstant_mono C
      (mul_le_mul_of_nonneg_left hc (by positivity))) (Real.sqrt_nonneg _)).trans hsmall
  obtain ⟨R',hR',hseries⟩ :=
    movingFirstStepSourceDoubleSummable_slice_of_smallScale_and_externalInputs hexistence hparity K family hsmall₁
  let B₀ := 2 * (M * (18 * ENNReal.ofReal (Real.exp (2*a))))
  let B₁ := M * (1 + 36 * ENNReal.ofReal (Real.exp (2*a)))
  refine ⟨⟨a,ha⟩,⟨R,hR.le⟩,B₀+B₁,hR,lt_top_iff_ne_top.mpr ?_,?_⟩
  · exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hM
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)),
        ENNReal.mul_ne_top hM (ENNReal.add_ne_top.mpr
          ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩)⟩
  filter_upwards [hroot,hseries] with β hrootβ hseriesβ
  intro hβ ξ hξ Q y L' T' sites
  obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu y
  obtain ⟨hdet,hrooted⟩ := hrootβ hβ ξ hξ Q y W B hgram
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    Q K L T sites y ⟨a,ha⟩ c R hR.le han ha₁ _ _ W B hgram hdet hM hrooted
  rw [movingFirstStepBulkKernel_packing_independent Q K L L' T T' sites y]
  exact movingFirstStepBulkKernel_markedNorm_le_of_rooted Q K L T sites y ⟨a,ha⟩ c
    ⟨R,hR.le⟩ han ha₁ hR' (hseriesβ hβ ξ hξ Q L T sites y) _ _ W B hgram
    hdet hzero hrooted

end TiltedIsing.Impl.RG

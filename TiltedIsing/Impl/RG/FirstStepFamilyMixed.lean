-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
public import TiltedIsing.Impl.RG.FirstStepFamilyFreeSources
public import TiltedIsing.Impl.RG.FirstSourcesSpatialSeries
public import TiltedIsing.Impl.RG.FirstSourcesSpatialReserve
import Mathlib.Tactic

/-! # Actual mixed-source cumulants for a cutoff class

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. Interaction and pure free-source
vertices remain inside the same original Gaussian cumulants.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
variable {ι : Type*} {C : FirstStepFamilyConstants}

noncomputable def firstStepFamilySourceCombinedCumulant
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) : Algebra d :=
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S D member c site
  gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
    (fun v => coefficient v • ((firstSourceCombinedWord L T (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod)

/-- The combined physical coefficient is estimated by the same actual
transformed coefficient as the interaction series. Every reordering
phase is proved to have modulus one; the complex expression is not
redefined to discard its sign. -/
theorem firstStepFamilySourceCombinedCumulant_coordinate_norm
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (hdet : ∀ v, coefficient v ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (p v)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U
      (firstStepFamilySourceCombinedCumulant L T D member c site p coefficient)‖ =
    ‖(monomialBasis d).coord U (firstStepFamilyPatchCumulant
      (fun v => (firstSourceCombinedData L T (p v)).2.2) D member coefficient
      (firstStepFamilyPatchConvolutionVector
        (fun v => (firstSourceCombinedData L T (p v)).2.2) D member c site))‖ := by
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S D member c site
  have hphase (v : Fin (r+1)) : ∃ z : ℂ, ‖z‖ = 1 ∧
      coefficient v • ((firstSourceCombinedWord L T (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod =
      z • (coefficient v • firstTreePatchFullInput e v) := by
    obtain ⟨z,hz,he⟩ := firstTreeExteriorWord_perm_phase
      (firstSourceCombinedWord_perm L T (p v))
      (fun x => firstTreePatchFullVector e (⟨v,x.1⟩,x.2))
    refine ⟨z,hz,?_⟩
    simp only [List.map_append,List.prod_append,List.map_ofFn,Function.comp_def,
      List.prod_ofFn,← ExteriorAlgebra.ιMulti_apply] at he
    rw [he,smul_comm]
    rfl
  apply (firstTreeCumulant_coordinate_norm_of_phases
    (firstStepFamilyPatchOriginalCovariance S D member) _ _ hphase U).trans
  rw [firstStepFamilyPatchOriginalCumulant_eq S D member c site coefficient hdet]

/-- Actual padded envelope with the geometric reserve for the physical
support, including the one-dimer pure source. -/
noncomputable def firstStepFamilySourceCombinedSpatialActivity
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (a c : ℝ)
    (coefficient : P → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (p : P) : ℝ≥0∞ :=
  ENNReal.ofReal (firstStepFamilyPaddedPatchEnvelope D member (firstSourceCombinedData L T (input p)).2.2 (2*Real.exp 1*c) (coefficient p) W B *
      Real.exp (12*a*(rgPlanarPatternSize (firstSourceCombinedPattern (input p)) : ℝ)))

/-- Spatial comparison retains the actual mixed Berezin coefficient. -/
theorem firstStepFamilySourceCombinedCumulant_spatial_bound
    {P : Type*} (input : P → FirstSourceCombinedInput)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d r : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (p : Fin (r+1) → P) (coefficient : P → ℂ)
    (hdet : ∀ v, coefficient (p v) ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input (p v))).2.2 D.weights).det ≠ 0) :
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U (firstStepFamilySourceCombinedCumulant L T D member c site (input ∘ p) (coefficient ∘ p))‖ *
        Real.exp (a*anchoredTreeLength (U.image
          (fun j => (colour j,firstTreeOutputCoordinate site j)))) else 0)) ≤
      firstTreePatternTupleWeight
        (fun p : P =>
          (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
        (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
        (firstStepFamilyEndpointEdges D (2*a)) p *
        (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
          firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
            (colour root,firstTreeOutputCoordinate site root) x) := by
  simp_rw [firstStepFamilySourceCombinedCumulant_coordinate_norm L T D member c site (input ∘ p) (coefficient ∘ p) hdet]
  let E := fun v => firstStepFamilyPaddedPatchEnvelope D member (firstSourceCombinedData L T (input (p v))).2.2 (2*Real.exp 1*c)
      (coefficient (p v)) W B
  let size := fun v => (rgPlanarPatternSize (firstSourceCombinedPattern (input (p v))) : ℝ)
  let f := fun x : HexVertex => firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member)
    C.externalExponent (2*a) (x.1-firstTreeOutputCoordinate site root)
  have hE (v) : 0 ≤ E v := firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _
    (by positivity) _ _ _
  have hf (x) : 0 ≤ f x :=
    (firstStepFamilyCommonMarkedLeg_bounds D.weights (D.externalKernel member) C.externalExponent (2*a) hn hs).1 _
  have hbound := firstStepFamilyPlanarPatchCumulant_spatial_bound (fun v => firstSourceCombinedPattern (input (p v)))
    (fun v => (firstSourceCombinedData L T (input (p v))).2.2)
    (fun v => firstSourceCombinedPattern_support L T (input (p v))) D member a c
    ha hn han ha₁ hc hs (coefficient ∘ p)
    site hinj colour root Cg u₀ W B hgram
  change _ ≤ ENNReal.ofReal ((∏ v, E v)*Real.exp (12*a*∑ v, size v)*
    (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
      f x))*_ at hbound
  apply hbound.trans_eq
  rw [← firstTree_geometric_product E size a]
  have hg : 0 ≤ ∏ v, E v*Real.exp (12*a*size v) :=
    Finset.prod_nonneg (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)
  rw [ENNReal.ofReal_mul hg,ENNReal.ofReal_prod_of_nonneg
    (fun v _ => mul_nonneg (hE v) (Real.exp_pos _).le)]
  have hmarks : ENNReal.ofReal
      (2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
        f x) =
      2*∑ v, ∑ x ∈ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input (p v)))).image firstTreePatchVertexEquiv,
        firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
          (colour root,firstTreeOutputCoordinate site root) x := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num only [ENNReal.ofReal_ofNat]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun v _ => Finset.sum_nonneg (fun x _ => hf x))]
    apply Finset.sum_congr rfl
    intro v hv
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x)]
    rfl
  rw [hmarks]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [← Finset.mul_sum]
  dsimp only [firstStepFamilySourceCombinedSpatialActivity,E,size]
  ring

/-- The canonical geometric reserve pays both the actual edge-source
multiplier and the spatial marked comparison. The hypothesis expresses
only an internal allocation of an already proved reserve. -/
theorem firstStepFamilySourceCanonical_spatialActivity_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (a reserve c ρ : ℝ)
    (hc : 0 ≤ c) (hreserve : ρ + 12*a ≤ 12*reserve)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (A : (HexVertex × HexVertex) → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (p : FirstTreeCanonicalInput) :
    firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L T D member a c
      (fun p => rgPlanarPatternSourceMultiplier p.1 A *
        firstTreeCanonicalInputCoefficient Q D.weights twist p) W B p ≤
      firstStepFamilyCanonicalNodeActivity Q L T D member twist reserve c W B p := by
  have hm : ‖rgPlanarPatternSourceMultiplier p.1 A‖ ≤
      Real.exp (ρ*(rgPlanarPatternSize p.1 : ℝ)) := by
    unfold rgPlanarPatternSourceMultiplier
    rw [norm_prod]
    calc
      _ ≤ ∏ e ∈ rgPlanarPatternEdges p.1, Real.exp ρ := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro e he
        exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hA e))
      _ = _ := by
        rw [Finset.prod_const,← Real.exp_nat_mul,rgPlanarPatternEdges_card]
        congr 1
        ring
  let E := firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T p).2.2 (2*Real.exp 1*c)
      (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B
  have hE : 0 ≤ E := firstStepFamilyPaddedPatchEnvelope_nonneg D member _ _
    (by positivity) _ _ _
  have he : firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T p).2.2 (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B = ‖rgPlanarPatternSourceMultiplier p.1 A‖*E := by
    simp only [firstStepFamilyPaddedPatchEnvelope,mul_div_assoc,norm_mul,mul_assoc,E]
  apply ENNReal.ofReal_le_ofReal
  change firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T p).2.2 (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B * Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)) ≤
    E * Real.exp (12*reserve*(rgPlanarPatternSize p.1 : ℝ))
  rw [he]
  calc
    _ ≤ Real.exp (ρ*(rgPlanarPatternSize p.1 : ℝ))*E*
        Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)) := by
      gcongr
    _ = E * Real.exp ((ρ+12*a)*(rgPlanarPatternSize p.1 : ℝ)) := by
      rw [add_mul,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hreserve (by positivity))) hE

noncomputable def firstStepFamilySourceCombinedSeriesTerm {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex P) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    firstStepFamilySourceCombinedCumulant L T D member c site (input ∘ i.2) (coefficient ∘ i.2)

/-- Actual mixed logarithmic coefficient with its original factorial. -/
noncomputable def firstStepFamilySourceCombinedLogCoefficient {P : Type*}
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) : ℂ :=
  (monomialBasis d).coord U (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i)

/-- Coefficient extraction agrees exactly with the previously defined
physical mixed logarithmic coefficient, including its phase and factorial. -/
theorem firstStepFamilySourceCombinedSeriesTerm_coordinate {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex P) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i) =
      firstStepFamilySourceCombinedLogCoefficient L T D member c site input coefficient i U := by
  rfl

/-- The marked mixed series is controlled by its input-rooted paid tree sum. -/
theorem firstStepFamilySourceCombinedSeries_marked_bound_of_rooted_bound
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    
    (a c : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ C.externalExponent)
    (han : 2*a ≤ C.externalExponent) (ha₁ : 2*a ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    {d : ℕ} (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site)
    (colour : Fin (2*d) → Fin 4) (root : Fin (2*d))
    (Cg u₀ : ℝ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member Cg u₀ W B)
    (hdet : ∀ p, coefficient p ≠ 0 →
      (selectedPatchMatrix (firstSourceCombinedData L T (input p)).2.2 D.weights).det ≠ 0)
    (δ : ℝ≥0∞)
    (hrooted : ∀ x, firstTreePatternSeries
      (fun p : P =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv)
      (firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B)
      (firstStepFamilyEndpointEdges D (2*a)) x ≤ δ) :
    (∑' i : FirstTreeInputTupleIndex P,
      firstTreeMarkedPolynomialNorm
        (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root) ≤
      2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) := by
  let support := fun p : P =>
    (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (input p))).image firstTreePatchVertexEquiv
  let activity := firstStepFamilySourceCombinedSpatialActivity input L T D member a c coefficient W B
  let k := firstStepFamilyEndpointEdges D (2*a)
  let mark := firstStepFamilyCommonRootLeg D.weights (D.externalKernel member) C.externalExponent (2*a)
    (colour root,firstTreeOutputCoordinate site root)
  let markedWeight := fun {r : ℕ} (p : Fin (r+1) → P) =>
    firstTreePatternTupleWeight support activity k p * ∑ v, ∑ x ∈ support (p v), mark x
  have hfinite (r : ℕ) (p : Fin (r+1) → P) :
      firstTreeMarkedPolynomialNorm
        (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site ⟨r,p⟩)
        (fun j => (colour j,firstTreeOutputCoordinate site j)) a root ≤
      2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
    rw [firstStepFamilySourceCombinedSeriesTerm,firstTreeMarkedPolynomialNorm_factorial]
    have hb := firstStepFamilySourceCombinedCumulant_spatial_bound input L T D member a c
      ha hn han ha₁ hc hs site hinj colour root Cg u₀ W B hgram p coefficient (fun v => hdet (p v))
    apply (ENNReal.div_le_div_right hb _).trans_eq
    dsimp only [markedWeight,support,activity,k,mark]
    simp only [div_eq_mul_inv]
    ring
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' r : ℕ, ∑' p : Fin (r+1) → P,
        2*(markedWeight p / ((r+1).factorial : ℝ≥0∞)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact ENNReal.tsum_le_tsum (hfinite r)
    _ = 2*(∑' r : ℕ, (∑' p : Fin (r+1) → P, markedWeight p) /
        ((r+1).factorial : ℝ≥0∞)) := by
      simp_rw [ENNReal.tsum_mul_left,div_eq_mul_inv,ENNReal.tsum_mul_right]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (firstStepFamilyCommonOutputRootSeries_bound support activity k
        (firstStepFamilyEndpointEdges_symm D (2*a)) D.weights (D.externalKernel member)
        C.externalExponent (2*a) hn hs _ δ hrooted) bot_le

/-- Every nonempty physical external coefficient of the actual mixed
series is absolutely summable whenever its spatial marked norm is finite.
This is an internal conditional helper, not the source node. -/
theorem firstStepFamilySourceCombinedLogCoefficient_summable_of_marked {P : Type*}
    (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (output : Fin (2*d) → FieldOccurrence) (a : ℝ) (root : Fin (2*d))
    (hfinite : (∑' i : FirstTreeInputTupleIndex P,
      firstTreeMarkedPolynomialNorm
        (firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i)
        output a root) ≠ ∞)
    (U : Finset (Fin (2*d))) (hr : root ∈ U) :
    Summable (fun i : FirstTreeInputTupleIndex P =>
      ‖firstStepFamilySourceCombinedLogCoefficient L T D member c site input coefficient i U‖) ∧
    Summable (fun i : FirstTreeInputTupleIndex P =>
      firstStepFamilySourceCombinedLogCoefficient L T D member c site input coefficient i U) := by
  simpa only [firstStepFamilySourceCombinedSeriesTerm_coordinate] using
    firstTreeMarkedCoefficient_summable_of_norm_ne_top
      (fun i => firstStepFamilySourceCombinedSeriesTerm input coefficient L T D member c site i)
      output a root hfinite U hr

end TiltedIsing.Impl.RG

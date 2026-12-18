-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceCombinedCriterion
public import TiltedIsing.Impl.RG.BulkFirstStepFamily
import Mathlib.Tactic

/-!
# The moving first-step criteria uniformly over the slices of a temperature-indexed family

Definition 4.3 [`def:rg-admissible`] (the coefficient bounds are uniform when the admitted tori vary
with temperature), the proof of Proposition 5.12 [`prop:conditional-first-step`] (the first-step criteria) and the proof of Lemma 5.27 [`lem:moving-first-integration`] (they apply
uniformly to the moving fast part).

Every theorem of this file is the per-`RGAdmissible` theorem of the moving first-step chain
(`FirstStepFamilyCanonicalParameters`, `FirstStepFamilyDomination`,
`FirstStepFamilySourceSpatialCriterion`, `FirstStepFamilySourceCombinedCriterion`) with the same
proof, except that at temperature `β` the coefficient input is a split certificate of the slice
`F.slice β` of a `TemperatureIndexedFamily`, and every parameter chosen before `β`
(`u, a, K, L, T, R, M`) is uniform over the slices. Uniformity enters exactly as in
`BulkFirstStepFamily`: the eventual thresholds use the family's `epsilon_tendsto_zero` and
`fatRadius_tendsto_top`, and every slice activity at its own temperature is dominated by the
activity of the bulk diagonal `F.bulkDiagonal` (uniform `c₀`, `C₀`), to which the
per-`RGAdmissible` smallness lemma `firstTreeInputSupportActivity_small` applies.

The per-`RGAdmissible` originals are unchanged.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- **Common canonical packing parameters, uniformly over the slices** (the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]): the slice version of
`firstStepFamilyCanonicalParameters_of_smallScale_and_externalInputs`. -/
theorem firstStepFamilyCanonicalParameters_slice_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L T (P,true)).2.2 c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-freeDimerPressure D.weights/2)*(rgPlanarPatternSize P : ℝ)) := by
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨u,η,ε₀,hu,hη,hε₀,hmargin⟩ :=
    firstStepFamily_parameters_of_smallScale C (freeDimerPressure D.weights) c hP hsmall
  obtain ⟨ε,R,L,T,hgain⟩ := firstIntegrationAnchoredFatGain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) D.weights η hη
  refine ⟨u,hu,L,T,?_⟩
  have heps : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q member W B hgram twist htwist P hactive
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds (F.slice β) β hβ ξ hξ
  have hcoeff := (hQ₀ D.weights twist htwist P).2
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
  have hfat := firstNodePattern_isFat_of_fat (F.slice β) β hβ ξ hξ P
    (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
  obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hgain (firstNodePattern P) hfat
  have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
  have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
    rw [← hn] at hcount
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hdet' : Real.exp ((freeDimerPressure D.weights-η)*n) ≤
      ‖(selectedPatchMatrix S D.weights).det‖ := by simpa only [← hn] using hdet
  have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
  have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L T (P,true)).2.2
      D.weights).det ≠ 0 := by
    let det := fun data : Σ n t, SelectedPatchSupport n t =>
      (selectedPatchMatrix data.2.2 D.weights).det
    change det ⟨n,t,S⟩ ≠ 0 at hnonzero
    rw [heq] at hnonzero
    exact hnonzero
  refine ⟨hcanonical,?_⟩
  apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L T D member twist c
    (freeDimerPressure D.weights) W B P
  refine ⟨n,t,S,heq,hsize,?_⟩
  have hb := firstStepFamilyPaddedPatchEnvelope_le_of_gram_and_gain D c hc u hu member W B hgram
    n t S (freeDimerPressure D.weights) η ((F.slice β).epsilon β)
    (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) hcount' (by
      simpa only [firstTreeCanonicalInputCoefficient,ite_true,
        rgPlanarPatternSupportFinset_card,← hsize,Nat.cast_mul,Nat.cast_ofNat] using hcoeff) hdet'
  apply hb.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hmargin η ((F.slice β).epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

/-- **Simultaneous canonical domination, uniformly over the slices** (the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]): the slice version of
`firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs`; the thin and fat
activities of a slice at its own temperature are dominated by those of the bulk diagonal. -/
theorem firstStepFamilyCanonicalDomination_slice_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a K : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < K ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      (∀ x, (∑' y, firstStepFamilyEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (8*C.rowMass)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ member : ι,
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,false) ≤
        firstTreeThinPatternActivity F.bulkDiagonal β K P) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P,true) ≤
        firstTreeFatPatternActivity F.bulkDiagonal β ξ (freeDimerPressure D.weights/2) P) := by
  obtain ⟨u,hu,L,T,hfat⟩ := firstStepFamilyCanonicalParameters_slice_of_smallScale_and_externalInputs
    hexistence hparity D F (2*Real.exp 1*c) (by positivity) hsmall
  have hP : 0 < freeDimerPressure D.weights := (fatPatternPositivePressure D.weights).2
  obtain ⟨a,ha,haedge,hares,_⟩ := firstTreeSpatialExponent_exists
    (min C.rowExponent (min C.externalExponent 1)) (freeDimerPressure D.weights/4)
      (lt_min C.rowExponent_pos (lt_min C.externalExponent_pos zero_lt_one)) (by positivity)
  have hae : 2*a ≤ C.rowExponent := haedge.trans (min_le_left _ _)
  have hab : 2*a ≤ C.externalExponent :=
    haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2*a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  let K := firstStepFamilyThinConstant C (2*Real.exp 1*c) u
  have hK : 0 < K := by
    dsimp [K,firstStepFamilyThinConstant]
    have := C.externalMass_pos
    have := C.ordinaryMass_pos
    have := C.scale_pos
    positivity
  refine ⟨u,a,K*Real.exp (6*a),hu,ha,hab,haone,by positivity,L,T,
    firstStepFamilyEndpointEdges_row_le D (2*a) hae,?_⟩
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q member W B hgram twist htwist
  have hfat' := hβfat hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      exact (hfat' P hactive).1
  · intro P
    exact (firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a c K W B P
      (firstStepFamilyCanonicalThinEnvelope D (F.slice β) L T (2*Real.exp 1*c) u (by positivity)
        hu member W B hgram β hβ ξ hξ Q twist htwist P)).trans
      (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hβ (by positivity) P)
  · intro P
    rw [← firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ]
    exact firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a c
      (freeDimerPressure D.weights) W B hares P (fun hactive => (hfat' P hactive).2)

/-- **The uniform edge-source interaction criterion, uniformly over the slices** (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]): the slice version of
`firstStepFamilySourceSpatialInteractionCriterion_of_smallScale_and_externalInputs`. -/
theorem firstStepFamilySourceSpatialInteractionCriterion_slice_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      (∀ x, (∑' y, firstStepFamilyEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal (8*C.rowMass)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
    ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) →
    ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L T D member a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val) ≤
            ENNReal.ofReal δ := by
  obtain ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,hdom⟩ :=
    firstStepFamilyCanonicalDomination_slice_of_smallScale_and_externalInputs
      hexistence hparity D F c hc hsmall
  refine ⟨u,a/2,hu,by positivity,by linarith,by linarith,L,T,?_,?_⟩
  · intro x
    exact (ENNReal.tsum_le_tsum (fun y => firstStepFamilyEndpointEdges_mono D
      (by linarith : 2*(a/2) ≤ 2*a) x y)).trans (hrow x)
  intro δ hδ
  have hP : 0 < freeDimerPressure D.weights/2 := by
    have := (fatPatternPositivePressure D.weights).2
    positivity
  filter_upwards [hdom,firstTreeInputSupportActivity_small F.bulkDiagonal K
    (freeDimerPressure D.weights/2) hP δ hδ] with β hactual hsmall
  intro hβ ξ hξ Q member W B hgram twist htwist
  obtain ⟨hdet,ht,hf⟩ := hactual hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨hdet,?_⟩
  intro A hA root
  have hsupport (p : FirstTreeCanonicalInput) :
      firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 =
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv :=
    firstTreeCanonicalInputData_support L T p
  simp_rw [hsupport]
  calc
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p : FirstTreeCanonicalInput =>
            (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
          (firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _
        (firstStepFamilySourceCanonical_spatialActivity_le Q L T D member twist (a/2) a c
          (6*(a/2)) hc (by linarith) W B A hA) _
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F.bulkDiagonal β K ξ (freeDimerPressure D.weights/2))
            S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure D.weights/32)) S.val := by
      simp_rw [firstTreeSupportActivity_bool
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B)]
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
    _ ≤ _ := by
      rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
      have he : (freeDimerPressure D.weights/2)/16 = freeDimerPressure D.weights/32 := by ring
      simpa only [he] using hsmall hβ ξ (F.mem_parameterRange_of_slice hξ)
        (firstTreePatchVertexEquiv.symm root)

/-- **The mixed-source tree criterion, uniformly over the slices** (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]): the slice version of
`firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs`; the radius `R`
and the rooted bound `M` are chosen before `β`. -/
theorem firstStepFamilySourceCombinedSpatialCriterion_slice_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a R : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < R ∧ R ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ member : ι,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*C.ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
    ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ R) → (∀ e ∈ J, ‖Afree e‖ ≤ R) → ∀ root : HexVertex,
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
        (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstStepFamilyEndpointEdges D (2*a)) root ≤ M := by
  obtain ⟨u,a,hu,ha,hab,ha₁,L,T,hrow,hinteraction⟩ :=
    firstStepFamilySourceSpatialInteractionCriterion_slice_of_smallScale_and_externalInputs
      hexistence hparity D F c hc hsmall
  let v := freeDimerPressure D.weights/32
  have hv : 0 < v := by have := (fatPatternPositivePressure D.weights).2; dsimp [v]; positivity
  let G := 8*C.rowMass
  have hG : 0 < G := by dsimp [G]; have := C.rowMass_pos; positivity
  let δ := v/(16*(G+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let H := Real.exp (12*a)*(6*Real.exp (2*v)*(firstStepFamilyThinConstant C (2*Real.exp 1*c) u)^2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let ρ₀ := min (6*a) (min 1 (δ/(H+1)))
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hρ₁ : ρ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρH : H*ρ₀ ≤ δ := by
    have he : ρ₀*(H+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < H+1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  let q : ℝ≥0∞ := 4*(ENNReal.ofReal G*ENNReal.ofReal (2*δ)/ENNReal.ofReal v)
  have hq : q < 1 := by
    have hreal : 4*(G*(2*δ)/v) < 1 := by
      rw [← mul_div_assoc]
      apply (div_lt_one hv).mpr
      have he : δ*(16*(G+1)) = v := div_mul_cancel₀ v (by positivity)
      nlinarith
    have he : q = ENNReal.ofReal (4*(G*(2*δ)/v)) := by
      dsimp [q]
      conv_rhs => rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_div_of_pos hv,
        ENNReal.ofReal_mul hG.le]
      norm_num
    rw [he]
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal
  let M := ENNReal.ofReal (2*δ)/(1-q)
  have hM : M ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (tsub_pos_iff_lt.mpr hq))
  refine ⟨u,a,ρ₀,hu,ha,hab,ha₁,hρ₀,hρ₁,L,T,M,hM,?_⟩
  filter_upwards [hinteraction δ hδ] with β hβsmall
  intro hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨(hβsmall hβ ξ hξ Q member W B hgram twist htwist).1,?_⟩
  intro J A Afree hA hAfree root
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
  let activity := firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B
  have hinter := (hβsmall hβ ξ hξ Q member W B hgram twist htwist).2 A
    (fun e => (hA e).trans (min_le_left _ _))
  have htotal (x : HexVertex) :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
          ENNReal.ofReal (2*δ) := by
    have he : support = Sum.elim
        (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
      funext p
      cases p <;> rfl
    have heact : activity = Sum.elim
        (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L T D member a c
          (fun p => rgPlanarPatternSourceMultiplier p.1 A *
            firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
        (firstStepFamilySourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val)
          L T D member a c
          (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B) := by
      funext p
      cases p with
      | inl p => rfl
      | inr e =>
        simp [activity,firstStepFamilySourceCombinedSpatialActivity,firstSourceCombinedCoefficient,
          firstSourceFiniteInputMap,e.property,Function.comp_def]
    rw [he,heact,firstSourceSupportActivity_sum]
    simp_rw [add_mul,ENNReal.tsum_add]
    have hfree := firstStepFamilySourceSpatialFree_rooted_bound L T D member a c
      (3*C.ordinaryMass) u v ρ₀ (by positivity) hv.le hρ₀.le hρ₁
      W B hgram twist htwist J Afree hAfree x
    have hcost : Real.exp (12*a)*(6*Real.exp (2*v)*
        firstStepFamilySourceFreeCost D member (2*Real.exp 1*c) (3*C.ordinaryMass) u)*ρ₀ ≤ H*ρ₀ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (firstStepFamilySourceFreeCost_le D member
            (2*Real.exp 1*c) u (by positivity) hu) (by positivity)) (Real.exp_pos _).le) hρ₀.le
    apply (add_le_add (hinter x) (hfree.trans (ENNReal.ofReal_le_ofReal hcost))).trans
    change ENNReal.ofReal δ + ENNReal.ofReal (H*ρ₀) ≤ _
    rw [← ENNReal.ofReal_add hδ.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound := firstTreePatternSeries_bound support activity (firstStepFamilyEndpointEdges D (2*a))
    v hv (ENNReal.ofReal G) (ENNReal.ofReal (2*δ)) hrow
    (fun x => by rw [← firstTreeSupportActivity_rooted_sum]; exact htotal x) root
  exact hbound

end TiltedIsing.Impl.RG

/-!
## Statements (slice versions; all PROVEN UNDER the free-liquid existence and honeycomb parity inputs and the margin `hsmall`)

Common shape: `(hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
(D : FirstStepFamilyData ι C) (F : TemperatureIndexedFamily Ξ) (c) (hc : 0 ≤ c) (hsmall)`, and the
conclusion of the per-`RGAdmissible` original with `∀ hβ : β ∈ F.betaRange` replaced by
`∀ hβ : β ∈ (F.slice β).betaRange`, `ξ ∈ F.parameterRange` by `ξ ∈ (F.slice β).parameterRange`,
and the certificate `Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ`.

* `firstStepFamilyCanonicalParameters_slice_of_smallScale_and_externalInputs`: `∃ u L T`, then
  `∀ᶠ β`; source the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. Thresholds from `F.epsilon_tendsto_zero`,
  `F.fatRadius_tendsto_top` (the slices' own `ε(β)`, `R_fat(β)` at their temperature).
* `firstStepFamilyCanonicalDomination_slice_of_smallScale_and_externalInputs`: `∃ u a K L T`
  and the row bound before `β`; the activities are dominated by those of `F.bulkDiagonal`
  (`firstTreeThinPatternActivity_slice_le_bulkDiagonal`, `…Fat…_slice_eq_bulkDiagonal`).
* `firstStepFamilySourceSpatialInteractionCriterion_slice_of_smallScale_and_externalInputs`:
  `∃ u a L T`, `∀ δ > 0, ∀ᶠ β`; smallness from `firstTreeInputSupportActivity_small
  F.bulkDiagonal` (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]).
* `firstStepFamilySourceCombinedSpatialCriterion_slice_of_smallScale_and_externalInputs`:
  `∃ u a R L T M` (radius `R`, rooted bound `M < ∞`) before `β` (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]).
* Constants: every witness depends on `D` (its class constants and weights), `c`, and the
  family `F` only through `F.c₀`, `F.C₀` and the two limits; none depends on `β`, `ξ`, the
  certificate, the member or the source.
-/

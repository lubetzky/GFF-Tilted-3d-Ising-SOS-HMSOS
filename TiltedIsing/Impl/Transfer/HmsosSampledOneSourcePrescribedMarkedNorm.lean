-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceZeroRooted
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceInteraction
import Mathlib.Tactic

/-! # A prescribed exponent for the moving first-step marked norm -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers TiltedIsing.Impl
open scoped BigOperators ENNReal Topology

/-- The thin and fat activity bounds at a prescribed spatial exponent.
The row, exterior and pressure reserves precede the temperature and class
(the proof of Proposition 5.12 [`prop:conditional-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem coefficientRgCanonicalDomination_slice_uniform_of_prescribedExponent
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∀ (a : ℝ), 0 < a → 2 * a ≤ a₀ → 2 * a ≤ 1 → 12 * a ≤ P₀ / 4 →
    ∃ u H : ℝ, 0 < u ∧ 0 < H ∧
      ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
      (∀ i, firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u ≤ H) ∧
      (∀ i x, (∑' y, firstStepFamilyEndpointEdges (K i) (2 * a) x y) ≤ ENNReal.ofReal (8 * R)) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ i, let D := K i
      ∀ member : α i,
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      FirstStepFamilyGramRepresentation D.covariance D.weights member (3 * (C i).ordinaryMass) u W B →
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist a c W B (P, false) ≤
        firstTreeThinPatternActivity F.bulkDiagonal β H P) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist a c W B (P, true) ≤
        firstTreeFatPatternActivity F.bulkDiagonal β ξ (P₀ / 2) P) := by
  intro a ha hae haone hares
  obtain ⟨u, hu, L, T, hfat⟩ := coefficientRgCanonicalParameters_slice_uniform_of_inputs_and_externalInputs
    hexistence hparity K F h.numerical
  let c' := 2 * Real.exp 1 * c
  have hc' : 0 ≤ c' := by dsimp [c']; positivity [h.degree_nonneg]
  have hG : 0 ≤ max 0 G := le_max_left _ _
  have hM : 0 ≤ max 0 M := le_max_left _ _
  let H := 1 + Real.sqrt (1 + u ^ 2) + c' * max 0 M * Real.sqrt d +
    (3 * max 0 G) / u + c' * max 0 M / Real.sqrt d
  have hH : 0 < H := by dsimp [H]; positivity
  have hThin (i : ι) : firstStepFamilyThinConstant (C i) c' u ≤ H := by
    unfold firstStepFamilyThinConstant
    rw [h.numerical.scale i]
    have hm := mul_le_mul_of_nonneg_left ((h.external_mass i).trans (le_max_right 0 M)) hc'
    have hg := mul_le_mul_of_nonneg_left ((h.numerical.gram i).trans (le_max_right 0 G))
      (show (0 : ℝ) ≤ 3 by norm_num)
    dsimp only [H]
    linarith [mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg d),
      div_le_div_of_nonneg_right hg hu.le, div_le_div_of_nonneg_right hm (Real.sqrt_nonneg d)]
  refine ⟨u, H * Real.exp (6 * a), hu, by positivity, L, T, ?_, ?_, ?_⟩
  · intro i
    refine (hThin i).trans (le_mul_of_one_le_right hH.le ?_)
    exact Real.one_le_exp (by positivity)
  · intro i x
    exact (firstStepFamilyEndpointEdges_row_le (K i) (2 * a) (hae.trans (h.row_exponent i)) x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h.row_mass i) (by norm_num)))
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q i D member W B hgram twist htwist
  have hfat' := hβfat hβ ξ hξ Q i member W B hgram twist htwist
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
    refine (firstStepFamilyCanonicalThinActivity_le_of_envelope Q L (T i) D member twist a c
      (firstStepFamilyThinConstant (C i) c' u) W B P
      (firstStepFamilyCanonicalThinEnvelope D (F.slice β) L (T i) (2*Real.exp 1*c) u hc'
        hu member W B hgram β hβ ξ hξ Q twist htwist P)).trans ?_
    have hK : 0 ≤ firstStepFamilyThinConstant (C i) c' u := by
      unfold firstStepFamilyThinConstant
      positivity [(C i).externalMass_pos, (C i).ordinaryMass_pos]
    apply (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hβ (by positivity) P).trans
    unfold firstTreeThinPatternActivity
    apply ENNReal.ofReal_le_ofReal
    have hrate : 0 ≤ rgFermionThinRate F.bulkDiagonal β := by
      unfold rgFermionThinRate
      positivity
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hThin i) (Real.exp_pos _).le) hrate) _
  · intro P
    rw [← firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ]
    apply (firstStepFamilyCanonicalFatActivity_le_of_envelope Q L (T i) D member twist a c
      (freeDimerPressure D.weights) W B (hares.trans (by linarith [h.numerical.pressure i])) P
      (fun hactive => (hfat' P hactive).2)).trans
    unfold firstTreeFatPatternActivity
    split_ifs with hP
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [h.numerical.pressure i])
          (Nat.cast_nonneg _)))
    · exact le_rfl

/-- The temperature-small interaction activity at a prescribed marked
exponent. The unmarked majorant uses twice this exponent
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
private theorem coefficientRgSourceSpatialInteraction_slice_uniform_of_prescribedExponent
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R)
    (a : ℝ) (ha : 0 < a) (hae : 4 * a ≤ a₀) (haone : 4 * a ≤ 1)
    (hap : 24 * a ≤ P₀ / 4) :
    ∃ u H : ℝ, 0 < u ∧ 0 < H ∧
    ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
      (∀ i, firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u ≤ H) ∧
      (∀ i x, (∑' y, firstStepFamilyEndpointEdges (K i) (2 * a) x y) ≤ ENNReal.ofReal (8 * R)) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ i, let D := K i
    ∀ member : α i,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3 * (C i).ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) p).2.2 D.weights).det ≠ 0) ∧
    ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) →
    ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L (T i) p).2.2)
          (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L (T i) D member a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (P₀ / 32)) S.val) ≤
            ENNReal.ofReal δ := by
  obtain ⟨u, H, hu, hH, L, T, hThin, hrow, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_prescribedExponent
      hexistence hparity K F h (2 * a) (by positivity) (by linarith) (by linarith) (by linarith)
  refine ⟨u, H, hu, hH, L, T, hThin, ?_, ?_⟩
  · intro i x
    exact (ENNReal.tsum_le_tsum (fun y => firstStepFamilyEndpointEdges_mono (K i)
      (by linarith : 2 * a ≤ 2 * (2 * a)) x y)).trans (hrow i x)
  intro δ hδ
  have hP : 0 < P₀ / 2 := by positivity [h.numerical.pressure_pos]
  filter_upwards [hdom, firstTreeInputSupportActivity_small F.bulkDiagonal H
    (P₀ / 2) hP δ hδ] with β hactual hsmall
  intro hβ ξ hξ Q i D member W B hgram twist htwist
  obtain ⟨hdet, ht, hf⟩ := hactual hβ ξ hξ Q i member W B hgram twist htwist
  refine ⟨hdet,?_⟩
  intro A hA root
  have hsupport (p : FirstTreeCanonicalInput) :
      firstTreePatchSupport (firstTreeCanonicalInputData L (T i) p).2.2 =
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv :=
    firstTreeCanonicalInputData_support L (T i) p
  simp_rw [hsupport]
  calc
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p : FirstTreeCanonicalInput =>
            (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
          (firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist (2 * a) c W B) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (P₀ / 32)) S.val := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _
        (firstStepFamilySourceCanonical_spatialActivity_le Q L (T i) D member twist a (2 * a) c
          (6*a) h.degree_nonneg (by linarith) W B A hA) _
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F.bulkDiagonal β H ξ (P₀ / 2))
            S.val *
            rootedTreeExpWeight (ENNReal.ofReal (P₀ / 32)) S.val := by
      simp_rw [firstTreeSupportActivity_bool
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist (2 * a) c W B)]
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
    _ ≤ _ := by
      rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
      have he : (P₀ / 2) / 16 = P₀ / 32 := by ring
      simpa only [he] using hsmall hβ ξ (F.mem_parameterRange_of_slice hξ)
        (firstTreePatchVertexEquiv.symm root)

/-- A single rooted majorant for mixed-source trees at a prescribed
marked exponent (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem coefficientRgSourceCombinedSpatial_slice_uniform_of_prescribedExponent
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R)
    (a : ℝ) (ha : 0 < a) (hae : 4 * a ≤ a₀) (haone : 4 * a ≤ 1)
    (hap : 24 * a ≤ P₀ / 4) :
    ∃ u r : ℝ, 0 < u ∧ 0 < r ∧ r ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
    ∃ B₀ : ℝ≥0∞, B₀ ≠ ∞ ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ i, let D := K i
    ∀ member : α i,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3 * (C i).ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) p).2.2 D.weights).det ≠ 0) ∧
    ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ r) → (∀ e ∈ J, ‖Afree e‖ ≤ r) → ∀ root : HexVertex,
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L (T i) (firstSourceFiniteInputMap J p)).2.2)
        (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstStepFamilyEndpointEdges D (2*a)) root ≤ B₀ := by
  obtain ⟨u, Hthin, hu, hHthin, L, T, hThin, hrow, hinteraction⟩ :=
    coefficientRgSourceSpatialInteraction_slice_uniform_of_prescribedExponent
      hexistence hparity K F h a ha hae haone hap
  let v := P₀ / 32
  have hv : 0 < v := by dsimp [v]; positivity [h.numerical.pressure_pos]
  let row := 8 * max 1 R
  have hrow_pos : 0 < row := by
    have : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    dsimp [row]
    positivity
  let δ := v / (16 * (row + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let H := Real.exp (12 * a) * (6 * Real.exp (2 * v) * Hthin ^ 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let ρ₀ := min (6*a) (min 1 (δ/(H+1)))
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hρ₁ : ρ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρH : H*ρ₀ ≤ δ := by
    have he : ρ₀*(H+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < H+1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  let q : ℝ≥0∞ := 4*(ENNReal.ofReal row*ENNReal.ofReal (2*δ)/ENNReal.ofReal v)
  have hq : q < 1 := by
    have hreal : 4*(row*(2*δ)/v) < 1 := by
      rw [← mul_div_assoc]
      apply (div_lt_one hv).mpr
      have he : δ*(16*(row+1)) = v := div_mul_cancel₀ v (by positivity)
      nlinarith
    have he : q = ENNReal.ofReal (4*(row*(2*δ)/v)) := by
      dsimp [q]
      conv_rhs => rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_div_of_pos hv,
        ENNReal.ofReal_mul hrow_pos.le]
      norm_num
    rw [he]
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hreal
  let B₀ := ENNReal.ofReal (2*δ)/(1-q)
  have hB₀ : B₀ ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (tsub_pos_iff_lt.mpr hq))
  refine ⟨u, ρ₀, hu, hρ₀, hρ₁, L, T, B₀, hB₀, ?_⟩
  filter_upwards [hinteraction δ hδ] with β hβsmall
  intro hβ ξ hξ Q i D member W B hgram twist htwist
  refine ⟨(hβsmall hβ ξ hξ Q i member W B hgram twist htwist).1,?_⟩
  intro J A Afree hA hAfree root
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L (T i) (firstSourceFiniteInputMap J p)).2.2
  let activity := firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B
  have hinter := (hβsmall hβ ξ hξ Q i member W B hgram twist htwist).2 A
    (fun e => (hA e).trans (min_le_left _ _))
  have htotal (x : HexVertex) :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
          ENNReal.ofReal (2*δ) := by
    have he : support = Sum.elim
        (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L (T i) p).2.2)
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
      funext p
      cases p <;> rfl
    have heact : activity = Sum.elim
        (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L (T i) D member a c
          (fun p => rgPlanarPatternSourceMultiplier p.1 A *
            firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)
        (firstStepFamilySourceCombinedSpatialActivity (fun e : {e // e ∈ J} => Sum.inr e.val)
          L (T i) D member a c
          (fun e => firstSourceFreeCoefficient D.weights twist Afree e.val) W B) := by
      funext p
      cases p with
      | inl p => rfl
      | inr e =>
        simp [activity,firstStepFamilySourceCombinedSpatialActivity,firstSourceCombinedCoefficient,
          firstSourceFiniteInputMap,e.property,Function.comp_def]
    rw [he,heact,firstSourceSupportActivity_sum]
    simp_rw [add_mul,ENNReal.tsum_add]
    have hfree := firstStepFamilySourceSpatialFree_rooted_bound L (T i) D member a c
      (3 * (C i).ordinaryMass) u v ρ₀ h.degree_nonneg hv.le hρ₀.le hρ₁
      W B hgram twist htwist J Afree hAfree x
    have hcost : Real.exp (12*a)*(6*Real.exp (2*v)*
        firstStepFamilySourceFreeCost D member (2*Real.exp 1*c) (3 * (C i).ordinaryMass) u)*ρ₀ ≤ H*ρ₀ := by
      have hdegree : 0 ≤ 2 * Real.exp 1 * c := by positivity [h.degree_nonneg]
      have hthin_pos : 0 ≤ firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u := by
        unfold firstStepFamilyThinConstant
        positivity [(C i).ordinaryMass_pos, (C i).externalMass_pos]
      have hsq := pow_le_pow_left₀ hthin_pos (hThin i) 2
      have hfreeCost := (firstStepFamilySourceFreeCost_le D member
        (2 * Real.exp 1 * c) u hdegree hu).trans hsq
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfreeCost (by positivity)) (Real.exp_pos _).le) hρ₀.le
    apply (add_le_add (hinter x) (hfree.trans (ENNReal.ofReal_le_ofReal hcost))).trans
    change ENNReal.ofReal δ + ENNReal.ofReal (H*ρ₀) ≤ _
    rw [← ENNReal.ofReal_add hδ.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hrow' (x : HexVertex) :
      (∑' y, firstStepFamilyEndpointEdges D (2 * a) x y) ≤ ENNReal.ofReal row :=
    (hrow i x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_max_right 1 R) (by norm_num)))
  have hbound := firstTreePatternSeries_bound support activity (firstStepFamilyEndpointEdges D (2*a))
    v hv (ENNReal.ofReal row) (ENNReal.ofReal (2*δ)) hrow'
    (fun x => by rw [← firstTreeSupportActivity_rooted_sum]; exact htotal x) root
  exact hbound

/-- A common marked norm at a prescribed exponent. Its pressure,
row and exterior reserves are specified before temperature and class
(Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem movingFirstStepBulkKernel_markedNorm_slice_uniform_of_prescribedExponent
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) 1 P₀ d G E a₀ M R)
    (a : {x : ℝ // 0 < x}) (hae : 4 * a.val ≤ a₀) (haone : 4 * a.val ≤ 1)
    (hap : 24 * a.val ≤ P₀ / 4) :
    ∃ (ρ : NNReal) (B : ℝ≥0∞), 0 < ρ ∧ B < ⊤ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y)
          a ⟨1, zero_lt_one⟩ ρ ≤ B := by
  obtain ⟨u, r, hu, hr, _, L, T, M₀, hM₀, hcriterion⟩ :=
    coefficientRgSourceCombinedSpatial_slice_uniform_of_prescribedExponent
      hexistence hparity K F h a.val a.property hae haone hap
  have ha₁ : 2 * a.val ≤ 1 := by linarith [a.property]
  let B₀ := 2 * (M₀ * (18 * ENNReal.ofReal (Real.exp (2 * a.val))))
  let B₁ := M₀ * (1 + 36 * ENNReal.ofReal (Real.exp (2 * a.val)))
  refine ⟨⟨r, hr.le⟩, B₀ + B₁, hr, lt_top_iff_ne_top.mpr ?_, ?_⟩
  · exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top hM₀
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)),
        ENNReal.mul_ne_top hM₀ (ENNReal.add_ne_top.mpr
          ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top⟩)⟩
  filter_upwards [hcriterion] with β hβcriterion
  intro hβ ξ hξ Q i y L' T' sites
  let D := K i
  let c : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  have han : 2 * a.val ≤ (C i).externalExponent := by
    linarith [a.property, h.external_exponent i]
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hseries⟩ := hβcriterion hβ ξ hξ Q i y W B hgram (fun _ => 1) (by simp)
  obtain ⟨hactive, hrooted⟩ := movingFirstStepRootedCriterion_of_finiteCarriers
    Q D L (T i) y a.val 1 hr W B hdet hseries
  have hsum (J : Finset FirstSourceEdge) :
      MovingFirstStepSourceDoubleSummable Q D L (T i) sites y r J :=
    movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
      Q D L L (T i) (T i) sites y J a.property.le hM₀ W B hgram hdet
      (hseries J
        (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then (r : ℂ) else 0)
        (fun e => if e ∈ J then (r : ℂ) else 0)
        (fun edge => movingSource_edgeSource_real_norm_le J hr.le edge)
        (fun e he => by simp [he, abs_of_pos hr]))
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    Q D L (T i) sites y a c r hr.le han ha₁ _ _ W B hgram hactive hM₀ hrooted
  rw [movingFirstStepBulkKernel_packing_independent Q D L L' (T i) T' sites y]
  exact movingFirstStepBulkKernel_markedNorm_le_of_rooted
    Q D L (T i) sites y a c ⟨r, hr.le⟩ han ha₁ hr hsum _ _ W B hgram
    hactive hzero hrooted

end TiltedIsing.Impl.RG

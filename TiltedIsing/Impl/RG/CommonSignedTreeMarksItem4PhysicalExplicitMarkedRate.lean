-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactMarkedNorm
import TiltedIsing.Impl.RG.CoefficientRgUniformBulkDefectRate
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceZeroRooted
import TiltedIsing.Impl.RG.FirstStepFamilyQuantitativeSources
import Mathlib.Tactic

/-! # The explicit exterior exponent in the marked packet norm

The first spatial estimate uses both the edge exponent and the pressure
reserve. The sourced interaction retains half that rate. Keeping these
choices explicit allows a comparison with an exterior engineering weight
at the chosen scale.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Lozenge Dimers TiltedIsing.Impl
open scoped BigOperators ENNReal NNReal Topology

/-- Common numerical bounds yield a single dominated thin and fat activity,
with the temperature threshold set before the class. The actual activities
still use the weight and covariance of each class. -/
private theorem physicalItem4_canonicalDomination_at_explicitRate
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a H : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < H ∧
      a = min (min a₀ 1 / 2) (P₀ / 48) ∧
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
  obtain ⟨u, hu, L, T, hfat⟩ := coefficientRgCanonicalParameters_slice_uniform_of_inputs_and_externalInputs
    hexistence hparity K F h.numerical
  let a := min (min a₀ 1 / 2) (P₀ / 48)
  have ha : 0 < a := lt_min (half_pos (lt_min h.exponent_pos one_pos))
    (div_pos h.numerical.pressure_pos (by norm_num))
  have haedge : 2 * a ≤ min a₀ 1 := by
    have h := min_le_left (min a₀ 1 / 2) (P₀ / 48)
    linarith
  have hares : 12 * a ≤ P₀ / 4 := by
    have h := min_le_right (min a₀ 1 / 2) (P₀ / 48)
    linarith
  have hae := haedge.trans (min_le_left a₀ 1)
  have haone := haedge.trans (min_le_right a₀ 1)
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
  refine ⟨u, a, H * Real.exp (6 * a), hu, ha, hae, haone, by positivity, rfl, L, T, ?_, ?_, ?_⟩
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

/-- One quantitative rooted input estimate applies to the actual sourced interaction
on any of the moving classes with common spatial reserves. The majorant
is the bulk diagonal of the temperature-indexed family (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
private theorem physicalItem4_sourceSpatialInteraction_at_explicitRate
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a H : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < H ∧
    a = min (min a₀ 1 / 2) (P₀ / 48) / 2 ∧
    ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
      (∀ i, firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u ≤ H) ∧
      (∀ i x, (∑' y, firstStepFamilyEndpointEdges (K i) (2 * a) x y) ≤ ENNReal.ofReal (8 * R)) ∧
    ∃ C₀ q : ℝ, 0 < C₀ ∧ 0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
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
            ENNReal.ofReal (C₀*Real.exp (-q*Real.rpow β (2/5))) := by
  obtain ⟨u, a, H, hu, ha, hab, ha₁, hH, haEq, L, T, hThin, hrow, hdom⟩ :=
    physicalItem4_canonicalDomination_at_explicitRate
      hexistence hparity K F h
  refine ⟨u, a / 2, H, hu, by positivity, by linarith, by linarith, hH, congrArg (fun x => x / 2) haEq, L, T, hThin, ?_, ?_⟩
  · intro i x
    exact (ENNReal.tsum_le_tsum (fun y => firstStepFamilyEndpointEdges_mono (K i)
      (by linarith : 2 * (a / 2) ≤ 2 * a) x y)).trans (hrow i x)
  have hP : 0 < P₀ / 2 := by positivity [h.numerical.pressure_pos]
  obtain ⟨C₀,q,hC₀,hq,hRate⟩ := firstTreeInputSupportActivity_rate F.bulkDiagonal H (P₀ / 2) hP
  refine ⟨C₀,q,hC₀,hq,?_⟩
  filter_upwards [hdom,hRate] with β hactual hsmall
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
          (firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist a c W B) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (P₀ / 32)) S.val := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _
        (firstStepFamilySourceCanonical_spatialActivity_le Q L (T i) D member twist (a/2) a c
          (6*(a/2)) h.degree_nonneg (by linarith) W B A hA) _
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F.bulkDiagonal β H ξ (P₀ / 2))
            S.val *
            rootedTreeExpWeight (ENNReal.ofReal (P₀ / 32)) S.val := by
      simp_rw [firstTreeSupportActivity_bool
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstStepFamilyCanonicalNodeActivity Q L (T i) D member twist a c W B)]
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
    _ ≤ _ := by
      rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
      have he : (P₀ / 2) / 16 = P₀ / 32 := by ring
      simpa only [he] using hsmall hβ ξ (F.mem_parameterRange_of_slice hξ)
        (firstTreePatchVertexEquiv.symm root)

/-- The actual indexed mixed tree series retains the bulk decay rate
and the linear free-source cost with common reserves across the class. -/
private theorem physicalItem4_sourceCombined_at_explicitRate
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a r : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ r ≤ 6*a ∧
    a = min (min a₀ 1 / 2) (P₀ / 48) / 2 ∧
    ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
    ∃ C₀ q H : ℝ, 0 < C₀ ∧ 0 < q ∧ 0 ≤ H ∧
    ∃ row : ℝ, 0 < row ∧
    (∀ i x, (∑' y, firstStepFamilyEndpointEdges (K i) (2*a) x y) ≤ ENNReal.ofReal row) ∧
    (∀ i member, Real.exp (12*a)*(6*Real.exp (2*(P₀/32))*
      firstStepFamilySourceFreeCost (K i) member (2*Real.exp 1*c)
        (3*(C i).ordinaryMass) u) ≤ H) ∧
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
    (∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) → ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L (T i) p).2.2)
          (firstStepFamilySourceCombinedSpatialActivity (fun p => Sum.inl p) L (T i) D member a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (P₀/32)) S.val) ≤
            ENNReal.ofReal (C₀*Real.exp (-q*Real.rpow β (2/5)))) ∧
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r →
    8*row*(C₀*Real.exp (-q*Real.rpow β (2/5))+H*ρ) ≤ P₀/32 ∧
    ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ),
    (∀ e, ‖A e‖ ≤ ρ) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ) → ∀ root : HexVertex,
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L (T i) (firstSourceFiniteInputMap J p)).2.2)
        (firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstStepFamilyEndpointEdges D (2*a)) root ≤ ENNReal.ofReal (2*(C₀*Real.exp (-q*Real.rpow β (2/5))+H*ρ)) := by
  obtain ⟨u, a, Hthin, hu, ha, hab, ha₁, hHthin, haEq, L, T, hThin, hrow, C₀, q, hC₀, hq, hinteraction⟩ :=
    physicalItem4_sourceSpatialInteraction_at_explicitRate
      hexistence hparity K F h
  let v := P₀ / 32
  have hv : 0 < v := by dsimp [v]; positivity [h.numerical.pressure_pos]
  let row := 8 * max 1 R
  have hrow_pos : 0 < row := by
    have : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
    dsimp [row]
    positivity
  let cap := v / (8 * (row + 1))
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hcapeq : cap * (8 * (row + 1)) = v := div_mul_cancel₀ _ (by positivity)
  let H := Real.exp (12 * a) * (6 * Real.exp (2 * v) * Hthin ^ 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let r := min (6*a) (min 1 (cap/(2*(H+1))))
  have hr : 0 < r := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hr₁ : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrow' (i : ι) (x : HexVertex) :
      (∑' y, firstStepFamilyEndpointEdges (K i) (2*a) x y) ≤ ENNReal.ofReal row :=
    (hrow i x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_max_right 1 R) (by norm_num)))
  have hcost (i : ι) (member : α i) :
      Real.exp (12*a)*(6*Real.exp (2*v)*firstStepFamilySourceFreeCost (K i) member
        (2*Real.exp 1*c) (3*(C i).ordinaryMass) u) ≤ H := by
    have hdegree : 0 ≤ 2 * Real.exp 1 * c := by positivity [h.degree_nonneg]
    have hthin_pos : 0 ≤ firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u := by
      unfold firstStepFamilyThinConstant
      positivity [(C i).ordinaryMass_pos, (C i).externalMass_pos]
    have hsq := pow_le_pow_left₀ hthin_pos (hThin i) 2
    have hfreeCost := (firstStepFamilySourceFreeCost_le (K i) member
      (2 * Real.exp 1 * c) u hdegree hu).trans hsq
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfreeCost (by positivity)) (Real.exp_pos _).le
  refine ⟨u,a,r,hu,ha,hab,ha₁,hr,hr₁,min_le_left _ _,haEq,L,T,C₀,q,H,hC₀,hq,hH,row,hrow_pos,hrow',hcost,?_⟩
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ q hq)).2 (cap/2) (by positivity)
  filter_upwards [hinteraction, hsmall] with β hβsmall hδsmall
  intro hβ ξ hξ Q i D member W B hgram twist htwist
  obtain ⟨hdet,hinter⟩ := hβsmall hβ ξ hξ Q i member W B hgram twist htwist
  refine ⟨hdet,hinter,?_⟩
  intro ρ hρ hρr
  let δ := C₀*Real.exp (-q*Real.rpow β (2/5))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρcap : H*ρ ≤ cap/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(H+1))).mp
      (hρr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith
  have hbudget : 8*row*(δ+H*ρ) ≤ v := by
    have hle : δ+H*ρ ≤ cap := by
      have hδcap : δ ≤ cap/2 := hδsmall.le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8*row)
    nlinarith
  refine ⟨hbudget,?_⟩
  intro J A Afree hA hAfree root
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L (T i) (firstSourceFiniteInputMap J p)).2.2
  let activity := firstStepFamilySourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D member a c
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B
  have hinterA := hinter A (fun e => (hA e).trans (hρr.trans (min_le_left _ _)))
  have htotal (x : HexVertex) :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
          ENNReal.ofReal (δ+H*ρ) := by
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
      (3 * (C i).ordinaryMass) u v ρ h.degree_nonneg hv.le hρ (hρr.trans hr₁)
      W B hgram twist htwist J Afree hAfree x
    have hfreeCap := mul_le_mul_of_nonneg_right (hcost i member) hρ
    apply (add_le_add (hinterA x) (hfree.trans (ENNReal.ofReal_le_ofReal hfreeCap))).trans_eq
    exact (ENNReal.ofReal_add hδ.le (mul_nonneg hH hρ)).symm
  apply firstSourcePatternSeries_le_twice_budget support activity _ v row (δ+H*ρ)
    hv hrow_pos.le (by positivity) (hrow' i) _ hbudget root
  intro x
  rw [← firstTreeSupportActivity_rooted_sum]
  exact htotal x

private theorem markedNorm_mono_radius
    (K : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) {ρ r : ℝ≥0} (hr : ρ ≤ r) :
    firstBulkSourceMarkedNorm K a c ρ ≤ firstBulkSourceMarkedNorm K a c r := by
  unfold firstBulkSourceMarkedNorm
  refine iSup_mono fun z => ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun μ => ?_
  by_cases hz : z ∈ firstBulkSourceMarkedSupport S μ
  · simp only [hz, ite_true]
    apply ENNReal.ofReal_le_ofReal
    have hc := c.property.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ ρ.property (by exact_mod_cast hr) _
  · simp only [hz, ite_false, le_refl]

/-- The compact numerical class controls the actual indexed moving
Taylor kernel at the full prescribed field weight. All norm constants
and the source radius precede temperature, weight and family parameter. -/
theorem physicalItem4_markedRate_at_explicitRate
    [LinearOrder FieldOccurrence] {ι : Type*} {α : ι → Type*}
    {C : ι → FirstStepFamilyConstants} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    (c : {x : ℝ // 0 < x}) (hc : 1 ≤ c.val)
    {P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c.val P₀ d G E a₀ M R) :
    ∃ (a : {x : ℝ // 0 < x}) (r : ℝ≥0) (B q : ℝ),
      2*a.val ≤ a₀ ∧ 2*a.val ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < B ∧ 0 < q ∧
      a.val = min (min a₀ 1 / 2) (P₀ / 48) / 2 ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
      ∀ ρ : ℝ≥0, ρ ≤ r →
        firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (K i) L T sites y) a c ρ ≤
          ENNReal.ofReal (B*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ))) := by
  obtain ⟨u,a,r,hu,ha,hae,ha₁,hr,hr₁,_,haEq,L,T,C₀,q,H,hC₀,hq,hH,_,_,_,_,hcriterion⟩ :=
    physicalItem4_sourceCombined_at_explicitRate hexistence hparity K F h
  obtain ⟨r',hr',hsum⟩ :=
    coefficientRgMovingSourceDoubleSummable_uniform_of_inputs_and_externalInputs
      hexistence hparity K F (h.unitDegree hc)
  let A : {x : ℝ // 0 < x} := ⟨a,ha⟩
  let B := 2 * (1 + 72 * Real.exp (2*a)) * (C₀ * (1 + H) + H)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A,⟨r,hr.le⟩,B,q,hae,ha₁,hr,hr₁,hB,hq,haEq,?_⟩
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ q hq)).2 r hr
  filter_upwards [hcriterion,hsum,hsmall] with β hβcrit hβsum hβsmall
  intro hβ ξ hξ Q i y L' T' sites ρ hρ
  let D := K i
  let e := Real.exp (-q*Real.rpow β (2/5))
  let δ := C₀*e
  have hδ : 0 < δ := by dsimp [δ,e]; positivity
  let rρ := max (ρ : ℝ) δ
  have hrρ : 0 < rρ := hδ.trans_le (le_max_right _ _)
  have hrρr : rρ ≤ r := max_le hρ hβsmall.le
  let b := 2*(δ+H*rρ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let N := ENNReal.ofReal b
  have han := hae.trans (h.external_exponent i)
  obtain ⟨W,Bg,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet,_,hseries⟩ := hβcrit hβ ξ hξ Q i y W Bg hgram (fun _ => 1) (by simp)
  obtain ⟨hactive,hrooted⟩ := movingFirstStepRootedCriterion_of_finiteCarriers
    Q D L (T i) y a c.val hrρ W Bg hdet (hseries rρ hrρ.le hrρr).2
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_sourceRooted
    Q D L (T i) sites y A c rρ hrρ.le han ha₁ _ _ W Bg hgram hactive
    (show N ≠ ⊤ from ENNReal.ofReal_ne_top) hrooted
  rw [movingFirstStepBulkKernel_packing_independent Q D L L' (T i) T' sites y]
  refine (markedNorm_mono_radius _ A c (show ρ ≤ (⟨rρ,hrρ.le⟩ : ℝ≥0) from le_max_left _ _)).trans ?_
  have hmarked := movingFirstStepBulkKernel_markedNorm_le_of_rooted
    Q D L (T i) sites y A c ⟨rρ,hrρ.le⟩ han ha₁ hr'
    (hβsum hβ ξ hξ Q i y L (T i) sites) _ _ W Bg hgram hactive hzero hrooted
  refine hmarked.trans ?_
  change 2 * (N * (18 * ENNReal.ofReal (Real.exp (2*a)))) +
    N * (1 + 36 * ENNReal.ofReal (Real.exp (2*a))) ≤ _
  have hconvert : 2 * (N * (18 * ENNReal.ofReal (Real.exp (2*a)))) +
      N * (1 + 36 * ENNReal.ofReal (Real.exp (2*a))) =
        ENNReal.ofReal ((1 + 72 * Real.exp (2*a)) * b) := by
    dsimp only [N]
    rw [ENNReal.ofReal_mul' hb,
      ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72)]
    simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    ring
  rw [hconvert]
  apply ENNReal.ofReal_le_ofReal
  have hρ' : 0 ≤ (ρ : ℝ) := ρ.property
  have hsumρ : rρ ≤ (ρ : ℝ) + δ :=
    max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left hρ')
  have hbr : b ≤ 2 * ((C₀*(1+H))*e + H*(ρ : ℝ)) := by
    dsimp only [b,δ] at *
    nlinarith [mul_le_mul_of_nonneg_left hsumρ hH]
  have he := (Real.exp_pos (-q*Real.rpow β (2/5))).le
  have hcost : (C₀*(1+H))*e + H*(ρ : ℝ) ≤ (C₀*(1+H)+H)*(e+(ρ : ℝ)) := by
    nlinarith [mul_nonneg (show 0 ≤ C₀*(1+H) from by positivity) hρ',
      mul_nonneg hH (show 0 ≤ e from he)]
  calc
    (1 + 72 * Real.exp (2*a)) * b ≤
        (1 + 72 * Real.exp (2*a)) * (2 * ((C₀*(1+H))*e + H*(ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ ≤ (1 + 72 * Real.exp (2*a)) * (2 * ((C₀*(1+H)+H)*(e+(ρ : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (by norm_num)) (by positivity)
    _ = _ := by unfold B; ring

end TiltedIsing.Impl.RG.Weak51

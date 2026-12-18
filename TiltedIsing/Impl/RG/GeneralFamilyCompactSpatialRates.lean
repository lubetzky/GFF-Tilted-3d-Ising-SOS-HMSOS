-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMixedSource
import TiltedIsing.Impl.RG.FirstStepFamilyQuantitativeSources
import Mathlib.Tactic

/-! # Quantitative first-integration reserves across weight classes

Theorem 5.13 [`thm:bulk-first-step`]. Use a single lower pressure in the diagonal input estimate
and retain its decay rate when adding the pure-source activities.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Classical Filter Lozenge Dimers TiltedIsing.Impl
open scoped BigOperators ENNReal Topology

/-- One quantitative rooted input estimate applies to the actual sourced interaction
on any of the moving classes with common spatial reserves. The majorant
is the bulk diagonal of the temperature-indexed family (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem sourceSpatialInteractionRate_slice_uniform_of_inputs_and_externalInputs
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a H : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < H ∧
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
  obtain ⟨u, a, H, hu, ha, hab, ha₁, hH, L, T, hThin, hrow, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  refine ⟨u, a / 2, H, hu, by positivity, by linarith, by linarith, hH, L, T, hThin, ?_, ?_⟩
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
theorem sourceCombinedSpatialRate_slice_uniform_of_inputs_and_externalInputs
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a r : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧ r ≤ 6*a ∧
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
  obtain ⟨u, a, Hthin, hu, ha, hab, ha₁, hHthin, L, T, hThin, hrow, C₀, q, hC₀, hq, hinteraction⟩ :=
    sourceSpatialInteractionRate_slice_uniform_of_inputs_and_externalInputs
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
  refine ⟨u,a,r,hu,ha,hab,ha₁,hr,hr₁,min_le_left _ _,L,T,C₀,q,H,hC₀,hq,hH,row,hrow_pos,hrow',hcost,?_⟩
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

end TiltedIsing.Impl.RG.Weak51


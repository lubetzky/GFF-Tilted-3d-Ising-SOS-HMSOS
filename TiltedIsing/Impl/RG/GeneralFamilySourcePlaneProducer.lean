-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilySourcePlane
import Mathlib.Tactic

/-! # The marked plane limit on the pilot's actual first step

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Retain the absolute cumulant majorant when imposing the
input-window restrictions. The same majorant also controls removal of
the restrictions at fixed source or field roots.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ENNReal NNReal Topology

local instance generalFamilyAbsoluteTaylorOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The pre-window absolute Taylor bound on the actual cumulant tuples. -/
@[expose] def FirstBulkAbsoluteTaylorAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius : ℝ) (c a : {x : ℝ // 0 < x}) (ρ : ℝ≥0)
    (B : ℝ≥0∞) (twist : Fin 3 → ℂ) : Prop :=
  ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord),
    firstBulkSourceMarkedAbsoluteSeries
      (firstBulkGlobalTaylorCoefficient (firstSourceFiniteInputMap J)
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
        L T D ζ radius 1 sites) a c ρ ≤ B

private theorem bulkFirstStepNode_withAbsoluteTaylor_of_externalInputs_family
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      let δ := C*Real.exp (-c₁*Real.rpow β (2/5))
      FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal δ) twist ∧
      FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 δ C twist ∧
      FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d ∧
      FirstBulkMatchingRecoveryAt Q L T D ζ ∧
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val ρ δ C twist ∧
        FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
        FirstBulkWindowConvergenceAt Q L T D ζ.toFun d c a ρ twist ∧
        FirstBulkMarkedNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkAbsoluteTaylorAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    firstBulkJointBounds_of_externalInputs_family hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,K,C₀,c₁,hR,hR₁,hK,hC₀,hc₁,hbounds⟩ := hnode D hw hD hprofile
  let C := 1+C₀+K
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hCC : C₀ ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist
  dsimp only
  let e := Real.exp (-c₁*Real.rpow β (2/5))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hδ : C₀*e ≤ C*e := mul_le_mul_of_nonneg_right hCC he
  obtain ⟨hs₀,hcard₀,_⟩ := hβbounds hβ ξ hξ Q twist htwist 0 le_rfl hR.le
  have hz : FirstSourcesAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal (C*e)) twist := by
    apply firstSourcesAt_mono_bound Q L T D ζ.toFun d c a 0 _ _ twist _ hs₀
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_zero,add_zero] using hδ
  have hc₀ := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val 0 _ _ _ _
    twist le_rfl hδ hKC hcard₀
  have hscalar₀ : FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 (C*e) C twist := by
    intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a 0 (C*e) C
      twist _ hz hc₀ J A Afree hA hfree site hinj window
  refine ⟨firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a 0 _ twist hz,
    hscalar₀,firstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d,
    firstBulkMatchingRecoveryAt_of_radius hbulk Q L T D ζ
      (by simpa [hD] using hd₁) (by simpa [hw,hD] using hdangle)
      (by simpa [hw,hD] using hmargin),?_⟩
  intro ρ hρR
  obtain ⟨hs,hcard,hmark⟩ := hβbounds hβ ξ hξ Q twist htwist ρ ρ.property hρR
  have hbudget : C₀*e+K*(ρ : ℝ) ≤ C*(C*e+(ρ : ℝ)) := by
    have hδ' : C₀*e ≤ C*(C*e) := hδ.trans (by nlinarith [mul_nonneg hC.le he])
    nlinarith [mul_le_mul_of_nonneg_right hKC ρ.property]
  have hS := firstSourcesAt_mono_bound Q L T D ζ.toFun d c a ρ _ _ twist
    (ENNReal.ofReal_le_ofReal hbudget) hs
  have hc' := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val ρ _ _ _ _
    twist ρ.property hδ hKC hcard
  have houtput :
      ∀ (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (n : ℕ),
      ∀ root : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ∑' m : FirstBulkSourceMultiIndex,
        ENNReal.ofReal (ρ^firstBulkSourceDegree m) *
        firstBulkMarkedPolynomialNorm
          ((firstBulkTupleTaylorCoefficient (firstSourceFiniteInputMap J ∘ i.2) m : ℂ) •
            firstSourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
              (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
              L T D ζ.toFun d c.val (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n)
          (m.support.biUnion firstBulkSourceEdgeOccurrences) a.val root) ≤
        ENNReal.ofReal (C₀*Real.exp (-c₁*Real.rpow β (2/5))+K*ρ) := by
    intro J sites n root
    have heout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hout : Function.Injective (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) := by
      rw [heout]
      exact firstTreeWindowOutput_injective sites n
    have hh := hmark J n (firstTreeWindowSite sites n) (sites.injective.comp Fin.val_injective)
      (fun j => (firstTreeWindowOutput sites n j).1) hout root
    simpa only [heout] using hh
  refine ⟨hS,firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    ?_,firstBulkFastIdentityAt_unscaled_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    firstBulkWindowConvergenceAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _
      ENNReal.ofReal_ne_top twist hS,?_,?_⟩
  · intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a ρ (C*e) C
      twist _ hS hc' J A Afree hA hfree site hinj window
  · intro J sites window
    apply le_trans _ (ENNReal.ofReal_le_ofReal hbudget)
    apply firstBulkWindowTaylorKernel_bound_of_marked _ _ L T D ζ.toFun d sites window a c ρ
    intro n root
    exact houtput J sites n root
  · intro J sites
    unfold firstBulkSourceMarkedAbsoluteSeries
    refine iSup_le fun root => ?_
    apply le_trans _ (ENNReal.ofReal_le_ofReal hbudget)
    refine (firstBulkGlobalTaylorCoefficient_absolute_bound _ _ L T D ζ.toFun d c.val a.val
      sites ρ _ root (fun n => houtput J sites n root)).trans_eq' ?_
    apply tsum_congr
    intro i
    apply tsum_congr
    intro S
    apply tsum_congr
    intro μ
    by_cases hz : root ∈ firstBulkSourceMarkedSupport S μ
    · simp only [hz, ite_true, firstBulkGlobalTaylorCoefficient_norm_scale]
    · simp only [hz, ite_false]

/-- The pilot and its absolute Taylor majorant on one cutoff and one
actual split certificate. The reserve witnesses are those of the joint
bulk estimate, with the same budget used by the input-window norm. -/
theorem generalFamilyFirstStep_withAbsoluteTaylor_of_externalInputs
    (F : Family) (hF : Admissible F) (p : ℝ × ℝ) (hp : p ∈ F.K)
    (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) :
    let w := coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes p.1 p.2 (hF.1.2 p hp))
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (u d b : ℝ) (D : FirstIntegrationCutoff) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C c₁ : ℝ) (s κ : {x : ℝ // 0 < x}) (η : ℝ),
      0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      D.weights = w ∧ D.d.val = d ∧ FirstParametersUsesProfile D firstParametersProfile ∧
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧ s.val ≤ 1 ∧ s.val ≤ d ∧
      0 < η ∧ 2*κ.val*Real.sqrt s.val + η ≤ a.val ∧
      Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) ∧
      (∀ m : ℕ, 1 ≤ m →
        1 ≤ ((2*m : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (2*m)) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (F.D.slice β).betaRange,
        ∃ Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p
          (coefficientRgSlopeMemSlice F.range hp β),
        ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
          GeneralFamilyFirstStepAt Q L T D firstParametersProfile c a R
            (C * Real.exp (-c₁ * Real.rpow β (2/5))) C
            (initialEndpoint_initialBudget s.val η C c₁ β) ε s κ twist ∧
          ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
            FirstBulkAbsoluteTaylorAt Q L T D firstParametersProfile.toFun D.d.val c a ρ
              (ENNReal.ofReal (C*(C * Real.exp (-c₁ * Real.rpow β (2/5))+(ρ : ℝ)))) twist := by
  dsimp only
  let w := coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes p.1 p.2 (hF.1.2 p hp))
  let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepNode_withAbsoluteTaylor_of_externalInputs_family hexistence hparity hbulk w F.D
      firstParametersProfile c
  let D := firstParametersCutoff w d hd hdangle
  obtain ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,hbounds⟩ :=
    hnode D rfl rfl (firstParametersCutoff_usesProfile w d hd hdangle)
  let s : {x : ℝ // 0 < x} := ⟨d / 2, half_pos hd⟩
  let κ : {x : ℝ // 0 < x} := ⟨a.val/8, div_pos a.property (by norm_num)⟩
  let η := a.val/2
  have hsd : s.val ≤ d := by
    dsimp [s]
    linarith
  have hs : s.val ≤ 1 := hsd.trans (hd₁.trans (by norm_num))
  obtain ⟨_,hη,hmargin⟩ := initialEndpoint_spatialChoices a.val s.val a.property s.property hs
  have hlim : Tendsto (initialEndpoint_initialBudget s.val η C c₁) atTop (nhds 0) := by
    have h := initialEndpoint_budget_tendsto_zero s.val η (C*C) c₁ hc₁
    unfold initialEndpoint_initialBudget
    simpa only [mul_assoc] using h
  refine ⟨u,d,b,D,L,T,a,R,C,c₁,s,κ,η,hu,hd,hd₁,hdangle,hexternal,hb,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,hR,hR₁,hC,hc₁,hs,hsd,hη,hmargin,hlim,
    initialEndpoint_scaleExponent_ge_one,?_⟩
  filter_upwards [hbounds, hF.2.2.1] with β hβbounds hβ
  let hξ := coefficientRgSlopeMemSlice F.range hp β
  obtain ⟨Q⟩ := propFermionInputCoefficientSplitting (F.D.slice β) β hβ p hξ
  refine ⟨hβ,Q,?_⟩
  intro twist htwist
  obtain ⟨hwindow,hscalar,htrans,hrecovery,hsource⟩ := hβbounds hβ p hξ Q twist htwist
  have hsplit := fun ρ hρ => (hsource ρ hρ).2.2.2.2.2.2
  have hsource' ρ hρ := by
    obtain ⟨hs, hw, hc, hi, hl, hm, _⟩ := hsource ρ hρ
    exact And.intro hs (And.intro hw (And.intro hc (And.intro hi (And.intro hl hm))))
  refine ⟨⟨hwindow,hscalar,htrans,hrecovery,hsource',?_,?_⟩, hsplit⟩
  · intro sites
    have hzero := (hsource' 0 hR.le).1
    have hraw := ((hzero.1.1 ∅ 0 0 (by intro e; simp) (by intro e he; simp at he)).1 sites).2.1
    simp only [NNReal.coe_zero, add_zero] at hraw
    have hK : anchoredKernelNorm
        (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
        a c ≠ ⊤ := by
      unfold initialEndpoint_bulkSignedKernel
      rw [initialEndpoint_signedEffectiveKernel_anchoredNorm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hraw
    let W := initialEndpoint_physicalInteraction Q L T D twist firstParametersProfile.toFun d
      sites a c hK hdangle hexternal
    have hnormAt (e : ConditionalRGDegreeParameter) (he : 4 / e.val ≤ c.val) :
        conditionalRGInfraredEndpointNorm e s κ W.kernel ≤
          ENNReal.ofReal (initialEndpoint_initialBudget s.val η C c₁ β) := by
      change conditionalRGInfraredEndpointNorm e s κ
        (initialEndpoint_fermiKernel
          (initialEndpoint_bulkSignedKernel Q L T D twist firstParametersProfile.toFun d sites)
          (initialEndpoint_fermiPoints D.weights)) ≤ _
      unfold initialEndpoint_bulkSignedKernel
      rw [initialEndpoint_norm_congr _ _ _
        (initialEndpoint_signedEffectiveKernel_norm _ _ L T D firstParametersProfile.toFun d sites) e s κ]
      have hnorm := initialEndpoint_norm_le
        (firstSourceEffectiveKernel (firstSourceFiniteInputMap ∅)
          (firstSourceCombinedCoefficient Q D.weights twist 0 ∅ 0 ∘ firstSourceFiniteInputMap ∅)
          L T D firstParametersProfile.toFun d sites) (initialEndpoint_fermiPoints D.weights)
        e s κ η a c hs hη hmargin he
      apply (hnorm.trans (mul_le_mul' le_rfl hraw)).trans_eq
      exact (ENNReal.ofReal_mul (by positivity)).symm
    have hbound := hnormAt ε (div_le_div_of_nonneg_right (by norm_num) ε.property.1.le)
    have hreserve := hnormAt (initialEndpoint_reservedDegreeParameter ε) (by
      change 4 / (ε.val / 4) ≤ 16 / ε.val
      rw [div_div_eq_mul_div]
      norm_num)
    exact ⟨W,rfl,rfl,rfl,rfl,hbound,initialEndpoint_momentBudget W ε s κ _ hs hbound,
      (initialEndpoint_localization W).2,initialEndpoint_scaleGain W ε s κ _ hs hreserve⟩
  · intro ρ hρ
    refine ⟨?_,?_⟩
    · intro J sites window r
      have hmarked := (hsource' ρ hρ).2.2.2.2.2 J sites window
      exact (initialEndpoint_sourceMomentNorm_le _ a ⟨a.val/2,half_pos a.property⟩ c ρ r
        (a.val/2) (half_pos a.property) (by dsimp; linarith)).trans
          (mul_le_mul' le_rfl hmarked)
    · intro J A hA v root
      exact initialEndpoint_freeSource_le D.weights twist htwist J A ρ v ρ.property
        (hρ.trans hR₁) hA root

/-- The actual unrestricted plane kernel satisfies the same ordered
estimate and is the limit in the ordered norm at each fixed root.
The absolute majorant is supplied by the joint first-step producer. -/
theorem FirstBulkAbsoluteTaylorAt.orderedRepeatedSource_plane_of_absolute_bound
    {F : Family} {β : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
    {p : ℝ × ℝ} {hp : p ∈ (F.D.slice β).parameterRange}
    {Q : RGCoefficientSplitCertificate (F.D.slice β) β hβ p hp}
    {L : ℕ+} {T : Dimers.PlaneHoneycombMatching} {D : FirstIntegrationCutoff}
    {ζ : FirstParametersProfile} {c a : {x : ℝ // 0 < x}} {R δ C : ℝ}
    {twist : Fin 3 → ℂ}
    (h : ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
      FirstBulkAbsoluteTaylorAt Q L T D ζ.toFun D.d.val c a ρ
        (ENNReal.ofReal (C*(δ+(ρ : ℝ)))) twist)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ R) (m : ℕ) (e : FirstSourceEdge)
    (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (z : FieldOccurrence) :
    let input := firstSourceFiniteInputMap J
    let coefficient := firstSourceBareCoefficient Q D.weights twist J ∘ input
    let n := 2*(m+1)
    let W := fun window μ => initialEndpoint_fermiKernel
      (fun S => firstBulkWindowTaylorKernel input coefficient L T D ζ.toFun D.d.val sites window S μ *
        initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
    let Wplane := fun μ => initialEndpoint_fermiKernel
      (fun S => firstBulkPlaneTaylorKernel input coefficient L T D ζ.toFun D.d.val sites S μ *
        initialEndpoint_supportSign sites S) (initialEndpoint_fermiPoints D.weights)
    ((∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
      let S := Finset.univ.image (initialEndpoint_originalTuple l x)
      ∑' μ : FirstBulkSourceMultiIndex,
        if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
          ENNReal.ofReal (‖Wplane μ n l x‖ * (c.val/4)^n *
            (ρ : ℝ)^firstBulkSourceDegree μ *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
            (Nat.factorial (n-1) : ℝ)) else 0) ≤ ENNReal.ofReal (C*(δ+(ρ : ℝ)))) ∧
    Tendsto (fun window : Finset HexVertex => ∑' l : Fin n → Fin 4, ∑' x : Fin n → HexCoord,
      let S := Finset.univ.image (initialEndpoint_originalTuple l x)
      ∑' μ : FirstBulkSourceMultiIndex,
        if 2 ≤ μ e ∧ z ∈ firstBulkSourceMarkedSupport S μ then
          ENNReal.ofReal (‖W window μ n l x - Wplane μ n l x‖ * (c.val/4)^n *
            (ρ : ℝ)^firstBulkSourceDegree μ *
            Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S μ)) /
            (Nat.factorial (n-1) : ℝ)) else 0) atTop (nhds 0) := by
  dsimp only
  refine ⟨?_,orderedRepeatedSource_root_tendsto_of_absolute_bound _ _ L T D ζ.toFun
    D.d.val sites a c ρ _ ENNReal.ofReal_ne_top (h ρ hρ J sites) m e z⟩
  refine (orderedRepeatedSource_le_rootedSupportSum _ sites _ a c ρ _ (by omega) e z).trans ?_
  exact (le_iSup _ z).trans
    (firstBulkPlaneTaylorKernel_norm_le_of_absolute_bound _ _ L T D ζ.toFun D.d.val
      sites a c ρ _ (h ρ hρ J sites))

end TiltedIsing.Impl.RG.Weak51


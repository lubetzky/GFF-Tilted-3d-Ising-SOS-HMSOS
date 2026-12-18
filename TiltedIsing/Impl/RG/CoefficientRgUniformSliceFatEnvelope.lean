-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformCanonicalFatGain
public import TiltedIsing.Impl.RG.CoefficientRgUniformFirstNodeParameters
public import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
import TiltedIsing.Impl.RG.FirstIntegrationAnchoredFatGain
import Mathlib.Tactic

/-! # One canonical fat-node budget across moving first-step classes -/

public section

open Classical Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Dimers TiltedIsing.Impl

/-- The common fatness tolerances and grid size persist when the support
is recentered to its actual canonical anchor (§5.3 [`sec:first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput)
    (hpressure : FreeLiquidEntropyPressureInput)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε R : {r : ℝ // 0 < r}, ∃ L : ℕ+,
    ∀ w : LiquidHoneycombWeights, ∃ T : Dimers.PlaneHoneycombMatching,
    ∀ P : SelectedPatchPattern, IsFat (coveredRegion (P.tiles : Set _)) ε R →
      ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
        (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) = firstIntegrationCanonicalData L P T ∧
        n = P.edges.card ∧ Set.range S.black = (P.black : Set HexCoord) ∧
        Set.range S.white = (P.white : Set HexCoord) ∧
        Real.exp ((freeDimerPressure w-η)*P.edges.card) ≤ ‖(selectedPatchMatrix S w).det‖ ∧
        (Fintype.card S.Residual : ℝ) ≤ η*P.edges.card ∧
        (Fintype.card S.dual.Residual : ℝ) ≤ η*P.edges.card := by
  obtain ⟨ε,R,L,hgain⟩ := firstIntegrationCanonicalFatGain_uniform_of_externalInputs
    hexistence hpressure η hη
  refine ⟨ε, R, L, fun w => ?_⟩
  obtain ⟨T, hT⟩ := hgain w
  refine ⟨T, fun P hfat => ?_⟩
  let a := firstIntegrationSupportOrigin P
  let Q := firstIntegrationRecenter P
  have hQ : IsFat (coveredRegion (Q.tiles : Set _)) ε R :=
    firstIntegrationPattern_translate_fat P (-a) ε R hfat
  obtain ⟨n,t,S,heq,hn,hB,hW,hdet,hr,hrw,_⟩ := hT Q 0 hQ
  have hc : Q.edges.card = P.edges.card := firstIntegrationPattern_translate_card P (-a)
  have hb : Set.range (S.translate a).black = (P.black : Set HexCoord) := by
    rw [firstIntegrationSupport_black_range_translate,hB,← Finset.coe_image,
      ← firstIntegrationPattern_translate_black]
    exact congrArg (fun Q => (Q.black : Set HexCoord)) (firstIntegrationRecenter_restore P)
  have hw : Set.range (S.translate a).white = (P.white : Set HexCoord) := by
    rw [firstIntegrationSupport_white_range_translate,hW,← Finset.coe_image,
      ← firstIntegrationPattern_translate_white]
    exact congrArg (fun Q => (Q.white : Set HexCoord)) (firstIntegrationRecenter_restore P)
  refine ⟨n,t,S.translate a,?_,hn.trans hc,hb,hw,?_,?_,?_⟩
  · change firstIntegrationDataTranslate a ⟨n,t,S⟩ = _
    rw [heq]
    rfl
  · simpa only [selectedPatchMatrix_translate,hc] using hdet
  · simpa only [selectedPatch_residual_card_translate,hc] using hr
  · simpa only [firstIntegrationSupport_dual_translate,selectedPatch_residual_card_translate,hc]
      using hrw

/-- One fatness threshold works across the class index and temperature
slices once the numerical margin is uniform (the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). The same grid size serves every class. The tiling
witness follows the class's weights. -/
theorem coefficientRgCanonicalParameters_slice_uniform_of_inputs_and_externalInputs
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E : ℝ}
    (h : CoefficientRgFirstNodeUniformInputs C (fun i => freeDimerPressure (K i).weights)
      c P₀ d G E) :
    ∃ u : ℝ, 0 < u ∧ ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ i, let D := K i
    ∀ member : α i,
    ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
    FirstStepFamilyGramRepresentation D.covariance D.weights member (3*(C i).ordinaryMass) u W B →
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) (P,true)).2.2 D.weights).det ≠ 0 ∧
      firstStepFamilyPaddedPatchEnvelope D member (firstTreeCanonicalInputData L (T i) (P,true)).2.2 c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,true)) W B ≤
        Real.exp ((-freeDimerPressure D.weights/2)*(rgPlanarPatternSize P : ℝ)) := by
  obtain ⟨u, η, ε₀, hu, hη, hε₀, hmargin⟩ := coefficientRgFirstNode_uniformParameters_of_inputs h
  obtain ⟨ε, R, L, hgain⟩ := firstIntegrationAnchoredFatGain_uniform_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) η hη
  choose T hT using fun i => hgain (K i).weights
  refine ⟨u, hu, L, T, ?_⟩
  have heps : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q i D member W B hgram twist htwist P hactive
  have hc : 0 ≤ c := h.degree_nonneg
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds (F.slice β) β hβ ξ hξ
  have hcoeff := (hQ₀ D.weights twist htwist P).2
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hcoeff
  have hfat := firstNodePattern_isFat_of_fat (F.slice β) β hβ ξ hξ P
    (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
  obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hT i (firstNodePattern P) hfat
  have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
  have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
    rw [← hn] at hcount
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hdet' : Real.exp ((freeDimerPressure D.weights-η)*n) ≤
      ‖(selectedPatchMatrix S D.weights).det‖ := by simpa only [← hn] using hdet
  have hnonzero : (selectedPatchMatrix S D.weights).det ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le hdet')
  have hcanonical : (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) (P,true)).2.2
      D.weights).det ≠ 0 := by
    let det := fun data : Σ n t, SelectedPatchSupport n t =>
      (selectedPatchMatrix data.2.2 D.weights).det
    change det ⟨n,t,S⟩ ≠ 0 at hnonzero
    rw [heq] at hnonzero
    exact hnonzero
  refine ⟨hcanonical,?_⟩
  apply firstStepFamilyCanonicalFatEnvelope_of_packed_bound Q L (T i) D member twist c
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
  exact hmargin i η ((F.slice β).epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

end TiltedIsing.Impl.RG

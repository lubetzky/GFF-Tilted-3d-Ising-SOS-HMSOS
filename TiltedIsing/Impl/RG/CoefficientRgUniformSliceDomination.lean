-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceFatEnvelope
import Mathlib.Tactic

/-! # A uniform ordinary input envelope for the moving first integration -/

public section

open Classical Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Dimers TiltedIsing.Impl

/-- Extra numerical bounds for the spatial tree weights, on the same
moving classes as the fat-node margin (the proof of Proposition 5.12 [`prop:conditional-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
structure CoefficientRgFirstStepSpatialUniformInputs {ι : Type*}
    (C : ι → FirstStepFamilyConstants) (P : ι → ℝ) (c P₀ d G E a₀ M R : ℝ) : Prop where
  numerical : CoefficientRgFirstNodeUniformInputs C P (2 * Real.exp 1 * c) P₀ d G E
  degree_nonneg : 0 ≤ c
  exponent_pos : 0 < a₀
  row_exponent : ∀ i, a₀ ≤ (C i).rowExponent
  external_exponent : ∀ i, a₀ ≤ (C i).externalExponent
  external_mass : ∀ i, (C i).externalMass ≤ M
  row_mass : ∀ i, (C i).rowMass ≤ R

/-- Common numerical bounds yield a single dominated thin and fat activity,
with the temperature threshold set before the class. The actual activities
still use the weight and covariance of each class. -/
theorem coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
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
  obtain ⟨a, ha, haedge, hares, _⟩ := firstTreeSpatialExponent_exists
    (min a₀ 1) (P₀ / 4) (lt_min h.exponent_pos zero_lt_one)
      (by positivity [h.numerical.pressure_pos])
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
  refine ⟨u, a, H * Real.exp (6 * a), hu, ha, hae, haone, by positivity, L, T, ?_, ?_, ?_⟩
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

end TiltedIsing.Impl.RG

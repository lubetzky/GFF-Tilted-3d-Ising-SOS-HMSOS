-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import Mathlib.Tactic

/-! # The compact signed first step at a prescribed spatial exponent -/

public section

namespace TiltedIsing.Impl.RG

open Classical Dimers Filter Grassmann Lozenge
open scoped BigOperators ENNReal Topology

private theorem canonicalDomination_at_exponent_of_spatialInputs
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R)
    (a : {x : ℝ // 0 < x}) (haEdge : 2 * a.val ≤ a₀)
    (haPressure : 12 * a.val ≤ P₀ / 4) :
    ∃ u H : ℝ, 0 < u ∧ 0 < H ∧
      ∃ L : ℕ+, ∃ T : ι → Dimers.PlaneHoneycombMatching,
      (∀ i, firstStepFamilyThinConstant (C i) (2 * Real.exp 1 * c) u ≤ H) ∧
      (∀ i x, (∑' y, firstStepFamilyEndpointEdges (K i) (2 * a.val) x y) ≤ ENNReal.ofReal (8 * R)) ∧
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
  refine ⟨u, H * Real.exp (6 * a.val), hu, mul_pos hH (Real.exp_pos _), L, T, ?_, ?_, ?_⟩
  · intro i
    refine (hThin i).trans (le_mul_of_one_le_right hH.le ?_)
    exact Real.one_le_exp (mul_nonneg (by norm_num) a.property.le)
  · intro i x
    exact (firstStepFamilyEndpointEdges_row_le (K i) (2 * a.val) (haEdge.trans (h.row_exponent i)) x).trans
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
      (freeDimerPressure D.weights) W B (haPressure.trans (by linarith [h.numerical.pressure i])) P
      (fun hactive => (hfat' P hactive).2)).trans
    unfold firstTreeFatPatternActivity
    split_ifs with hP
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith [h.numerical.pressure i])
          (Nat.cast_nonneg _)))
    · exact le_rfl

/-- The compact-uniform anchored estimate holds at a prescribed exponent
paying the row, exterior and pressure reserves. This allows the spatial
weight to be proportional to `√s₀` and leaves the dimensionless endpoint
weight available before the cutoff (Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingFirstStep_anchoredRate_uniform_at_exponent_of_spatialInputs
    [LinearOrder FieldOccurrence]
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ} (hc : 0 < c)
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R)
    (a : {x : ℝ // 0 < x}) (haEdge : 2 * a.val ≤ a₀)
    (haOne : 2 * a.val ≤ 1) (haPressure : 12 * a.val ≤ P₀ / 4) :
    ∃ Cd cd : ℝ, 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ, ∀ i (y : α i),
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        anchoredKernelNorm (movingFirstStepSignedKernel Q (K i) L T 1 sites y) a ⟨c, hc⟩ ≤
          ENNReal.ofReal (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
  obtain ⟨u, H, hu, _, L, T, _, hrow, hdom⟩ :=
    canonicalDomination_at_exponent_of_spatialInputs
      hexistence hparity K F h a haEdge haPressure
  let P := P₀ / 2
  have hP : 0 < P := half_pos h.numerical.pressure_pos
  obtain ⟨E, cd, hE, hcd, hrate⟩ :=
    firstTreeAdmissiblePatternSeries_rate_uniform_of_row F.bulkDiagonal H P hP
      (8 * max 1 R) (by positivity)
  let degree : {x : ℝ // 0 < x} := ⟨c, hc⟩
  refine ⟨36 * Real.exp (2 * a.val) * E, cd, by positivity, hcd, ?_⟩
  filter_upwards [hdom, hrate] with β hdom hrate
  intro hβ ξ hξ Q i y L' T' sites
  let D := K i
  let δ := ENNReal.ofReal (E * Real.exp (-cd * Real.rpow β (2 / 5)))
  have hbudget : 2 * (δ * (18 * ENNReal.ofReal (Real.exp (2 * a.val)))) =
      ENNReal.ofReal ((36 * Real.exp (2 * a.val) * E) * Real.exp (-cd * Real.rpow β (2 / 5))) := by
    have hδ : 0 ≤ E * Real.exp (-cd * Real.rpow β (2 / 5)) := by positivity
    calc
      _ = ENNReal.ofReal (2 * ((E * Real.exp (-cd * Real.rpow β (2 / 5))) *
            (18 * Real.exp (2 * a.val)))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul hδ,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
        norm_num only [ENNReal.ofReal_ofNat]
        rfl
      _ = _ := congrArg ENNReal.ofReal (by ring)
  obtain ⟨W, B, hgram, _⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
  obtain ⟨hdet, hthin, hfat⟩ := hdom hβ ξ hξ Q i y W B hgram (fun _ => 1) (by simp)
  have hroot (x : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L (T i) D y (fun _ => 1) a c W B)
      F.bulkDiagonal β H ξ P hthin hfat _ x).trans
      (hrate (F.bulkDiagonal_mem_betaRange hβ) ξ (F.mem_parameterRange_of_slice hξ)
        (firstStepFamilyEndpointEdges D (2 * a.val))
        (fun x => (hrow i x).trans
          (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right 1 R))) x)
  rw [movingFirstStepSignedKernel_packing_independent Q D L L' (T i) T' 1 sites y]
  apply movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L (T i) D y sites a degree _
    ENNReal.ofReal_ne_top
  intro n root
  let site := firstTreeWindowSite sites n
  let colour := fun j => (firstTreeWindowOutput sites n j).1
  have hinj : Function.Injective site := sites.injective.comp Fin.val_injective
  have he : (fun j => (colour j, firstTreeOutputCoordinate site j)) =
      firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  rw [← he, ← hbudget]
  exact (ENNReal.tsum_le_tsum (fun j =>
    (firstStepFamilySourceSeries_markedNorm_eq Q L (T i) D y (fun _ => 1) a c site
      (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet j).le)).trans
    (firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L (T i) D y (fun _ => 1)
      a degree a.property.le (C i).externalExponent_pos.le (haEdge.trans (h.external_exponent i)) haOne
      hc.le (D.external_summable y) site hinj colour root (3 * (C i).ordinaryMass) u W B hgram δ hroot)

end TiltedIsing.Impl.RG

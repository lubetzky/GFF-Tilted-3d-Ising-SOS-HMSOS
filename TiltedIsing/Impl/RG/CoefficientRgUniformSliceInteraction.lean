-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceDomination
import Mathlib.Tactic

/-! # Compact-uniform rooted interaction estimates with sources -/

public section

open Classical Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Dimers TiltedIsing.Impl

/-- One rooted input estimate applies to the actual sourced interaction
on any of the moving classes with common spatial reserves. The majorant
is the bulk diagonal of the temperature-indexed family (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgSourceSpatialInteraction_slice_uniform_of_inputs_and_externalInputs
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
  obtain ⟨u, a, H, hu, ha, hab, ha₁, hH, L, T, hThin, hrow, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  refine ⟨u, a / 2, H, hu, by positivity, by linarith, by linarith, hH, L, T, hThin, ?_, ?_⟩
  · intro i x
    exact (ENNReal.tsum_le_tsum (fun y => firstStepFamilyEndpointEdges_mono (K i)
      (by linarith : 2 * (a / 2) ≤ 2 * a) x y)).trans (hrow i x)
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

end TiltedIsing.Impl.RG

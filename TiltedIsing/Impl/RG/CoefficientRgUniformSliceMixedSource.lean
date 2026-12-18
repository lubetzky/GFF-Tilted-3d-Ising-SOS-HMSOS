-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformSliceInteraction
import Mathlib.Tactic

/-! # Uniform mixed-source tree summation on the moving classes -/

public section

open Classical Filter
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

open Lozenge Dimers TiltedIsing.Impl

/-- The mixed interaction and free-source tree has one convergent rooted
majorant on the compact-uniform numerical class. Its radius, row budget
and rooted bound are fixed before the temperature and class index
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgSourceCombinedSpatial_slice_uniform_of_inputs_and_externalInputs
    {ι : Type*} {α : ι → Type*} {C : ι → FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : ∀ i, FirstStepFamilyData (α i) (C i)) (F : TemperatureIndexedFamily Ξ)
    {c P₀ d G E a₀ M R : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs C
      (fun i => freeDimerPressure (K i).weights) c P₀ d G E a₀ M R) :
    ∃ u a r : ℝ, 0 < u ∧ 0 < a ∧ 2 * a ≤ a₀ ∧ 2 * a ≤ 1 ∧ 0 < r ∧ r ≤ 1 ∧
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
  obtain ⟨u, a, Hthin, hu, ha, hab, ha₁, hHthin, L, T, hThin, hrow, hinteraction⟩ :=
    coefficientRgSourceSpatialInteraction_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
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
  refine ⟨u, a, ρ₀, hu, ha, hab, ha₁, hρ₀, hρ₁, L, T, B₀, hB₀, ?_⟩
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

end TiltedIsing.Impl.RG

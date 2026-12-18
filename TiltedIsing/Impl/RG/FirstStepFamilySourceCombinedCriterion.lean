-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceSpatialCriterion
public import TiltedIsing.Impl.RG.FirstStepFamilySourceFreeSpatial
public import TiltedIsing.Impl.RG.FirstSourcesCanonicalConvergence
public import TiltedIsing.Impl.RG.FirstSourcesSpatialCriterion
import Mathlib.Tactic

/-! # Uniform mixed-source tree criterion for the whole cutoff class

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The common polydisc radius is
chosen using the numerical class constants before any member or source set.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Actual interaction and pure-source activities have one finite rooted
bound on a common positive source polydisc, uniformly over the class. -/
theorem firstStepFamilySourceCombinedSpatialCriterion_of_smallScale_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32) :
    ∃ u a R : ℝ, 0 < u ∧ 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧ 0 < R ∧ R ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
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
    firstStepFamilySourceSpatialInteractionCriterion_of_smallScale_and_externalInputs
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

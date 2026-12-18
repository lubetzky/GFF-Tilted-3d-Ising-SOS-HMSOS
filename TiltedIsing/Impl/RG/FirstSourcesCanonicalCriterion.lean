-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesSupportAggregation
public import TiltedIsing.Impl.RG.FirstTreesCanonicalDomination
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
import Mathlib.Tactic

/-! # The paid source criterion for the canonical thin/fat family

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. All interaction activities retain their actual selected
matrices and coefficient certificate. The source radius is chosen before
the temperature, source set, and source locations.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl

/-- Reflection preserves the anchored, exponentially weighted activity sum. -/
theorem firstSourceSupportActivity_image_rooted {P X Y : Type*} [DecidableEq Y]
    (e : X ≃ Y) (support : P → Finset X) (activity : P → ℝ≥0∞)
    (v : ℝ≥0∞) (root : Y) :
    (∑' S : {S : Finset Y // root ∈ S},
      firstTreeSupportActivity (fun p => (support p).image e) activity S.val *
        rootedTreeExpWeight v S.val) =
    ∑' S : {S : Finset X // e.symm root ∈ S},
      firstTreeSupportActivity support activity S.val * rootedTreeExpWeight v S.val := by
  simp_rw [firstTreeSupportActivity_rooted_sum]
  apply tsum_congr
  intro p
  have hm : root ∈ (support p).image e ↔ e.symm root ∈ support p := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro h
      exact ⟨e.symm root,h,e.apply_symm_apply root⟩
  simp only [hm,rootedTreeExpWeight,Finset.card_image_of_injective _ e.injective]

/-- Pointwise activity domination passes to support fibers. -/
theorem firstSourceSupportActivity_mono {P X : Type*}
    (support : P → Finset X) {b c : P → ℝ≥0∞} (h : ∀ p, b p ≤ c p)
    (S : Finset X) :
    firstTreeSupportActivity support b S ≤ firstTreeSupportActivity support c S :=
  ENNReal.tsum_le_tsum (fun p => h p.val)

/-- Edge exponentials consume only the existing canonical size reserve.
This bound is on the actual determinant-divided envelope. -/
theorem firstSourceCanonical_envelope_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (twist : Fin 3 → ℂ) (ζ : ℝ × ℝ → ℂ) (d b a c ρ : ℝ) (hc : 0 ≤ c)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (A : (HexVertex × HexVertex) → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) (hρ : ρ ≤ 12*a)
    (p : FirstTreeCanonicalInput) :
    ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
      D ζ d b (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B) ≤ firstTreeCanonicalNodeActivity Q L T D twist ζ d b a c W B p := by
  have hm : ‖rgPlanarPatternSourceMultiplier p.1 A‖ ≤
      Real.exp (12*a*(rgPlanarPatternSize p.1 : ℝ)) := by
    unfold rgPlanarPatternSourceMultiplier
    rw [norm_prod]
    calc
      _ ≤ ∏ e ∈ rgPlanarPatternEdges p.1, Real.exp (12*a) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro e he
        exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ((hA e).trans hρ))
      _ = _ := by
        rw [Finset.prod_const,← Real.exp_nat_mul,rgPlanarPatternEdges_card]
        congr 1
        ring
  have hnonneg := firstTreePaddedPatchEnvelope_nonneg
    (firstTreeCanonicalInputData L T p).2.2 D ζ d b (2*Real.exp 1*c) (by positivity)
      (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B
  apply ENNReal.ofReal_le_ofReal
  have he : firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
      D ζ d b (2*Real.exp 1*c)
      (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p)
      W B = ‖rgPlanarPatternSourceMultiplier p.1 A‖ *
        firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
          D ζ d b (2*Real.exp 1*c) (firstTreeCanonicalInputCoefficient Q D.weights twist p) W B := by
    simp only [firstTreePaddedPatchEnvelope,mul_div_assoc,norm_mul,mul_assoc]
  rw [he,mul_comm]
  exact mul_le_mul_of_nonneg_left hm hnonneg

/-- Canonical paid interaction activities obey the weighted anchored
criterion, uniformly on a nonzero edge-source polydisc. The reserve and
all coefficient and determinant estimates are discharged internally.
Only the honeycomb-parity and free-liquid inputs are assumed. -/
theorem firstSourceCanonicalInteractionCriterion_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G) ∧
      Summable (fun z => firstIntegrationSpatialWeight b z *
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 12*a) →
      ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (fun p : FirstTreeCanonicalInput => ENNReal.ofReal
            (firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2
              D ζ.toFun d b (2*Real.exp 1*c)
              (rgPlanarPatternSourceMultiplier p.1 A *
                firstTreeCanonicalInputCoefficient Q D.weights twist p) W B)) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val) ≤
            ENNReal.ofReal δ := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hdom⟩ := firstTreeCanonicalDomination_of_externalInputs
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,K,G,ha,hab,ha₁,hK,hG,hs,hrow,hactual⟩ := hdom D hw hD hprofile
  refine ⟨W,B,hgram,L,T,a,G,ha,hG,hrow,hs,?_⟩
  intro δ hδ
  have hP : 0 < freeDimerPressure w/2 := by
    have := (fatPatternPositivePressure w).2
    positivity
  filter_upwards [hactual,firstTreeInputSupportActivity_small F K (freeDimerPressure w/2)
    hP δ hδ] with β hβactual hβsmall
  intro hβ ξ hξ Q twist htwist
  obtain ⟨hdet,ht,hf⟩ := hβactual hβ ξ hξ Q twist htwist
  refine ⟨hdet,?_⟩
  intro A hA root
  have hsupport (p : FirstTreeCanonicalInput) :
      firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2 =
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv :=
    firstTreeCanonicalInputData_support L T p
  simp_rw [hsupport]
  calc
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p : FirstTreeCanonicalInput => (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
          (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val := by
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _
        (firstSourceCanonical_envelope_le Q L T D twist ζ.toFun d b a c (12*a) hc W B A hA le_rfl) _
    _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ (freeDimerPressure w/2)) S.val *
            rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val := by
      simp_rw [firstTreeSupportActivity_bool
        (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
        (firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d b a c W B)]
      apply ENNReal.tsum_le_tsum
      intro S
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact firstSourceSupportActivity_mono _ (fun P => add_le_add (ht P) (hf P)) _
    _ ≤ _ := by
      rw [firstSourceSupportActivity_image_rooted,firstTreeInputPatternActivity_pushforward]
      have he : (freeDimerPressure w/2)/16 = freeDimerPressure w/32 := by ring
      simpa only [he] using hβsmall hβ ξ hξ (firstTreePatchVertexEquiv.symm root)

end TiltedIsing.Impl.RG

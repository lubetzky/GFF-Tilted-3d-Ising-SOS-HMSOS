-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCanonicalCriterion
public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic

/-! # Uniform paid mixed-source tree convergence

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The extra vertices are actual free quadratic sources;
their envelope includes both slow convolution and integrated Gram costs.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers TiltedIsing.Impl

/-- A finite-source family's literal paid vertex envelope. -/
noncomputable def firstSourceFinitePaidActivity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d b c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ) :
    FirstSourceFiniteInput J → ℝ≥0∞ :=
  Sum.elim
    (fun p => ENNReal.ofReal
      (firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T p).2.2 D ζ d b c
        (rgPlanarPatternSourceMultiplier p.1 A * firstTreeCanonicalInputCoefficient Q D.weights twist p) W B))
    (fun e => ENNReal.ofReal (firstTreePaddedPatchEnvelope (firstSourceFreePatch e.val)
      D ζ d b c (firstSourceFreeCoefficient D.weights twist Afree e.val) W B))

/-- The mixed physical envelope has a finite labelled-tree series on
a uniform positive source polydisc. The radius precedes temperature and
the entire source set; the actual canonical family needs no extra
rooted-envelope assumption. The inputs are exactly the honeycomb-parity and free-liquid inputs.
-/
theorem firstSourceCombinedCriterion_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      Summable (fun z => firstIntegrationSpatialWeight b z *
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a ρ₀ : ℝ, 0 < a ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
        (Afree : FirstSourceEdge → ℂ),
      (∀ e, ‖A e‖ ≤ ρ₀) → (∀ e ∈ J, ‖Afree e‖ ≤ ρ₀) →
      ∀ root : HexVertex,
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
        (firstSourceFinitePaidActivity Q L T D ζ.toFun d b (2*Real.exp 1*c) W B twist J A Afree)
        (firstTreeFastEndpointEdges D (2*a)) root ≤ C := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hcriterion⟩ :=
    firstSourceCanonicalInteractionCriterion_of_externalInputs hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,G,ha,hG,hrow,hs,hinteraction⟩ := hcriterion D hw hD hprofile
  let v := freeDimerPressure w/32
  have hv : 0 < v := by have := (fatPatternPositivePressure w).2; dsimp [v]; positivity
  let δ := v/(16*(G+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let H := 6*Real.exp (2*v)*firstSourceFreeCost D ζ.toFun d b (2*Real.exp 1*c)
    (3*(1+fatPatternGramConstant w)) u
  have hH : 0 ≤ H := by
    have := firstSourceFreeCost_nonneg D ζ.toFun d b (2*Real.exp 1*c)
      (3*(1+fatPatternGramConstant w)) u (by positivity)
    dsimp [H]
    positivity
  let ρ₀ := min (12*a) (min 1 (δ/(H+1)))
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
  let C := ENNReal.ofReal (2*δ)/(1-q)
  have hC : C ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ne_of_gt (tsub_pos_iff_lt.mpr hq))
  refine ⟨W,B,hgram,hs,L,T,a,ρ₀,ha,hρ₀,hρ₁,C,hC,?_⟩
  filter_upwards [hinteraction δ hδ] with β hβsmall
  intro hβ ξ hξ Q twist htwist
  refine ⟨(hβsmall hβ ξ hξ Q twist htwist).1,?_⟩
  intro J A Afree hA hAfree root
  let support := fun p : FirstSourceFiniteInput J => firstTreePatchSupport
    (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2
  let activity := firstSourceFinitePaidActivity Q L T D ζ.toFun d b
    (2*Real.exp 1*c) W B twist J A Afree
  have hinter := (hβsmall hβ ξ hξ Q twist htwist).2 A
    (fun e => (hA e).trans (min_le_left _ _))
  have htotal (x : HexVertex) :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeSupportActivity support activity S.val * rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤
          ENNReal.ofReal (2*δ) := by
    dsimp only [support,activity,firstSourceFinitePaidActivity]
    rw [firstSourceFiniteInput_supportActivity]
    simp_rw [add_mul,ENNReal.tsum_add]
    apply (add_le_add (hinter x)
      (firstSourcePaidSupportActivity_rooted_bound D ζ.toFun d b (2*Real.exp 1*c)
        (3*(1+fatPatternGramConstant w)) u v ρ₀ (by positivity) hv.le hρ₀.le hρ₁
        W B hgram twist htwist J Afree hAfree x)).trans
    change ENNReal.ofReal δ + ENNReal.ofReal (H*ρ₀) ≤ _
    rw [← ENNReal.ofReal_add hδ.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound := firstTreePatternSeries_bound support activity (firstTreeFastEndpointEdges D (2*a))
    v hv (ENNReal.ofReal G) (ENNReal.ofReal (2*δ)) hrow
    (fun x => by rw [← firstTreeSupportActivity_rooted_sum]; exact htotal x) root
  exact hbound

end TiltedIsing.Impl.RG

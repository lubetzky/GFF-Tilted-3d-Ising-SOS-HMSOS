-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAssembly
public import TiltedIsing.Impl.RG.FirstSourcesQuantitativeRooted
import Mathlib.Tactic

/-! # Quantitative first-step source bounds

Proposition 5.12 [`prop:conditional-first-step`]. Interaction activity can be made arbitrarily small
after the cutoff is fixed. Pure sources add a linear radius budget.
The same constants then control both the anchored kernel and the
extensive constant, together with the actual analytic Gaussian identity.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- Explicit scalar factor in the passage from input rooting to the
global anchored source norm and extensive constant. -/
theorem firstSourceAssemblyConstant_ofReal (a t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (2*t)+2*(ENNReal.ofReal (2*t)*(18*ENNReal.ofReal (Real.exp (2*a)))) =
      ENNReal.ofReal ((2+72*Real.exp (2*a))*t) := by
  have h2 : ENNReal.ofReal (2*t) = 2*ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hκ : ENNReal.ofReal (2+72*Real.exp (2*a)) = 2+72*ENNReal.ofReal (Real.exp (2*a)) := by
    rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72)]
    norm_num
  rw [h2,ENNReal.ofReal_mul (by positivity : 0 ≤ 2+72*Real.exp (2*a)),hκ]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- After fixing the cutoff, the canonical interaction part is
arbitrarily small and pure edge sources contribute O(rho), uniformly
in windows and source locations. All source analytic and Gaussian
identity clauses are retained. This is the quantitative application
needed for the conditional first-step proposition. -/
theorem firstStepSourceBounds_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R K : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 ≤ K ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (ε+K*ρ)) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hcriterion⟩ :=
    firstSourceCanonicalSpatialInteractionCriterion_of_externalInputs hexistence hparity w F ζ c.val c.property.le
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,G,ha,hab,ha₁,hG,hrow,hs,hinteraction⟩ :=
    hcriterion D hw hD hprofile
  let v := freeDimerPressure w/32
  have hv : 0 < v := by have := (fatPatternPositivePressure w).2; dsimp [v]; positivity
  let H := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D ζ.toFun d b
    (2*Real.exp 1*c.val) (3*(1+fatPatternGramConstant w)) u)
  have hc : 0 ≤ c.val := c.property.le
  have hH : 0 ≤ H := by
    have := firstSourceFreeCost_nonneg D ζ.toFun d b (2*Real.exp 1*c.val)
      (3*(1+fatPatternGramConstant w)) u (by positivity)
    dsimp [H]; positivity
  let cap := v/(8*(G+1))
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hcapeq : cap*(8*(G+1)) = v := div_mul_cancel₀ _ (by positivity)
  let R := min (6*a) (min 1 (cap/(2*(H+1))))
  have hR : 0 < R := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  have hR₁ : R ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hRa : R ≤ 6*a := min_le_left _ _
  have hRc : R ≤ cap/(2*(H+1)) := (min_le_right _ _).trans (min_le_right _ _)
  let κ := 2+72*Real.exp (2*a)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let K := κ*H
  have hK : 0 ≤ K := mul_nonneg hκ.le hH
  refine ⟨L,T,⟨a,ha⟩,R,K,hR,hR₁,hK,?_⟩
  intro ε hε
  let δ := min (ε/κ) (cap/2)
  have hδ : 0 < δ := lt_min (div_pos hε hκ) (by positivity)
  have hδcap : δ ≤ cap/2 := min_le_right _ _
  have hκδ : κ*δ ≤ ε := by
    have he := (le_div_iff₀ hκ).mp (min_le_left (ε/κ) (cap/2))
    simpa only [mul_comm] using he
  filter_upwards [hinteraction δ hδ] with β hβsmall
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  obtain ⟨hdet,hinter⟩ := hβsmall hβ ξ hξ Q twist htwist
  have hρ₁ : ρ ≤ 1 := hρR.trans hR₁
  have hρcap : H*ρ ≤ cap/2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(H+1))).mp (hρR.trans hRc)
    nlinarith
  have ht : 0 ≤ δ+H*ρ := by positivity
  have hsmall : 8*G*(δ+H*ρ) ≤ v := by
    have hle : δ+H*ρ ≤ cap := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8*G)
    nlinarith
  have hroot (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ ρ)
      (root : HexVertex) :
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
        (firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ.toFun d b a c.val
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstTreeFastEndpointEdges D (2*a)) root ≤ ENNReal.ofReal (2*(δ+H*ρ)) := by
    apply firstSourcePatternSeries_le_twice_budget _ _ _ v G (δ+H*ρ) hv hG.le ht hrow _ hsmall root
    intro x
    rw [← firstTreeSupportActivity_rooted_sum]
    exact firstSourceCombinedSpatial_budget_le Q L T D ζ.toFun d b a c.val
      (3*(1+fatPatternGramConstant w)) u v δ ρ c.property.le hv.le hδ.le hρ.le hρ₁
      W B hgram twist htwist J A Afree hfree
      (hinter A (fun e => (hA e).trans (hρR.trans hRa))) x
  have happ := firstSourcesAt_of_spatialRooted Q w L T D ζ.toFun d b a u ρ c ha hb hab ha₁ hρ
    W B hgram hs twist hdet (ENNReal.ofReal (2*(δ+H*ρ))) ENNReal.ofReal_ne_top hroot
  rw [firstSourceAssemblyConstant_ofReal a (δ+H*ρ) ht] at happ
  apply firstSourcesAt_mono_bound Q L T D ζ.toFun d c ⟨a,ha⟩ ρ _ _ twist _ happ
  apply ENNReal.ofReal_le_ofReal
  dsimp only [κ,K] at hκδ ⊢
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- Canonical first-step kernels can be made arbitrarily small on a
positive source polydisc while the cutoff and spatial exponent remain
fixed. This is a canonical application, not a restatement of the
generic proposition with its printed three-bound hypotheses. -/
theorem firstStepArbitrarilySmall_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x},
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
        FirstSourcesAt Q L T D ζ.toFun d c a R (ENNReal.ofReal ε) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hquant⟩ :=
    firstStepSourceBounds_of_externalInputs hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,K,hR,hR₁,hK,hsmall⟩ := hquant D hw hD hprofile
  refine ⟨L,T,a,?_⟩
  intro ε hε
  let ρ := min R (ε/(2*(K+1)))
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hρR : ρ ≤ R := min_le_left _ _
  have hbound : ε/2+K*ρ ≤ ε := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp
      (min_le_right R (ε/(2*(K+1))))
    nlinarith
  refine ⟨ρ,hρ,hρR.trans hR₁,?_⟩
  filter_upwards [hsmall (ε/2) (by positivity)] with β hβsmall
  intro hβ ξ hξ Q twist htwist
  exact firstSourcesAt_mono_bound Q L T D ζ.toFun d c a ρ _ _ twist
    (ENNReal.ofReal_le_ofReal hbound) (hβsmall hβ ξ hξ Q twist htwist ρ hρ hρR)

end TiltedIsing.Impl.RG

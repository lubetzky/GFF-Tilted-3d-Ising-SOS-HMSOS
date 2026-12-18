-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalWindow
public import TiltedIsing.Impl.RG.BulkFirstStepSourceAssembly
public import TiltedIsing.Impl.RG.BulkFirstStepSourceUniformity
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedCanonicalRates
import Mathlib.Tactic

/-! # Joint source and marked estimates at one parameter choice

Source `thm:bulk-first-step#source-uniformity`, the proof of Theorem 5.13 [`thm:bulk-first-step`].
Interaction volume and source cardinality are kept separate before
any complex cancellation or coefficient resummation.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- After fixing the cutoff, the canonical interaction part is
bounded by an explicit bulk rate and pure edge sources contribute O(rho), uniformly
in windows and source locations. All source analytic and Gaussian
identity clauses are retained. This is the quantitative application
needed for the conditional first-step proposition. -/
theorem firstBulkJointBounds_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R K C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 ≤ K ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))+K*ρ)) twist ∧
        FirstBulkSourceCardinalityAt Q L T D ζ.toFun d c.val ρ
          (C*Real.exp (-c₁*Real.rpow β (2/5))) K twist ∧
      ∀ (J : Finset FirstSourceEdge) (dout : ℕ) (site : Fin dout → ℤ × ℤ),
      Function.Injective site → ∀ (colour : Fin (2*dout) → Fin 4),
      Function.Injective (fun j => (colour j,firstTreeOutputCoordinate site j)) →
      ∀ root : FieldOccurrence,
      (∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ∑' m : FirstBulkSourceMultiIndex,
        ENNReal.ofReal (ρ^firstBulkSourceDegree m) *
        firstBulkMarkedPolynomialNorm
          ((firstBulkTupleTaylorCoefficient (firstSourceFiniteInputMap J ∘ i.2) m : ℂ) •
            firstSourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
              (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
              L T D ζ.toFun d c.val site i)
          (fun j => (colour j,firstTreeOutputCoordinate site j))
          (m.support.biUnion firstBulkSourceEdgeOccurrences) a.val root) ≤
        ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))+K*ρ) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hcriterion⟩ :=
    firstSourceCanonicalSpatialInteractionCriterion_rate_of_externalInputs hexistence hparity w F ζ c.val c.property.le
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,G,ha,hab,ha₁,hG,hrow,hs,C₀,c₁,hC₀,hc₁,hinteraction⟩ :=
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
  refine ⟨L,T,⟨a,ha⟩,R,K,κ*C₀,c₁,hR,hR₁,hK,by positivity,hc₁,?_⟩
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ c₁ hc₁)).2 (cap/2) (by positivity)
  filter_upwards [hinteraction,hsmall] with β hβsmall hδsmall
  intro hβ ξ hξ Q twist htwist ρ hρ hρR
  obtain ⟨hdet,hinter⟩ := hβsmall hβ ξ hξ Q twist htwist
  let δ := C₀*Real.exp (-c₁*Real.rpow β (2/5))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδcap : δ ≤ cap/2 := hδsmall.le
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
      (3*(1+fatPatternGramConstant w)) u v δ ρ c.property.le hv.le hδ.le hρ hρ₁
      W B hgram twist htwist J A Afree hfree
      (hinter A (fun e => (hA e).trans (hρR.trans hRa))) x
  have happ := firstBulkSourcesAt_of_spatialRooted_nonneg Q w L T D ζ.toFun d b a u ρ c ha hb hab ha₁ hρ
    W B hgram hs twist hdet (ENNReal.ofReal (2*(δ+H*ρ))) ENNReal.ofReal_ne_top hroot
  refine ⟨?_,?_,?_⟩
  · rw [firstSourceAssemblyConstant_ofReal a (δ+H*ρ) ht] at happ
    apply firstSourcesAt_mono_bound Q L T D ζ.toFun d c ⟨a,ha⟩ ρ _ _ twist _ happ
    apply ENNReal.ofReal_le_ofReal
    dsimp only [κ,K,δ]
    ring_nf
    exact le_rfl

  · intro J A Afree hA hfree dout site hinj window
    have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v) ≤ (1/2 : ℝ≥0∞) := by
      have he : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v) =
          ENNReal.ofReal (4*(G*(δ+H*ρ)/v)) := by
        conv_rhs => rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
          ENNReal.ofReal_div_of_pos hv,ENNReal.ofReal_mul hG.le]
        norm_num
      rw [he]
      have hr : 4*(G*(δ+H*ρ)/v) ≤ (1/2 : ℝ) := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hv).mpr
        nlinarith [hsmall]
      have hh := ENNReal.ofReal_le_ofReal hr
      have hhalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hhalf] at hh
      exact hh
    have hden : (1/2 : ℝ≥0∞) ≤
        1-4*(ENNReal.ofReal G*ENNReal.ofReal (δ+H*ρ)/ENNReal.ofReal v) := by
      have hh := tsub_le_tsub_left hq (1 : ℝ≥0∞)
      norm_num at hh ⊢
      exact hh
    have hactual := (firstBulkCanonicalWindow_split_bound Q L T D ζ.toFun d b a c.val
      (3*(1+fatPatternGramConstant w)) u v δ ρ G c.property.le hv hδ.le hρ hρ₁
      W B hgram twist htwist J A Afree hfree hrow
      (hinter A (fun e => (hA e).trans (hρR.trans hRa))) site hinj window ha.le hb.le hs hdet
      (hq.trans_lt (by norm_num))).1
    have hκ₂ : 2 ≤ κ := by dsimp [κ]; linarith [Real.exp_pos (2*a)]
    have hκ₄ : 4 ≤ κ := by
      have hx : 1 ≤ Real.exp (2*a) := Real.one_le_exp (by positivity)
      dsimp [κ]
      linarith
    have hδb : 2*δ ≤ κ*δ := mul_le_mul_of_nonneg_right hκ₂ hδ.le
    have hρb : 4*(H*ρ) ≤ κ*H*ρ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hκ₄ (mul_nonneg hH hρ)
    have hrate : (κ*C₀)*Real.exp (-c₁*Real.rpow β (2/5)) = κ*δ := by dsimp [δ]; ring
    change _ ≤ (window.card : ℝ≥0∞)*ENNReal.ofReal ((κ*C₀)*Real.exp (-c₁*Real.rpow β (2/5))) +
      (J.card : ℝ≥0∞)*ENNReal.ofReal (K*ρ)
    rw [hrate]
    apply hactual.trans
    calc
      _ ≤ ((window.card : ℝ≥0∞)*ENNReal.ofReal δ +
          (J.card : ℝ≥0∞)*2*ENNReal.ofReal (H*ρ))/(1/2 : ℝ≥0∞) := by
        exact ENNReal.div_le_div_left hden _
      _ = (window.card : ℝ≥0∞)*ENNReal.ofReal (2*δ) +
          (J.card : ℝ≥0∞)*ENNReal.ofReal (4*(H*ρ)) := by
        rw [div_eq_mul_inv]
        norm_num only [inv_div,inv_one,div_one]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
        ring
      _ ≤ _ := add_le_add
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hδb))
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hρb))

  ·
    intro J dout site hinj colour hout root
    have hbare (p : FirstSourceFiniteInput J)
        (hp : (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) p ≠ 0) :
        (selectedPatchMatrix (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2 D.weights).det ≠ 0 := by
      cases p with
      | inl p => exact hdet p hp
      | inr e => simp [firstSourceFiniteInputMap,firstSourceCombinedData,firstSourceFreePatch_matrix,Matrix.det_one]
    have he : (fun p : FirstSourceFiniteInput J =>
        (firstSourceInputMajorant ρ (firstSourceFiniteInputMap J p) : ℂ)*
          (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) p) =
        firstSourceCombinedCoefficient Q D.weights twist (fun _ => (ρ : ℂ)) J
          (fun _ => (ρ : ℂ)) ∘ firstSourceFiniteInputMap J := by
      funext p
      dsimp only [Function.comp_apply]
      rw [firstSourceCombinedCoefficient_eq_bare,firstSourceInputFactor_constant]
    have happ := firstBulkTaylorSeries_bound_of_rooted (firstSourceFiniteInputMap J)
      L T D ζ.toFun d b a c.val ha.le hb.le hab ha₁ c.property.le hs site hinj colour root hout
      (3*(1+fatPatternGramConstant w)) u W B hgram
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) hbare
      ρ hρ (ENNReal.ofReal (2*(δ+H*ρ))) (by
        rw [he]
        simpa only [firstSourceCombinedPattern_support] using
          hroot J (fun _ => (ρ : ℂ)) (fun _ => (ρ : ℂ))
            (fun _ => by simp [Complex.norm_real,abs_of_nonneg hρ])
            (fun _ _ => by simp [Complex.norm_real,abs_of_nonneg hρ]))
    apply happ.trans_eq
    rw [← ENNReal.ofReal_ofNat 36,← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
      ← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(δ+H*ρ))]
    congr 1
    dsimp only [κ,K,δ]
    ring

end TiltedIsing.Impl.RG

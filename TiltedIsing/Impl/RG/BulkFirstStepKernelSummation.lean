-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepSpatialRates
public import TiltedIsing.Impl.RG.BulkFirstStepWindowKernels
public import TiltedIsing.Impl.RG.FirstStepQuantitativeSources
public import TiltedIsing.Impl.RG.FirstParametersCutoff
import Mathlib.Tactic

/-! # The explicit zero-source bulk kernel and volume bound

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The full actual marked cumulant series is summed, with
its exact factorials. Zero source is a closed radius-zero ball; its
analytic clause is empty, while the Gaussian identity, all absolute
series bounds, and the effective kernel assertions are substantive.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- `thm:bulk-first-step#kernel-summation`, the proof of Theorem 5.13 [`thm:bulk-first-step`]: the actual
canonical effective kernel and extensive constant have an explicit
stretched-exponential bound. Only the honeycomb-parity and free-liquid inputs are assumed.
The radius and positive spatial weight precede the beta threshold. -/
theorem bulkFirstStepKernelSummationNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
        FirstBulkKernelSummationAt Q L T D ζ.toFun d c a
          (ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5)))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hcriterion⟩ :=
    firstSourceCanonicalSpatialInteractionCriterion_rate_of_externalInputs
      hexistence hparity w F ζ c.val c.property.le
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,G,ha,hab,ha₁,hG,hrow,hs,C₀,c₁,hC₀,hc₁,hseries⟩ :=
    hcriterion D hw hD hprofile
  let v := freeDimerPressure w/32
  have hv : 0 < v := by have := (fatPatternPositivePressure w).2; dsimp [v]; positivity
  let κ := 2+72*Real.exp (2*a)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨L,T,⟨a,ha⟩,κ*C₀,c₁,by positivity,hc₁,?_⟩
  have hsmall := (tendsto_order.1 (firstBulkRate_tendsto_zero C₀ c₁ hc₁)).2
    (v/(8*(G+1))) (by positivity)
  filter_upwards [hseries,hsmall] with β hβseries hβsmall
  intro hβ ξ hξ Q twist htwist
  obtain ⟨hdet,hinter⟩ := hβseries hβ ξ hξ Q twist htwist
  let δ := C₀*Real.exp (-c₁*Real.rpow β (2/5))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcrit : 8*G*δ ≤ v := by
    have he := (lt_div_iff₀ (by positivity : 0 < 8*(G+1))).mp hβsmall
    change δ*(8*(G+1)) < v at he
    nlinarith
  let C := ENNReal.ofReal (2*δ)
  let Cg := 2*(C*(18*ENNReal.ofReal (Real.exp (2*a))))
  let Ct := ENNReal.ofReal (κ*δ)
  have hCt : Ct ≠ ∞ := ENNReal.ofReal_ne_top
  have hC_le : C ≤ Ct := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [κ]
    nlinarith [Real.exp_pos (2*a)]
  have hCg_le : Cg ≤ Ct := by
    have he := firstSourceAssemblyConstant_ofReal a δ hδ.le
    change C+Cg = Ct at he
    rw [← he]
    exact le_add_left le_rfl
  have hroot (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ) (hA : ∀ e, ‖A e‖ ≤ 0) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ 0)
      (root : HexVertex) :
      firstTreePatternSeries
        (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
          (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
        (firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L T D ζ.toFun d b a c.val
          (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) W B)
        (firstTreeFastEndpointEdges D (2*a)) root ≤ C := by
    apply firstSourcePatternSeries_le_twice_budget _ _ _ v G δ hv hG.le hδ.le hrow _ hcrit root
    intro x
    rw [← firstTreeSupportActivity_rooted_sum]
    have hh := firstSourceCombinedSpatial_budget_le Q L T D ζ.toFun d b a c.val
      (3*(1+fatPatternGramConstant w)) u v δ 0 c.property.le hv.le hδ.le (by norm_num) (by norm_num)
      W B hgram twist htwist J A Afree hfree
      (hinter A (fun e => (hA e).trans (by positivity))) x
    simpa using hh
  have hwindow (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ) (hA : ∀ e, ‖A e‖ ≤ 0) (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ 0)
      (dout : ℕ) (site : Fin dout → ℤ × ℤ) (hinj : Function.Injective site)
      (window : Finset HexVertex) :=
    firstSourceSpatial_window_perVolume_of_rooted (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
      L T D ζ.toFun d b a c.val ha.le hb.le c.property.le site hinj
      (3*(1+fatPatternGramConstant w)) u W B hgram
      (fun p => firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
        hdet (firstSourceFiniteInputMap J p)) hs
      (fun p => by
        cases p with
        | inl p =>
          change (firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2).Nonempty
          rw [firstTreeCanonicalInputData_support]
          exact firstTreeCanonicalInputSupport_nonempty p
        | inr e =>
          change (firstTreePatchSupport (firstSourceFreePatch e.val)).Nonempty
          rw [firstSourceFreePatch_support]
          exact Finset.Nonempty.image ⟨blackVertex e.val.1,by simp [firstSourceFreeSupport]⟩ _)
      C ENNReal.ofReal_ne_top (hroot J A Afree hA hfree) window
  have hbudget : (κ*C₀)*Real.exp (-c₁*Real.rpow β (2/5)) = κ*δ := by
    dsimp [δ]
    ring
  rw [hbudget]
  apply firstBulkKernelSummationAt_of_firstSourcesAt
  change FirstSourcesAt Q L T D ζ.toFun d c ⟨a,ha⟩ 0 Ct twist
  apply firstSourcesAt_of_supported
  constructor
  · intro J A Afree hA hfree
    dsimp only
    constructor
    · intro sites
      apply firstSourceEffectiveKernel_bound_of_marked _ _ L T D ζ.toFun d sites
        ⟨a,ha⟩ c Ct hCt
      intro n root
      have hinj : Function.Injective (firstTreeWindowSite sites n) := sites.injective.comp Fin.val_injective
      have hmarked := firstSourceCombinedSeries_marked_bound_of_rooted_bound
        (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J)
        L T D ζ.toFun d b a c.val ha.le hb.le hab ha₁ c.property.le hs
        (firstTreeWindowSite sites n) hinj (fun j => (firstTreeWindowOutput sites n j).1) root
        (3*(1+fatPatternGramConstant w)) u W B hgram
        (fun p => firstSourceCombinedCoefficient_active_det Q L T D.weights twist A J Afree
          hdet (firstSourceFiniteInputMap J p)) C (by
            intro x
            simpa only [firstSourceCombinedPattern_support] using hroot J A Afree hA hfree x)
      have he : (fun j => ((firstTreeWindowOutput sites n j).1,
          firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
        funext j
        exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
      rw [he] at hmarked
      exact hmarked.trans hCg_le
    · intro dout site hinj window
      obtain ⟨hbound,hsum⟩ := hwindow J A Afree hA hfree dout site hinj window
      obtain ⟨hlog,hexp⟩ := firstSourceSupportedWindowGaussian_exp_log_of_summable L T D ζ.toFun d c.val
        site J _ window (fun U => (hsum U).1)
      refine ⟨hbound.trans (mul_le_mul' le_rfl hC_le),fun U => (hsum U).1,hlog,hexp,?_⟩
      intro U
      exact firstSourceSupportedWindowGaussian_log_coordinate_of_summable L T D ζ.toFun d c.val
        site J _ window (fun U => (hsum U).1) U
  · intro J dout site hinj window U E _ _ A Afree hA hfree
    dsimp only
    constructor
    · intro y hy
      exact False.elim (by simpa using hy)
    · intro s hspos hsR
      exact False.elim (not_lt_of_ge hspos.le hsR)

/-- The explicit bulk kernel bound holds for an actual compiled cutoff
at the chosen radius, with its actual profile, rather than an empty
universal cutoff class. -/
theorem bulkFirstStepKernelSummationNode_nonvacuous_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∃ D : FirstIntegrationCutoff, D.weights = w ∧ D.d.1 = d ∧
      FirstParametersUsesProfile D firstParametersProfile ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
        FirstBulkKernelSummationAt Q L T D firstParametersProfile.toFun d c a
          (ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5)))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hnode⟩ :=
    bulkFirstStepKernelSummationNode_of_externalInputs hexistence hparity w F firstParametersProfile c
  exact ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,firstParametersCutoff w d hd hdangle,rfl,rfl,
    firstParametersCutoff_usesProfile w d hd hdangle,
    hnode (firstParametersCutoff w d hd hdangle) rfl rfl
      (firstParametersCutoff_usesProfile w d hd hdangle)⟩

end TiltedIsing.Impl.RG

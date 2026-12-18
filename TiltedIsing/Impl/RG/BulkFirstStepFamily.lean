-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TemperatureIndexedFamilyBulk
public import TiltedIsing.Impl.RG.FirstTreesCanonicalEnvelopes
public import TiltedIsing.Impl.RG.FirstTreesCanonicalDomination
public import TiltedIsing.Impl.RG.BulkFirstStepSpatialRates
public import TiltedIsing.Impl.RG.BulkFirstStepNode
import Mathlib.Tactic

/-! # The bulk first step for a temperature-indexed admissible family 

The proof of Theorem 5.13 [`thm:bulk-first-step`], for `F: TemperatureIndexedFamily`. Every theorem of this file
is the corresponding per-`RGAdmissible` theorem of the bulk first-step chain with the same
proof, except that at temperature `β` the coefficient input is a split certificate of the slice
`F.slice β`, and all parameters chosen before `β` (`u, d, b, L, T, a, R, K, C, c₁`) are uniform
over the slices. Uniformity enters in two places only: the eventual thresholds use the family's
`epsilon_tendsto_zero` and `fatRadius_tendsto_top`, and the stretched-exponential rate is
obtained by dominating every slice activity at its own temperature by the activity of the bulk
diagonal `F.bulkDiagonal` (uniform `c₀`, `C₀`), to which the per-`RGAdmissible` rate lemma
`firstTreeInputSupportActivity_rate` applies.

The per-`RGAdmissible` originals are unchanged; they are the constant-family case.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology ENNReal NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers MeasureTheory TiltedIsing.Impl
open scoped FirstSourceGaussianBanach

/-- At its own temperature, the thin rate of a slice is at most that of the bulk diagonal. -/
theorem rgFermionThinRate_slice_le_bulkDiagonal {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) :
    rgFermionThinRate (F.slice β) β ≤ rgFermionThinRate F.bulkDiagonal β := by
  unfold rgFermionThinRate
  apply Real.exp_le_exp.mpr
  have hb : 0 ≤ Real.rpow β (2 / 5) :=
    Real.rpow_nonneg ((F.slice β).beta_positive β hβ).le _
  have hc : F.bulkDiagonal.c₀ ≤ (F.slice β).c₀ := F.c₀_bound β hβ
  nlinarith

/-- The thin node activity of a slice at its own temperature is dominated by that of the bulk
diagonal. -/
theorem firstTreeThinPatternActivity_slice_le_bulkDiagonal {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) {β : ℝ} (hβ : β ∈ (F.slice β).betaRange) {K : ℝ}
    (hK : 0 ≤ K) (P : RGPlanarPattern) :
    firstTreeThinPatternActivity (F.slice β) β K P ≤
      firstTreeThinPatternActivity F.bulkDiagonal β K P := by
  unfold firstTreeThinPatternActivity
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (mul_nonneg hK (by unfold rgFermionThinRate; positivity))
  exact mul_le_mul_of_nonneg_left (rgFermionThinRate_slice_le_bulkDiagonal F hβ) hK

/-- The fat node activities of a slice and of the bulk diagonal agree at its temperature. -/
theorem firstTreeFatPatternActivity_slice_eq_bulkDiagonal {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) (β : ℝ) (ξ : Ξ) (pressure : ℝ) (P : RGPlanarPattern) :
    firstTreeFatPatternActivity (F.slice β) β ξ pressure P =
      firstTreeFatPatternActivity F.bulkDiagonal β ξ pressure P := rfl

/-- Once the actual external costs are fixed, every thin input has a
uniform size envelope. No Gevrey constant or extra radius restriction
is needed here: the parameter theorem already supplies summability of
these costs at the chosen exponent. -/
theorem firstTreePaddedThinEnvelope_fixed_costs_family
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff) (F : TemperatureIndexedFamily Ξ)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
    ∀ x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate (F.slice β) β)^(2*rgPlanarPatternSize P) := by
  let we := firstNodeWhiteExternalCost D.weights ζ radius a c
  let be := firstNodeOrdinaryBlackCost D.weights ζ radius a c
  have hwe : 0 ≤ we := firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
  have hbe : 0 ≤ be := by
    unfold be firstNodeOrdinaryBlackCost firstIntegrationExternalWeightedL1
    exact div_nonneg (mul_nonneg hc (tsum_nonneg fun x => by
      unfold firstIntegrationSpatialWeight; positivity)) (Real.sqrt_nonneg radius)
  let K := 1+Real.sqrt (1+u^2)+we+be+Cg/u
  have hgu : 0 ≤ Cg/u := (div_pos hCg hu).le
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro β hβ ξ hξ Q twist htwist P x y
  obtain ⟨R,hR⟩ := rgPlanarLabelledCoefficient_bounds (F.slice β) β hβ ξ hξ
  have hcoeff := (hR D.weights twist htwist P).1
  rw [← (firstTreeSplitCertificate_planar_eq Q R P).1] at hcoeff
  apply firstNode_thin_envelope_le_of_costs _ _ _ _ K (rgFermionThinRate (F.slice β) β) _ hK.le
    (by unfold rgFermionThinRate; positivity)
  · intro i; exact hwe
  · intro i; positivity
  · intro i; exact hbe
  · intro i; positivity
  · intro i
    have hsqrt : 1 ≤ Real.sqrt (1+u^2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg u])
    have hh := max_le hsqrt (hgram.2.1 (y i))
    dsimp [K]
    linarith
  · intro i
    have hh := hgram.2.2 (.ordinary (x i))
    change ‖B (.ordinary (x i))‖ ≤ Cg/u at hh
    have hm : max 1 ‖B (.ordinary (x i))‖ ≤ 1+Cg/u := max_le (by linarith) (by linarith)
    dsimp [K]
    linarith [Real.sqrt_nonneg (1+u^2)]
  · simpa only [rgPlanarPatternSupportFinset_card,firstTreeCanonicalInputCoefficient,
      Bool.false_eq_true,ite_false] using hcoeff

/-- The fixed-cost thin estimate applies to the actual canonical identity
input, including its actual row and column coordinate enumerations. -/
theorem firstTreeCanonicalThinEnvelope_fixed_costs_family
    {Ξ : Type} [TopologicalSpace Ξ] (D : FirstIntegrationCutoff) (F : TemperatureIndexedFamily Ξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (ζ : ℝ × ℝ → ℂ) (radius a c Cg u : ℝ) (hc : 0 ≤ c) (hCg : 0 < Cg) (hu : 0 < u)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : CorrectGramRepresentation D Cg u W B) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, ∀ hβ : β ∈ (F.slice β).betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
    ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
    ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) → ∀ P : RGPlanarPattern,
      firstTreePaddedPatchEnvelope (firstTreeCanonicalInputData L T (P,false)).2.2
        D ζ radius a c (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) W B ≤
        (K*rgFermionThinRate (F.slice β) β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨K,hK,h⟩ := firstTreePaddedThinEnvelope_fixed_costs_family D F ζ radius a c Cg u
    hc hCg hu W B hgram
  refine ⟨K,hK,?_⟩
  intro β hβ ξ hξ Q twist htwist P
  let S : SelectedPatchSupport (firstNodePattern P).black.card 0 :=
    selectedPatchIdentitySupport (firstNodePattern P).black (firstNodePattern P).white
      ((selectedPatchPattern_black_card _).trans (selectedPatchPattern_white_card _).symm)
  have hn : (firstNodePattern P).black.card = rgPlanarPatternSize P :=
    (selectedPatchPattern_black_card _).trans (firstNodePattern_card P)
  have hb : ∀ x y : Fin (firstNodePattern P).black.card → ℤ × ℤ,
      firstTreePaddedThinEnvelope D ζ radius a c
        (firstTreeCanonicalInputCoefficient Q D.weights twist (P,false)) x y W B ≤
        (K*rgFermionThinRate (F.slice β) β)^(2*(firstNodePattern P).black.card) := by
    rw [hn]
    exact h β hβ ξ hξ Q twist htwist P
  change firstTreePaddedPatchEnvelope S D ζ radius a c _ W B ≤ _
  rw [firstTreePaddedIdentityEnvelope_eq]
  simpa only [hn] using hb (fun i => selectedPatchFourierCoord (-S.black i))
    (fun i => selectedPatchFourierCoord (-S.white i))

/-- The fat margin, for actual coefficients and canonical patch matrices,
with the cutoff radius and its external profile chosen consistently. -/
theorem firstTreeCanonicalFatParameters_smallRadius_of_externalInputs_family {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d η a : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ d < firstIntegrationBoundaryScale w ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < η ∧ 0 < a ∧ a ≤ 1 ∧
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w ζ.toFun (2*d) 0 x‖) ∧
      (∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
        Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖firstBalanceBlackKernel S w ζ.toFun (2*d) i x‖)) ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
      FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) →
      ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      ∃ n t : ℕ, ∃ S : SelectedPatchSupport n t,
        (⟨n,t,S⟩ : Σ n t, SelectedPatchSupport n t) =
          firstIntegrationCanonicalData L (firstNodePattern P) T ∧
        n = rgPlanarPatternSize P ∧
        (selectedPatchMatrix S D.weights).det ≠ 0 ∧
        firstTreePaddedPatchEnvelope S D ζ.toFun d a c
          (((Q.planarFatPart P : ℝ) : ℂ)*
            ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e)
          W B ≤ Real.exp ((-freeDimerPressure w/4)*(2*n)) := by
  obtain ⟨C,c₀,hC,hc₀,henvelope⟩ := firstTree_uniformPaddedPatchEnvelope
    w ζ.gevrey ζ.support ζ.plateau c hc
  obtain ⟨Ce,ce,hCe,hce,hcost⟩ := firstBalanceExternalCosts
    w ζ.gevrey ζ.support ζ.plateau
  let Cg := 3*(1+fatPatternGramConstant w)
  have hCg : 0 < Cg := by
    dsimp [Cg]
    linarith [fatPatternGramConstant_nonneg w]
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  obtain ⟨u,hu,d,hd,hd₁,hdsmall,η,hη,ε₀,hε₀,hmargin⟩ :=
    firstParameters_ordered_of_radiusBound (freeDimerPressure w) C hP hC
      (min (liquidRootAngle₁ w/4) (firstIntegrationBoundaryScale w/8))
      (lt_min (by have := (liquidRootAngles_mem_Ioo w).1.1; positivity)
        (by have := firstIntegrationBoundaryScale_pos w; positivity))
      (fun u d => 1+Cg/u+C/Real.sqrt d)
  let a := min (1/2) ((min c₀ ce)*Real.sqrt d/4)
  have hmin : 0 < min c₀ ce := lt_min hc₀ hce
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have had : a < (min c₀ ce)*Real.sqrt d/2 := by
    have h := min_le_right (1/2 : ℝ) ((min c₀ ce)*Real.sqrt d/4)
    have hpos : 0 < (min c₀ ce)*Real.sqrt d := by positivity
    dsimp [a]
    linarith
  have had₀ : a < c₀*Real.sqrt d/2 := had.trans_le (by
    gcongr; exact min_le_left _ _)
  have hade : a < ce*Real.sqrt d/2 := had.trans_le (by
    gcongr; exact min_le_right _ _)
  obtain ⟨hsum,_,hblack⟩ := hcost d a hd hd₁ ha.le ha₁ hade
  refine ⟨u,d,η,a,hu,hd,hd₁,hdsmall.trans (min_le_left _ _),
    lt_of_le_of_lt (hdsmall.trans (min_le_right _ _))
      (by have := firstIntegrationBoundaryScale_pos w; linarith),
    (by
      have hbound := hdsmall.trans (min_le_right (liquidRootAngle₁ w/4)
        (firstIntegrationBoundaryScale w/8))
      obtain ⟨hp,hm⟩ := firstIntegration_liquidRoot_norm w
      rw [hp,hm,max_self]
      unfold firstIntegrationBoundaryScale at hbound
      have := firstIntegrationBoundaryScale_pos w
      unfold firstIntegrationBoundaryScale at this
      linarith),hη,ha,ha₁,hsum,?_,?_⟩
  · intro n t S i
    exact (hblack n t S i).1
  intro D hw _hd _hprofile
  obtain ⟨W,B,hgram,_⟩ := firstParameters_uniformGram D u hu
  have hgram' : CorrectGramRepresentation D Cg u W B := by
    simpa only [hw] using hgram
  obtain ⟨ε,R,L,T,hgain⟩ := firstIntegrationAnchoredFatGain_of_externalInputs
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) w η hη
  refine ⟨W,B,hgram',L,T,?_⟩
  have heps : ∀ᶠ β in atTop, (F.slice β).epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ (F.slice β).fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds (F.slice β) β hβ ξ hξ
  have hQ (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern) :=
    (hQ₀ D.weights twist htwist P).2
  have hQ' (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern) :=
    hQ twist htwist P
  simp_rw [← fun P => (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hQ'

  intro twist htwist P hactive
  have hfat := firstNodePattern_isFat_of_fat (F.slice β) β hβ ξ hξ P
    (Q.planar_fat_support P hactive) ε R (heps.le.trans (min_le_left _ _)) (by linarith)
  obtain ⟨n,t,S,heq,hn,_,_,hdet,_,hcount⟩ := hgain (firstNodePattern P) hfat
  have hsize : n = rgPlanarPatternSize P := hn.trans (firstNodePattern_card P)
  have hcount' : (Fintype.card S.dual.Residual : ℝ) ≤ η*(2*n) := by
    rw [← hn] at hcount
    nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  have hdet0 : (selectedPatchMatrix S D.weights).det ≠ 0 :=
    selectedPatchMatrix_det_ne_zero_of_gain S D.weights _ (by simpa only [hw] using hdet)
  refine ⟨n,t,S,heq,hsize,hdet0,?_⟩
  have hb := henvelope D hw Cg u hCg hu W B hgram' d a hd hd₁ ha.le ha₁ had₀
    n t S (freeDimerPressure w) η ((F.slice β).epsilon β)
    (((Q.planarFatPart P : ℝ) : ℂ)*
      ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e)
    hcount' (by
      simpa only [rgPlanarPatternSupportFinset_card, ← hsize, Nat.cast_mul, Nat.cast_ofNat]
        using hQ' twist htwist P) (by
      simpa only [hw, ← hn] using hdet)
  rw [hw] at hb ⊢
  apply hb.trans
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hmargin η ((F.slice β).epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

/-- Ordered parameters and actual node envelopes, simultaneously for
every common split certificate and every thin/fat input. The edge row
norm is finite, fixed, and is not required to be small. -/
theorem firstTreeCanonicalDomination_of_externalInputs_family
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d nodeExponent : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < nodeExponent ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d →
      FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a K G : ℝ, 0 < a ∧ 2*a ≤ nodeExponent ∧ 2*a ≤ 1 ∧ 0 < K ∧ 0 < G ∧
      Summable (fun z => firstIntegrationSpatialWeight nodeExponent z*
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d nodeExponent a c W B
          (P,false) ≤ firstTreeThinPatternActivity F.bulkDiagonal β K P) ∧
      (∀ P, firstTreeCanonicalNodeActivity Q L T D twist ζ.toFun d nodeExponent a c W B
          (P,true) ≤ firstTreeFatPatternActivity F.bulkDiagonal β ξ (freeDimerPressure w/2) P) := by
  obtain ⟨u,d,η,b,hu,hd,hd₁,hdangle,hboundary,hexternal,hη,hb,hb₁,hs,_,hparams⟩ :=
    firstTreeCanonicalFatParameters_smallRadius_of_externalInputs_family
      hexistence hparity w F ζ (2*Real.exp 1*c) (by positivity)
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,hfat⟩ := hparams D hw hD hprofile
  obtain ⟨e,G,he,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D (by simpa [hw,hD] using hboundary)
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  obtain ⟨a,ha,haedge,hares,ha₁⟩ := firstTreeSpatialExponent_exists
    (min e (min b 1)) (freeDimerPressure w/4)
      (lt_min he (lt_min hb zero_lt_one)) (by positivity)
  have hae : 2*a ≤ e := haedge.trans (min_le_left _ _)
  have hab : 2*a ≤ b := haedge.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haone : 2*a ≤ 1 := haedge.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCg : 0 < 3*(1+fatPatternGramConstant w) := by
    linarith [fatPatternGramConstant_nonneg w]
  obtain ⟨K,hK,hthin⟩ := firstTreeCanonicalThinEnvelope_fixed_costs_family D F L T
    ζ.toFun d b (2*Real.exp 1*c) (3*(1+fatPatternGramConstant w)) u
    (by positivity) hCg hu W B hgram
  refine ⟨W,B,hgram,L,T,a,K*Real.exp (6*a),4*G,ha,hab,haone,
    by positivity,by positivity,?_,?_,?_⟩
  · simpa only [hw] using hs
  · intro x
    apply (ENNReal.tsum_le_tsum (fun y => firstTreeFastEndpointEdges_mono D hae x y)).trans
    exact firstTreeFastEndpointEdges_row_le D e G hG.le hrow x
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q twist htwist
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]
      simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      obtain ⟨n,t,S,heq,hn,hdet,_⟩ := hβfat hβ ξ hξ Q twist htwist P hactive
      let det := fun data : Σ n t, SelectedPatchSupport n t =>
        (selectedPatchMatrix data.2.2 D.weights).det
      change det ⟨n,t,S⟩ ≠ 0 at hdet
      rw [heq] at hdet
      exact hdet
  · intro P
    exact (firstTreeCanonicalThinActivity_le_of_envelope Q L T D twist ζ.toFun d b a c K W B P
      (hthin β hβ ξ hξ Q twist htwist P)).trans
        (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hβ
          (mul_pos hK (Real.exp_pos _)).le P)
  · intro P
    apply firstTreeCanonicalFatActivity_le_of_envelope Q L T D twist ζ.toFun d b a c
      (freeDimerPressure w) W B hares P
    intro hactive
    exact firstTreeCanonicalFatEnvelope_of_packed_bound Q L T D twist ζ.toFun d b
      (2*Real.exp 1*c) (freeDimerPressure w) W B P
      (by
        obtain ⟨n,t,S,heq,hn,_,he⟩ := hβfat hβ ξ hξ Q twist htwist P hactive
        exact ⟨n,t,S,heq,hn,he⟩)

/-- The canonical interaction inputs have an explicit stretched-exponential
rooted spatial budget, uniformly on one fixed source polydisc. The
external hypotheses are exactly the honeycomb-parity and free-liquid inputs. -/
theorem firstSourceCanonicalSpatialInteractionCriterion_rate_of_externalInputs_family
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : ℝ) (hc : 0 ≤ c) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D (3*(1+fatPatternGramConstant w)) u W B ∧
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ a G : ℝ, 0 < a ∧ 2*a ≤ b ∧ 2*a ≤ 1 ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D (2*a) x y) ≤ ENNReal.ofReal G) ∧
      Summable (fun z => firstIntegrationSpatialWeight b z *
        ‖firstIntegrationExternalKernel D.weights ζ.toFun (2*d) 0 z‖) ∧
      ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ A : (HexVertex × HexVertex) → ℂ, (∀ e, ‖A e‖ ≤ 6*a) →
      ∀ root : HexVertex,
      (∑' S : {S : Finset HexVertex // root ∈ S},
        firstTreeSupportActivity
          (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
          (firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L T D ζ.toFun d b a c
            (fun p => rgPlanarPatternSourceMultiplier p.1 A *
              firstTreeCanonicalInputCoefficient Q D.weights twist p) W B) S.val *
          rootedTreeExpWeight (ENNReal.ofReal (freeDimerPressure w/32)) S.val) ≤
            ENNReal.ofReal (C*Real.exp (-c₁*Real.rpow β (2/5))) := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,hdom⟩ := firstTreeCanonicalDomination_of_externalInputs_family
    hexistence hparity w F ζ c hc
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hexternal,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨W,B,hgram,L,T,a,K,G,ha,hab,ha₁,hK,hG,hs,hrow,hactual⟩ := hdom D hw hD hprofile
  refine ⟨W,B,hgram,L,T,a/2,G,by positivity,by linarith,by linarith,hG,?_,hs,?_⟩
  · intro x
    exact (ENNReal.tsum_le_tsum (fun y => firstTreeFastEndpointEdges_mono D (by linarith : 2*(a/2) ≤ 2*a) x y)).trans (hrow x)
  · have hP : 0 < freeDimerPressure w/2 := by
      have := (fatPatternPositivePressure w).2
      positivity
    obtain ⟨C,c₁,hC,hc₁,hrate⟩ := firstTreeInputSupportActivity_rate F.bulkDiagonal K (freeDimerPressure w/2) hP
    refine ⟨C,c₁,hC,hc₁,?_⟩
    filter_upwards [hactual,hrate] with β hβactual hβsmall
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
          (firstSourceCanonical_spatialActivity_le Q L T D twist ζ.toFun d b (a/2) a c (6*(a/2)) hc (by linarith) W B A hA) _
      _ ≤ ∑' S : {S : Finset HexVertex // root ∈ S},
          firstTreeSupportActivity
            (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
            (firstTreeInputPatternActivity F.bulkDiagonal β K ξ (freeDimerPressure w/2)) S.val *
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
        simpa only [he] using hβsmall hβ ξ (F.mem_parameterRange_of_slice hξ)
          (firstTreePatchVertexEquiv.symm root)

/-- After fixing the cutoff, the canonical interaction part is
bounded by an explicit bulk rate and pure edge sources contribute O(rho), uniformly
in windows and source locations. All source analytic and Gaussian
identity clauses are retained. This is the quantitative application
needed for the conditional first-step proposition. -/
theorem firstBulkJointBounds_of_externalInputs_family
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧ 4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R K C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 ≤ K ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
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
    firstSourceCanonicalSpatialInteractionCriterion_rate_of_externalInputs_family hexistence hparity w F ζ c.val c.property.le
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

/-- `thm:bulk-first-step`: one parameter choice gives all bounds, analytic
continuation, fixed-root window limits, source marks, and exact gauge recovery. -/
theorem bulkFirstStepNode_of_externalInputs_family
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput)
    (w : LiquidHoneycombWeights) (F : TemperatureIndexedFamily Ξ)
    (ζ : FirstParametersProfile) (c : {x : ℝ // 0 < x}) :
    ∃ u d b : ℝ, 0 < u ∧ 0 < d ∧ d ≤ 1/2 ∧ d ≤ liquidRootAngle₁ w/4 ∧
      4*d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi ∧ 0 < b ∧
      ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 = d → FirstParametersUsesProfile D ζ →
      ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∃ a : {x : ℝ // 0 < x}, ∃ R C c₁ : ℝ,
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < c₁ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
      ∀ Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ,
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      let δ := C*Real.exp (-c₁*Real.rpow β (2/5))
      FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal δ) twist ∧
      FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 δ C twist ∧
      FirstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d ∧
      FirstBulkMatchingRecoveryAt Q L T D ζ ∧
      ∀ ρ : ℝ≥0, (ρ : ℝ) ≤ R →
        FirstSourcesAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkSourceWindowNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist ∧
        FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val ρ δ C twist ∧
        FirstBulkFastIdentityAt Q L T D ζ.toFun d 1 ρ twist ∧
        FirstBulkWindowConvergenceAt Q L T D ζ.toFun d c a ρ twist ∧
        FirstBulkMarkedNormAt Q L T D ζ.toFun d c a ρ (ENNReal.ofReal (C*(δ+ρ))) twist := by
  obtain ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,hnode⟩ :=
    firstBulkJointBounds_of_externalInputs_family hexistence hparity w F ζ c
  refine ⟨u,d,b,hu,hd,hd₁,hdangle,hmargin,hb,?_⟩
  intro D hw hD hprofile
  obtain ⟨L,T,a,R,K,C₀,c₁,hR,hR₁,hK,hC₀,hc₁,hbounds⟩ := hnode D hw hD hprofile
  let C := 1+C₀+K
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 1 ≤ C := by dsimp [C]; linarith
  have hCC : C₀ ≤ C := by dsimp [C]; linarith
  have hKC : K ≤ C := by dsimp [C]; linarith
  refine ⟨L,T,a,R,C,c₁,hR,hR₁,hC,hc₁,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q twist htwist
  dsimp only
  let e := Real.exp (-c₁*Real.rpow β (2/5))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hδ : C₀*e ≤ C*e := mul_le_mul_of_nonneg_right hCC he
  obtain ⟨hs₀,hcard₀,_⟩ := hβbounds hβ ξ hξ Q twist htwist 0 le_rfl hR.le
  have hz : FirstSourcesAt Q L T D ζ.toFun d c a 0 (ENNReal.ofReal (C*e)) twist := by
    apply firstSourcesAt_mono_bound Q L T D ζ.toFun d c a 0 _ _ twist _ hs₀
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_zero,add_zero] using hδ
  have hc₀ := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val 0 _ _ _ _
    twist le_rfl hδ hKC hcard₀
  have hscalar₀ : FirstBulkScalarBoundAt Q L T D ζ.toFun d c.val 0 (C*e) C twist := by
    intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a 0 (C*e) C
      twist _ hz hc₀ J A Afree hA hfree site hinj window
  refine ⟨firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a 0 _ twist hz,
    hscalar₀,firstBulkZeroSourceTranslationAt Q L T D twist ζ.toFun d,
    firstBulkMatchingRecoveryAt_of_radius hbulk Q L T D ζ
      (by simpa [hD] using hd₁) (by simpa [hw,hD] using hdangle)
      (by simpa [hw,hD] using hmargin),?_⟩
  intro ρ hρR
  obtain ⟨hs,hcard,hmark⟩ := hβbounds hβ ξ hξ Q twist htwist ρ ρ.property hρR
  have hbudget : C₀*e+K*(ρ : ℝ) ≤ C*(C*e+(ρ : ℝ)) := by
    have hδ' : C₀*e ≤ C*(C*e) := hδ.trans (by nlinarith [mul_nonneg hC.le he])
    nlinarith [mul_le_mul_of_nonneg_right hKC ρ.property]
  have hS := firstSourcesAt_mono_bound Q L T D ζ.toFun d c a ρ _ _ twist
    (ENNReal.ofReal_le_ofReal hbudget) hs
  have hc' := firstBulkSourceCardinalityAt_mono_budget Q L T D ζ.toFun d c.val ρ _ _ _ _
    twist ρ.property hδ hKC hcard
  refine ⟨hS,firstBulkSourceWindowNormAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    ?_,firstBulkFastIdentityAt_unscaled_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _ twist hS,
    firstBulkWindowConvergenceAt_of_firstSourcesAt Q L T D ζ.toFun d c a ρ _
      ENNReal.ofReal_ne_top twist hS,?_⟩
  · intro J A Afree hA hfree dout site hinj window
    exact firstBulkWindowConstant_sourceCardinality_bound Q L T D ζ.toFun d c a ρ (C*e) C
      twist _ hS hc' J A Afree hA hfree site hinj window
  · intro J sites window
    apply le_trans _ (ENNReal.ofReal_le_ofReal hbudget)
    apply firstBulkWindowTaylorKernel_bound_of_marked _ _ L T D ζ.toFun d sites window a c ρ
    intro n root
    have heout : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hout : Function.Injective (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) := by
      rw [heout]
      exact firstTreeWindowOutput_injective sites n
    have hh := hmark J n (firstTreeWindowSite sites n) (sites.injective.comp Fin.val_injective)
      (fun j => (firstTreeWindowOutput sites n j).1) hout root
    simpa only [heout] using hh

end TiltedIsing.Impl.RG

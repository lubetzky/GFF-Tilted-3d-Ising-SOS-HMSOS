-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastBoundary
public import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.FirstNodeActual
public import TiltedIsing.Impl.RG.FirstNodeFatness
public import TiltedIsing.Impl.RG.FirstParameters
public import TiltedIsing.Impl.RG.FirstParametersRadius
public import TiltedIsing.Impl.RG.FirstTreesPaddedFat
public import TiltedIsing.Impl.RG.FirstTreesCanonicalThin
public import TiltedIsing.Impl.RG.FirstParametersProfile
public import TiltedIsing.Impl.RG.FatPatternPressure
import Mathlib.Tactic

/-! # Canonical parameters within the Fourier boundary

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. The actual cutoff is supplied after its radius is
chosen. The same actual Gram vectors and every common coefficient
certificate satisfy the canonical fat envelope. All occurrence costs
are summable at the chosen spatial weight.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The fat margin, for actual coefficients and canonical patch matrices,
with the cutoff radius and its external profile chosen consistently. -/
theorem firstTreeCanonicalFatParameters_smallRadius_of_externalInputs {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ)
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
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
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
  have heps : ∀ᶠ β in atTop, F.epsilon β < min ε.val ε₀ :=
    (tendsto_order.1 F.epsilon_tendsto_zero).2 _ (lt_min ε.property hε₀)
  have hrad : ∀ᶠ β in atTop, 2*R.val ≤ F.fatRadius β :=
    (tendsto_atTop.1 F.fatRadius_tendsto_top) _
  filter_upwards [heps,hrad] with β heps hrad
  intro hβ ξ hξ Q
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  have hQ (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern) :=
    (hQ₀ D.weights twist htwist P).2
  have hQ' (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern) :=
    hQ twist htwist P
  simp_rw [← fun P => (firstTreeSplitCertificate_planar_eq Q Q₀ P).2] at hQ'

  intro twist htwist P hactive
  have hfat := firstNodePattern_isFat_of_fat F β hβ ξ hξ P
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
    n t S (freeDimerPressure w) η (F.epsilon β)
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
  exact hmargin η (F.epsilon β) hη.le le_rfl (heps.le.trans (min_le_right _ _))

end TiltedIsing.Impl.RG

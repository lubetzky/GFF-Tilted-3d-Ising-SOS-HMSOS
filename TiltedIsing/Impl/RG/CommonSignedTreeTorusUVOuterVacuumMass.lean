-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusDefectResummation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVRetainedMoment
public import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFatRooted
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleThinRooted
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCombinedTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEmptyCoordinate
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import Mathlib.Tactic

/-! # Sourced outer UV vacuum on the physical sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Lozenge Grassmann Transfer Weak51
open scoped ENNReal Topology

/-- Apply the all-order rooted sum to the actual thin, fat and free-source
outer UV tupling. The vacuum needs no outgoing field weight. Interaction
roots cost the number of sites and free-source roots cost the number of
specified orbit edges. -/
theorem physicalTorusOuterBareSiteConnected_le_of_rootMass
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {d : ℕ}
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori) (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (p : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff.weights = K.weights)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (u v ρ : ℝ) (hu : 0 < u) (hv : 0 < v) (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hdet : ∀ P, ((fatChart P).patchMatrix K.weights y).det ≠ 0) :
    let w := K.weights
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let k x z := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (torusFirstTreesMovingPhysicalFastRow T y mf) x z
    let interaction (P : RGTorusPattern T) :=
      torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected C u 0 0 0 0
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A) 1 +
      torusFirstTreesMovingSupportActivity (fatChart P).selected C u 0 0 0 0
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A)
        ((fatChart P).patchMatrix w y).det
    let L := max 1 (max (max 1 (Real.sqrt (1 + u ^ 2))) (max 1 (C.rowMass/u)))
    let free := ENNReal.ofReal (L^2)
    let charge := free * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
    let rate := 4 * (G * (δ + 3*charge) / ENNReal.ofReal v)
    (∀ x, (∑' z, k x z) ≤ G) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (rgTorusPatternSupport P) else 0) ≤ δ) →
    rate ≤ 1/2 →
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional (torusFirstTreesMovingSiteCovariance T y mf))
      (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A))
    Summable (fun m => ‖c m‖) ∧
      (∑' m, ‖c m‖) ≤
        (2 * ((Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞) * δ +
          (J.card : ℝ≥0∞) * (2*charge))).toReal := by
  classical
  intro w mf k interaction L free charge rate hrow hroot hrate c
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  let num : ℝ≥0∞ := (Fintype.card V : ℝ≥0∞) * δ + (J.card : ℝ≥0∞) * (2*charge)
  let activity := torusFirstTreesCombinedActivity (F := J) w y A interaction free
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hcharge : charge ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hnum : num ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hδ, ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (by norm_num) hcharge)⟩
  have hB : 2 * num ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hnum
  have hw : firstTreeWindowPatternSeries torusFirstTreesInputSupport activity k ≤ 2 * num := by
    have h := torusFirstTrees_combinedWindowSeries_le_of_interactionRooted J w y hy A ρ hρ
      hρone hA interaction k v hv G δ free hrow hroot
    refine h.trans ?_
    change num / (1-rate) ≤ 2 * num
    have hd : (2 : ℝ≥0∞)⁻¹ ≤ 1-rate := by
      calc
        _ = (1 : ℝ≥0∞) - 1/2 := by norm_num
        _ ≤ _ := tsub_le_tsub_left hrate _
    simpa only [div_eq_mul_inv, inv_inv, mul_comm num 2] using
      ENNReal.div_le_div_left hd num
  apply physicalTorusUVBareSiteOrder_summable_of_windowMass D β ξ hT cut y J A
    mf (K.externalMultiplier p) 0 0 activity k (2 * num) hB _ hw
  intro r p'
  rw [hcut, ← physicalTorusUVMovingTuple_empty_eq_scalar w y mf (K.externalMultiplier p) 0 0 out]
  let marks := (∅ : Finset V)
  have H := (torusFirstTrees_movingCombinedSiteTuple_le_of_class D β hβ ξ hξ hT split
    fatChart y hy₀ hy₁ hy₂ F K p hfast hmu hsmall hprofile u 0 0 0 0 hu
    le_rfl le_rfl le_rfl le_rfl
    (by simpa using C.externalExponent_pos.le) A p' out marks (by simp [marks]) hdet).1
  rw [show (2*0+0 : ℝ) = 0 by norm_num] at H
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, zero_add] at H
  exact (Finset.single_le_sum (f := fun U =>
    ENNReal.ofReal ‖torusFirstTreesMovingSiteTupleCoefficient w y mf (K.externalMultiplier p) 0 0 out p'
      (fun z => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern z) *
        torusFirstTreesMovingInputActivity D β ξ hT z) A U‖)
    (fun _ _ => bot_le) (Finset.mem_univ ∅)).trans (by
      simpa [torusFirstTreesMovingSiteTupleCoefficient, activity, k, free, L, interaction] using H)

/-- The fast row of the original outer UV site integral is the sampled
moving multiplier on the same quotient, including the signed gauge. -/
theorem physicalTorusOuterSiteCovariance_eq_movingSiteCovariance
    (T : RGTorusShape) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) (y : Fin 3 → ℂ) :
    witnessMovingPhysicalSiteCovariance T F z y =
      torusFirstTreesMovingSiteCovariance T y (movingFastCovarianceSymbol (sourceFastSetup F z)) := by
  ext i j
  simp only [witnessMovingPhysicalSiteCovariance, torusFirstTreesMovingSiteCovariance, Matrix.of_apply,
    Function.comp_apply, map_sub, witnessMovingFastQuotient, torusFirstStepMovingPeriodicRow]
  congr 2
  exact Fintype.sum_equiv (torusFirstStepCharacterModeIndex T).symm _ _ (fun _ => rfl)

private theorem outerVacuumRate_le
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    {P B L : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    let q := min family.c₀ ((3 * P / 32) * family.c₀)
    0 < q ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange,
      B * Real.exp (-family.c₀ * Real.rpow β (2/5)) +
        L * Real.exp (-(3 * P / 32) * (family.slice β).fatSize β) ≤
      (B+L) * Real.exp (-q * Real.rpow β (2/5)) := by
  intro q
  refine ⟨lt_min family.c₀_pos (by positivity [family.c₀_pos]), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ₁
  intro hβ
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ₁
  have hd : family.c₀ * Real.rpow β (2/5) ≤ (family.slice β).fatSize β := by
    have hpow : Real.rpow β (2/5) ≤ Real.sqrt β := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hβ₁ (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow family.c₀_pos.le).trans
      ((mul_le_mul_of_nonneg_right (family.c₀_bound β hβ) (Real.sqrt_nonneg β)).trans
        ((family.slice β).fatSize_lower β hβ))
  rw [add_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hB
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.rpow_nonneg hβ₀ _)
  · apply mul_le_mul_of_nonneg_left _ hL
    apply Real.exp_le_exp.mpr
    have hq : q * Real.rpow β (2/5) ≤ (3 * P / 32) * (family.slice β).fatSize β :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hβ₀ _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd (by positivity))
    simpa only [neg_mul] using neg_le_neg hq

/-- The rooted outer UV log orders have an absolute mass on a common
source disc, with the radius and temperature threshold fixed before
the regular torus and unit twist. The ordinary activity costs the
volume and the free-source activity costs only the support. -/
theorem physicalTorusOuterBareSiteConnected_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) (C : FirstStepFamilyConstants)
    (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w) :
    ∃ R q B Ksrc : ℝ, 0 < R ∧ 0 < q ∧ 0 < B ∧ 0 < Ksrc ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (w : LiquidHoneycombWeights) (hw : w ∈ W.weights)
          (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
        ∀ (F : DressedDispersionSourceFastFamily)
          (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
          (p : DressedSourceParameter F.s₀.val F.bStar),
          K.weights = w → (∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x) →
          (sourceFastSetup F p).mu = kasteleynSymbol w →
          2 * C.scale < firstIntegrationBoundaryScale w →
          (∀ k, K.externalMultiplier p k =
            firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) →
        ∀ (cut : TorusFirstStepCutoff), cut.cutoff.weights = w →
        ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
          (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ),
          0 ≤ ρ → ρ ≤ R → (∀ e, ‖A e‖ ≤ ρ) →
          let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
            (gaussianCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F p y))
            (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A))
          Summable (fun m => ‖c m‖) ∧ (∑' m, ‖c m‖) ≤
            B * Real.exp (-q * Real.rpow β (2/5)) *
              Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) + Ksrc * ρ * J.card := by
  classical
  let G := 24 * C.rowMass
  have hG : 0 ≤ G := mul_nonneg (by norm_num) C.rowMass_pos.le
  let v := P₀/16
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨u, r, L, hu, hr, hL, hf⟩ :=
    coefficientRgMovingSupportFatRootedSum_uniform_of_externalInputs family hparity hexistence
      W C P₀ 0 0 0 hP₀ le_rfl hpressure (by simp; positivity) (by linarith)
  obtain ⟨B, hB, ht⟩ := coefficientRgMovingSupportThinRootedSum_uniform family C
    u 0 0 0 0 r v le_rfl hr.le hv.le
  let q := min family.c₀ ((3 * P₀ / 32) * family.c₀)
  obtain ⟨hq, hrate⟩ := outerVacuumRate_le family hP₀ hB.le hL.le
  let L₀ := max 1 (max (max 1 (Real.sqrt (1 + u ^ 2))) (max 1 (C.rowMass/u)))
  let K₀ := L₀^2 * 2 * Real.exp (2*v)
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hK₀ : 0 < K₀ := by dsimp only [K₀]; positivity
  let b := v / (16*(G+1))
  have hb : 0 < b := by dsimp [b]; positivity
  let R := min r (min 1 (b/(3*K₀)))
  have hR : 0 < R := lt_min hr (lt_min one_pos (by positivity))
  let rate (β : ℝ) := (B+L) * Real.exp (-q * Real.rpow β (2/5))
  have hdec : Tendsto rate atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2/5)).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hq))
    simpa only [Function.comp_def, mul_zero, rate, Real.rpow_eq_pow, q] using h.const_mul (B+L)
  refine ⟨R,q,2*(B+L),4*K₀,hR,hq,by positivity,by positivity,?_⟩
  filter_upwards [hf, ht, hrate, (tendsto_order.1 hdec).2 b hb] with β hf ht hrate hdecβ
  intro D hβ
  obtain ⟨N, hf⟩ := hf hβ
  refine ⟨N, ?_⟩
  intro w hw ξ hξ split T hT hN y hy₀ hy₁ hy₂ F K p hK hfast hmu hsmall hprofile
    cut hcut d out J A ρ hρ hρR hA c
  have hrow (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' z, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
        (torusFirstTreesMovingPhysicalFastRow T y (movingFastCovarianceSymbol (sourceFastSetup F p))) x z) ≤
        ENNReal.ofReal G := by
    have h := torusFirstTrees_movingStencilEdge_row_le_of_class T y F K p hfast 0 le_rfl
      C.rowExponent_pos.le x
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ 2)).trans_eq ?_
    simp only [G, zero_mul, Real.exp_zero, one_mul]
    rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ))]
    norm_num
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hρr : ρ ≤ r := hρR.trans (min_le_left _ _)
  have hρ₁ : ρ ≤ 1 := hρR.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨fat, hf⟩ := hf w hw ξ hξ split T hT hN
  obtain ⟨hd, hfat⟩ := hf y hy₀ hy₁ hy₂ A (fun e => (hA e).trans hρr)
  have hthin := ht hβ w ξ hξ split T hT y hy A (fun e => (hA e).trans hρr)
  let δt := B * Real.exp (-family.c₀ * Real.rpow β (2/5))
  let δf := L * Real.exp (-(3 * P₀ / 32) * D.fatSize β)
  let δ := δt + δf
  have hδ : 0 ≤ δ := by dsimp [δ,δt,δf]; positivity
  have hδr : δ ≤ rate β := hrate hβ
  have hcharge : 3*K₀*ρ ≤ b := by
    have h := (le_div_iff₀ (by positivity : 0 < 3*K₀)).mp
      (hρR.trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [mul_comm ρ (3*K₀)] using h
  have hrateg : 4 * (G * (δ + 3*(K₀*ρ)) / v) ≤ 1/2 := by
    calc
      _ ≤ 4 * (G * (2*b) / v) := by
        gcongr
        linarith [hδr.trans hdecβ.le]
      _ = G / (2*(G+1)) := by dsimp [b]; field_simp <;> ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith
  have hE : ENNReal.ofReal (L₀^2) * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)) =
      ENNReal.ofReal (K₀*ρ) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [K₀]
    ring
  have hrateg' := ENNReal.ofReal_le_ofReal hrateg
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hv,
    ENNReal.ofReal_mul hG, ENNReal.ofReal_add hδ (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)] at hrateg'
  have hn := physicalTorusOuterBareSiteConnected_le_of_rootMass D β hβ ξ hξ hT split
    fat y hy₀ hy₁ hy₂ F K p hfast (by rwa [hK]) (by rwa [hK]) (by simpa only [hK] using hprofile)
    cut (hcut.trans hK.symm) out J A u v ρ hu hv hρ hρ₁ (fun e _ => hA e) (ENNReal.ofReal G)
    (ENNReal.ofReal δ) ENNReal.ofReal_ne_top (by simpa only [hK] using hd)
  have hrateg'' :
      4 * (ENNReal.ofReal G * (ENNReal.ofReal δ + 3 * (ENNReal.ofReal (L₀^2) *
        ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v)))) / ENNReal.ofReal v) ≤ 1/2 := by
    rw [hE]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at hrateg'
    simpa only [ENNReal.ofReal_ofNat] using hrateg'
  have hh := hn hrow (by
    intro x
    rw [ENNReal.ofReal_add (show 0 ≤ δt by dsimp [δt]; positivity) (show 0 ≤ δf by dsimp [δf]; positivity)]
    simp only [hK]
    simp_rw [add_mul]
    have hsplit (P : RGTorusPattern T) (a b : ℝ≥0∞) :
        (if x ∈ rgTorusPatternSupport P then a + b else 0) =
          (if x ∈ rgTorusPatternSupport P then a else 0) +
          (if x ∈ rgTorusPatternSupport P then b else 0) := by split_ifs <;> simp
    simp_rw [hsplit]
    rw [ENNReal.tsum_add]
    exact add_le_add (by simpa [δt] using hthin x) (by simpa [δf, v] using hfat x)) hrateg''
  dsimp only [c]
  rw [physicalTorusOuterSiteCovariance_eq_movingSiteCovariance]
  refine ⟨hh.1, hh.2.trans ?_⟩
  change (2 * ((Fintype.card _ : ℝ≥0∞) * ENNReal.ofReal δ +
    (J.card : ℝ≥0∞) * (2 * (ENNReal.ofReal (L₀^2) * ENNReal.ofReal (2*ρ) *
      ENNReal.ofReal (Real.exp (2*v)))))).toReal ≤ _
  rw [hE, ENNReal.toReal_mul, ENNReal.toReal_add]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal (mul_nonneg hK₀.le hρ)]
    have h := mul_le_mul_of_nonneg_right hδr (Nat.cast_nonneg (α := ℝ) (Fintype.card
      (QuotientHexVertex (rgPeriodLattice T.basis))))
    dsimp only [rate] at h
    nlinarith only [h]
  · exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)

end TiltedIsing.Impl.RG.Packet3


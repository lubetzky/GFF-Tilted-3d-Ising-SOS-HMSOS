-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart
public import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
public import TiltedIsing.Impl.RG.FirstStepFamilyMoving
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import TiltedIsing.Impl.RG.InfraredCutoffReality
import Mathlib.Tactic

/-! # Joint continuity of the fast covariance on the prescribed-zero chart -/

public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory
open scoped ComplexConjugate Topology

private theorem fixedZeroJointAdaptedCutoff
    {X : Type*} [TopologicalSpace X] (P : X → PhysicalDispersionSetup)
    (s : {u : ℝ // 0 < u}) (hs : ∀ t, (P t).s0 = s)
    (hχ : ∀ t, (P t).chi = honeycombShellCutoff)
    (hL : Continuous fun t => physicalDispersionLinearCoefficient (P t)) :
    Continuous fun z : X × (ℝ × ℝ) => physicalDispersionAdaptedCutoff (P z.1) z.2 := by
  have hLin : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionLinearPlus (P z.1) z.2 := by
    unfold physicalDispersionLinearPlus
    have hℓ := hL.comp (continuous_fst : Continuous (Prod.fst : X × (ℝ × ℝ) → X))
    exact (hℓ.fst.mul (Complex.continuous_ofReal.comp continuous_snd.fst)).add
      (hℓ.snd.mul (Complex.continuous_ofReal.comp continuous_snd.snd))
  have hMap : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionCoordinateMap (P z.1) z.2 :=
    (Complex.continuous_re.comp hLin).prodMk (Complex.continuous_im.comp hLin)
  have hscaled : Continuous fun z : X × (ℝ × ℝ) =>
      ((physicalDispersionCoordinateMap (P z.1) z.2).1 / s.val,
        (physicalDispersionCoordinateMap (P z.1) z.2).2 / s.val) :=
    (hMap.fst.div_const _).prodMk (hMap.snd.div_const _)
  have hprofile : Continuous honeycombShellCutoff := honeycombShellCutoff_contDiff.continuous
  exact (hprofile.comp hscaled).congr fun z => by
    simp only [Function.comp_apply, physicalDispersionAdaptedCutoff, hs, hχ]

private theorem fixedZeroJointPhysicalCutoff
    {X : Type*} [TopologicalSpace X] (P : X → PhysicalDispersionSetup)
    (hplus : Continuous fun t => physicalDispersionPlusCenter (P t))
    (hloc : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionAdaptedCutoff (P z.1) z.2)
    {R : ℝ} (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hzero : ∀ t q, R < momentumNorm q → physicalDispersionAdaptedCutoff (P t) q = 0) :
    Continuous fun z : X × (ℝ × ℝ) => physicalDispersionCutoff (P z.1) z.2 := by
  have hminus : Continuous fun t => physicalDispersionMinusCenter (P t) := by
    exact hplus.neg.congr fun t => by
      simp [physicalDispersionPlusCenter, physicalDispersionMinusCenter, physicalDispersionPoint]
  let f (z : X × (ℝ × ℝ)) : ℂ := physicalDispersionAdaptedCutoff (P z.1) z.2
  have hf : Continuous f := Complex.continuous_ofReal.comp hloc
  have hfzero : ∀ t q, R < momentumNorm q → f (t, q) = 0 := by
    intro t q hq
    simp [f, hzero t q hq]
  have hp := continuous_periodizedLocalCorrection_of_support _ hplus f hf R hR hRpi hfzero
  have hm := continuous_periodizedLocalCorrection_of_support _ hminus f hf R hR hRpi hfzero
  apply ((Complex.continuous_re.comp hp).add (Complex.continuous_re.comp hm)).congr
  intro z
  simp [Function.comp_apply, f, physicalDispersionCutoff,
    physicalDispersionPlusCenter, physicalDispersionMinusCenter]

private theorem fixedZeroJointBareSymbol
    {X : Type*} [TopologicalSpace X] (w : X → LiquidHoneycombWeights)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t)) :
    Continuous fun z : X × (ℝ × ℝ) => kasteleynSymbol (w z.1) z.2 := by
  have h (i : Fin 3) : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t) i :=
    (continuous_apply i).comp hw
  have ha : Continuous fun t => (w t).a := by
    simpa [coefficientRgLiquidWeightCoordinates] using h 0
  have hb : Continuous fun t => (w t).b := by
    simpa [coefficientRgLiquidWeightCoordinates] using h 1
  have hc : Continuous fun t => (w t).c := by
    simpa [coefficientRgLiquidWeightCoordinates] using h 2
  unfold kasteleynSymbol
  have ha' := Complex.continuous_ofReal.comp (ha.comp (continuous_fst :
    Continuous (Prod.fst : X × (ℝ × ℝ) → X)))
  have hb' := Complex.continuous_ofReal.comp (hb.comp (continuous_fst :
    Continuous (Prod.fst : X × (ℝ × ℝ) → X)))
  have hc' := Complex.continuous_ofReal.comp (hc.comp (continuous_fst :
    Continuous (Prod.fst : X × (ℝ × ℝ) → X)))
  exact (ha'.add (hb'.mul ((Complex.continuous_ofReal.comp continuous_snd.fst).const_mul
    Complex.I).cexp)).add (hc'.mul ((Complex.continuous_ofReal.comp continuous_snd.snd).const_mul
    Complex.I).cexp)

private theorem fixedZeroJointLinearCoefficient
    {X : Type*} [TopologicalSpace X] (w : X → LiquidHoneycombWeights) (P : X → PhysicalDispersionSetup)
    (y : X → PhysicalChartParameter) (p : X → ℂ)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t))
    (hy : Continuous y) (hp : Continuous p)
    (hL : ∀ t, physicalDispersionLinearCoefficient (P t) =
      bareGradientCoordinates (kasteleynBareDispersion (w t)) (p t) - (y t).2) :
    Continuous fun t => physicalDispersionLinearCoefficient (P t) := by
  have h (i : Fin 3) : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t) i :=
    (continuous_apply i).comp hw
  have hb : Continuous fun t => (w t).b := by
    simpa [coefficientRgLiquidWeightCoordinates] using h 1
  have hc : Continuous fun t => (w t).c := by
    simpa [coefficientRgLiquidWeightCoordinates] using h 2
  simp only [kasteleynBareGradientCoordinates] at hL
  simp only [funext hL]
  fun_prop

private theorem normalizedInverse_continuous_of_bound
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (m : X → (ℝ × ℝ) → ℂ) (hmeas : ∀ t, Measurable (m t))
    {B : ℝ} (hB : ∀ t k, k ∈ momentumSquare → ‖m t k‖ ≤ B)
    (hparam : ∀ t₀, ∀ᵐ k ∂fatPatternMomentumMeasure, ContinuousAt (fun t => m t k) t₀)
    (x : ℤ × ℤ) :
    Continuous fun t => normalizedFourierInverse (m t) x := by
  simp only [normalizedFourierInverse_eq_momentumIntegral]
  apply continuous_iff_continuousAt.mpr
  intro t₀
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B)
  · filter_upwards with t
    exact (hmeas t).aestronglyMeasurable.mul (correctGramCharacter_memLp x).aestronglyMeasurable
  · filter_upwards with t
    filter_upwards [firstStepFamily_ae_momentumSquare] with k hk
    rw [norm_mul, show ‖Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1
      from correctGramCharacter_norm x k, mul_one]
    exact hB t k hk
  · exact integrable_const B
  · filter_upwards [hparam t₀] with k hk
    exact (hk.mul continuousAt_const).tendsto

private theorem fixedZeroFastNormalizedInverse_continuous
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (w : X → LiquidHoneycombWeights) (P : X → PhysicalDispersionSetup)
    (hμ : ∀ t k, (P t).mu k = kasteleynSymbol (w t) k)
    (hμc : Continuous fun z : X × (ℝ × ℝ) => (P z.1).mu z.2)
    (hχ : Continuous fun z : X × (ℝ × ℝ) => physicalDispersionCutoff (P z.1) z.2)
    {B : ℝ} (hB : ∀ t k, k ∈ momentumSquare → ‖movingFastCovarianceSymbol (P t) k‖ ≤ B)
    (x : ℤ × ℤ) :
    Continuous fun t => normalizedFourierInverse (movingFastCovarianceSymbol (P t)) x := by
  have hquot (t : X) (k : ℝ × ℝ) :
      movingFastCovarianceSymbol (P t) k =
        (1 - (physicalDispersionCutoff (P t) k : ℂ)) / (P t).mu k := by
    by_cases h : (P t).mu k = 0 <;> simp [movingFastCovarianceSymbol, h]
  have hχc : Continuous fun z : X × (ℝ × ℝ) => (1 : ℂ) - ↑(physicalDispersionCutoff (P z.1) z.2) :=
    continuous_const.sub (Complex.continuous_ofReal.comp hχ)
  refine normalizedInverse_continuous_of_bound (fun t => movingFastCovarianceSymbol (P t)) ?_ hB ?_ x
  · intro t
    change Measurable (fun k => movingFastCovarianceSymbol (P t) k)
    simp only [hquot]
    exact (hχc.comp (continuous_const.prodMk continuous_id)).measurable.div
      (hμc.comp (continuous_const.prodMk continuous_id)).measurable
  · intro t₀
    have hroot (k : ℝ × ℝ) : ∀ᵐ q ∂fatPatternMomentumMeasure, q ≠ k := by
      apply ae_iff.mpr
      simp [fatPatternMomentumMeasure]
    filter_upwards [firstStepFamily_ae_momentumSquare, hroot (liquidRootPlus (w t₀)),
      hroot (liquidRootMinus (w t₀))] with k hk hp hm
    have hnonzero : (P t₀).mu k ≠ 0 := by
      rw [hμ]
      exact fun hz => ((kasteleynSymbol_zero_iff_liquidRoots (w t₀) k hk).mp hz).elim hp hm
    simp only [hquot]
    have htk : Continuous fun t : X => (t, k) := continuous_id.prodMk continuous_const
    exact (hχc.comp htk).continuousAt.div (hμc.comp htk).continuousAt hnonzero

/-- The actual prescribed-center Kasteleyn setups have continuous fast Fourier rows
when the compact chart supplies its interior support radius and common multiplier
budget. The center and differential are those on the same canonical inverse branch.
See the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFixedZeroFastRows_continuous_of_chartBounds
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (w : X → LiquidHoneycombWeights) (P : X → PhysicalDispersionSetup)
    (y : X → PhysicalChartParameter) (p : X → ℂ) (s : {u : ℝ // 0 < u})
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t))
    (hy : Continuous y) (hp : Continuous p)
    (hcenter : ∀ t, physicalDispersionPlusPoint (P t) = p t)
    (hL : ∀ t, physicalDispersionLinearCoefficient (P t) =
      bareGradientCoordinates (kasteleynBareDispersion (w t)) (p t) - (y t).2)
    (hs : ∀ t, (P t).s0 = s) (hχ : ∀ t, (P t).chi = honeycombShellCutoff)
    (hμ : ∀ t k, (P t).mu k = kasteleynSymbol (w t) k)
    {R B : ℝ} (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hzero : ∀ t q, R < momentumNorm q → physicalDispersionAdaptedCutoff (P t) q = 0)
    (hB : ∀ t k, k ∈ momentumSquare → ‖movingFastCovarianceSymbol (P t) k‖ ≤ B)
    (x : ℤ × ℤ) :
    Continuous fun t => normalizedFourierInverse (movingFastCovarianceSymbol (P t)) x := by
  have hpc : Continuous fun t => physicalDispersionPlusCenter (P t) :=
    (Complex.lipschitz_equivRealProd.continuous.comp hp).congr fun t => by
      simp [physicalDispersionPlusCenter, physicalDispersionPoint, hcenter]
  have hℓ := fixedZeroJointLinearCoefficient w P y p hw hy hp hL
  have hcut := fixedZeroJointPhysicalCutoff P hpc (fixedZeroJointAdaptedCutoff P s hs hχ hℓ)
    hR hRpi hzero
  have hbare : Continuous fun z : X × (ℝ × ℝ) => (P z.1).mu z.2 :=
    (fixedZeroJointBareSymbol w hw).congr fun z => (hμ z.1 z.2).symm
  exact fixedZeroFastNormalizedInverse_continuous w P hμ hbare hcut hB x

/-- Both external convolution rows vary continuously with the Kasteleyn weights
at a common external cutoff scale. The finite momentum integral has the same
Gevrey profile for every weight. Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgExternalRows_continuous_of_weightCoordinates
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (W : CoefficientRgCompactLiquidWeightSet) (w : X → LiquidHoneycombWeights)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t))
    (hmem : ∀ t, w t ∈ W.weights) {d : ℝ} (hd : 0 < d)
    (hsmall : ∀ t, d < firstIntegrationBoundaryScale (w t))
    (j : Fin 2) (x : ℤ × ℤ) :
    Continuous fun t => firstIntegrationExternalKernel (w t) firstParametersProfile.toFun d j x := by
  let v := fun t => coefficientRgLiquidWeightCoordinates (w t)
  have hv : Set.MapsTo v Set.univ (coefficientRgLiquidWeightCoordinates '' W.weights) :=
    fun t _ => ⟨w t, hmem t, rfl⟩
  have h₁ := continuousOn_univ.mp ((kasteleynCoordinateAngle₁_continuousOn W).comp hw.continuousOn hv)
  have h₂ := continuousOn_univ.mp ((kasteleynCoordinateAngle₂_continuousOn W).comp hw.continuousOn hv)
  simp only [Function.comp_def, kasteleynCoordinateAngle₁_coordinates,
    kasteleynCoordinateAngle₂_coordinates] at h₁ h₂
  have hp : Continuous fun t => liquidRootPlus (w t) := h₁.prodMk h₂.neg
  have hm : Continuous fun t => liquidRootMinus (w t) := h₁.neg.prodMk h₂
  let ζ := firstParametersProfile.toFun
  have hζ : Continuous ζ := firstParametersProfile.gevrey.1.continuous
  let m (t : X) (k : ℝ × ℝ) :=
    (kasteleynSymbol (w t) k) ^ (j : ℕ) * firstIntegrationExternalCutoffSymbol (w t) ζ d k
  have hmc : Continuous fun z : X × (ℝ × ℝ) => m z.1 z.2 := by
    have hlocal (p : X → ℝ × ℝ) (hp : Continuous p) : Continuous fun z : X × (ℝ × ℝ) =>
        firstIntegrationRescaledSymbol ζ d 0 (p z.1) z.2 := by
      simp only [firstIntegrationRescaledSymbol, pow_zero, one_mul]
      have hdiff : Continuous (fun z : X × (ℝ × ℝ) => z.2 - p z.1) :=
        continuous_snd.sub (hp.comp continuous_fst)
      exact hζ.comp (hdiff.const_smul d⁻¹)
    have hcut : Continuous fun z : X × (ℝ × ℝ) =>
        firstIntegrationExternalCutoffSymbol (w z.1) ζ d z.2 :=
      (hlocal (fun t => liquidRootPlus (w t)) hp).add
        (hlocal (fun t => liquidRootMinus (w t)) hm)
    exact ((fixedZeroJointBareSymbol w hw).pow (j : ℕ)).mul hcut
  obtain ⟨B, _, _, _, hG⟩ := firstParametersProfile.gevrey.2
  have hprof (q : ℝ × ℝ) : ‖ζ q‖ ≤ B := by
    simpa [ζ, norm_iteratedFDeriv_zero] using hG 0 q
  have hμ (t : X) (k : ℝ × ℝ) : ‖kasteleynSymbol (w t) k‖ ≤ 3 := by
    let u := w t
    have ha : u.a ≤ 1 := (le_max_left u.a _).trans_eq u.max_eq_one
    have hb : u.b ≤ 1 := ((le_max_left u.b u.c).trans (le_max_right u.a _)).trans_eq u.max_eq_one
    have hc : u.c ≤ 1 := ((le_max_right u.b u.c).trans (le_max_right u.a _)).trans_eq u.max_eq_one
    unfold kasteleynSymbol
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg u.a_pos.le, Real.norm_of_nonneg u.b_pos.le,
      Real.norm_of_nonneg u.c_pos.le]
    linarith
  have hnorm (t : X) (k : ℝ × ℝ) (_ : k ∈ momentumSquare) : ‖m t k‖ ≤ 3 * (2 * B) := by
    have hμj : ‖(kasteleynSymbol (w t) k) ^ (j : ℕ)‖ ≤ 3 := by
      fin_cases j
      · simp
      · simpa using hμ t k
    have hcut : ‖firstIntegrationExternalCutoffSymbol (w t) ζ d k‖ ≤ 2 * B := by
      simp only [firstIntegrationExternalCutoffSymbol, firstIntegrationRescaledSymbol, pow_zero, one_mul]
      rw [two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hprof _) (hprof _))
    dsimp only [m]
    rw [norm_mul]
    exact mul_le_mul hμj hcut (norm_nonneg _) (by norm_num)
  have hcont := normalizedInverse_continuous_of_bound m
    (fun t => (hmc.comp (continuous_const.prodMk continuous_id)).measurable) hnorm
    (fun t => Filter.Eventually.of_forall fun k =>
      (hmc.comp (continuous_id.prodMk continuous_const)).continuousAt) x
  exact hcont.congr fun t =>
    (firstIntegrationExternalKernel_eq_normalizedInverse (w t)
      firstParametersProfile.support d hd (hsmall t) j x).symm

private theorem fixedZeroFastAdaptedCutoff_support
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (q : ℝ × ℝ)
    (h : physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ≠ 0) :
    momentumNorm q ≤ firstStepFamilyMovingSupportConstant F.source * F.s₀.val := by
  let S := F.toSmall
  let B := dressedSourceChartControl F.source
  have hsmall : dressedSourceFastScale F.source ≤ B.scaleBound :=
    (dressedSourceFastScale_spec F.source).2.1.trans
      ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans
        (dressedSourceContinuityEpsilon_spec F.source).2.1)
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.val q ≠ 0 := by
    have heq := dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily (S.sourceParameter y) q
    exact heq ▸ h
  have hsupport := B.plusSupport F.s₀.val F.s₀.property (F.s₀_small.trans hsmall)
    F.bStar F.bStar_pos (F.bStar_small.trans hsmall) y.val y.property q hcut
  have hpoint := (dressedSourcePointEstimate F.source).pointBound_pos.le
  exact hsupport.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hpoint) F.s₀.property.le)

open Set TiltedIsing.Impl.Transfer

/-- On the actual fixed-zero image of a compact set of densities, the first-integration
fast Fourier rows are jointly continuous in the density and quadratic parameter.
Both chart scales are selected from one positive threshold. The Fourier integral uses
the prescribed-zero physical setup at the moving Kasteleyn weight, with its common
support and Gram reserves. See the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFixedZeroFastRows_uniform_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) {c : ℝ} (hc : 0 ≤ c) :
    ∃ (r : ℝ) (W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights),
      Continuous (fun t => coefficientRgLiquidWeightCoordinates (W t)) ∧
      ∃ a > 0, ∀ (s : {u : ℝ // 0 < u}) (b : ℝ), s.val ≤ a → 0 < b → b ≤ a →
      ∃ (C : FirstStepFamilyConstants)
        (Kf : ∀ _ : range W, FirstStepFamilyData (DressedSourceParameter s.val b) C)
        (P₀ E₀ a₀ : ℝ),
        CoefficientRgFirstStepSpatialUniformInputs (fun _ : range W => C)
          (fun i => freeDimerPressure (Kf i).weights) c P₀ C.scale C.ordinaryMass E₀
          a₀ C.externalMass C.rowMass ∧
        (∃ envelope, ∀ i, (Kf i).envelope = envelope) ∧
        (∃ row : (ℤ × ℤ) → ℝ, (∀ x, 0 ≤ row x) ∧
          Summable (fun x => firstIntegrationSpatialWeight C.externalExponent x * row x) ∧
          ∀ i y x, ‖(Kf i).externalKernel y x‖ ≤ row x) ∧
        (∀ i : range W, (Kf i).weights = i.val ∧
          2 * C.scale < firstIntegrationBoundaryScale i.val ∧
          3 * (2 * C.scale) < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
          ∀ y k, (Kf i).externalMultiplier y k =
            firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
      ∃ (Z : K × DressedSourceParameter s.val b → Metric.closedBall (0 : ℂ) r)
        (P : K × DressedSourceParameter s.val b → PhysicalDispersionSetup)
        (D : K × DressedSourceParameter s.val b → AdaptedInfraredCutoffData)
        (B : ℝ), 0 < B ∧
        (∀ t, (Z t : ℂ) = (s.val : ℂ) * t.2.val.1) ∧
        (∀ t, let F := kasteleynDressedDispersionSourceData (W (t.1, Z t))
          ∃ h : t.2.val ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
            (F.chart.simpleZero 0) s, P t = dressedSourceSetupAt F s t.2.val h) ∧
        (∀ t k, k ∈ momentumSquare →
          (physicalDressedDispersion (P t) k = 0 ↔
            k = coefficientRgOrientedFermiMomentum t.1 ∨ k = -coefficientRgOrientedFermiMomentum t.1)) ∧
        (∀ t, (D t).shell.dStar = s ∧
          (D t).shell.p 0 = coefficientRgOrientedFermiMomentum t.1 ∧
          (∀ k, (D t).shell.D k = physicalDressedDispersion (P t) k) ∧
          (∀ q, linearDispersion (D t).shell 0 q = physicalDispersionLinearPlus (P t) q) ∧
          (∀ q, (D t).A q = physicalDispersionCoordinateMap (P t) q) ∧
          (∀ q, (D t).shell.chi q = (P t).chi q)) ∧
        (∀ t j, j ≤ 3 → ∀ k ∈ momentumSquare,
          coefficientRgLiquidWeightRatioDistance (W (t.1, Z t)) t.1 +
            CoefficientRgDressedDispersionC3Deviation (P t) t.1 j k ≤
              B * physicalChartParameterNorm t.2.val) ∧
        (∀ t, let i : range W := ⟨W (t.1, Z t), mem_range_self (t.1, Z t)⟩
          (Kf i).weights = i.val ∧
          (∀ x, (Kf i).covariance.kernel t.2 x =
            normalizedFourierInverse (movingFastCovarianceSymbol (P t)) x) ∧
          ∀ k, (Kf i).externalMultiplier t.2 k =
            firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k) ∧
        (∀ t x, let i : range W := ⟨W (t.1, Z t), mem_range_self (t.1, Z t)⟩
          conj ((Kf i).covariance.kernel t.2 x) = (Kf i).covariance.kernel t.2 x) ∧
        ∀ x, let i (t : K × DressedSourceParameter s.val b) : range W :=
          ⟨W (t.1, Z t), mem_range_self (t.1, Z t)⟩
        (Continuous fun t => (Kf (i t)).covariance.kernel t.2 x) ∧
        (Continuous fun t => (Kf (i t)).externalKernel t.2 x) ∧
        (Continuous fun t => (Kf (i t)).externalInterior t.2 x) := by
  classical
  obtain ⟨r, _, W, hW, _, a₁, ha₁, hgeom⟩ := coefficientRgFixedZeroExactChart_of_isCompact K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcompact : IsCompact (coefficientRgLiquidWeightCoordinates '' range W) := by
    rw [← range_comp]
    exact isCompact_range hW
  let U : CoefficientRgCompactLiquidWeightSet := ⟨range W, hcompact⟩
  obtain ⟨a₂, A, ha₂, hA, hrows⟩ := coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff U
  obtain ⟨a₃, ha₃, hclasses⟩ := coefficientRgKasteleynMovingClass_uniform_with_outerCutoff_and_envelopes U hc
  let a := min (min a₁ a₃) (min a₂ (1 / A))
  refine ⟨r, W, hW, a, lt_min (lt_min ha₁ ha₃) (lt_min ha₂ (by positivity)), ?_⟩
  intro s b hs hb hbsmall
  have ha₁' : a ≤ a₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ha₂' : a ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃' : a ≤ a₃ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨Cgeo, hCgeo, hgeo⟩ := hgeom s b (hs.trans ha₁') hb (hbsmall.trans ha₁')
  obtain ⟨B, _, _, _, _, _, _, _, _, _, hrow⟩ :=
    hrows s (hs.trans ha₂') b hb (hbsmall.trans ha₂')
  obtain ⟨C, Kf, P₀, E₀, a₀, hspatial, henv, hextRow, hclass⟩ :=
    hclasses s (hs.trans ha₃') b hb (hbsmall.trans ha₃')
  let : FirstCountableTopology OpenDensitySimplex := by
    unfold OpenDensitySimplex
    infer_instance
  let X := K × DressedSourceParameter s.val b
  let : FirstCountableTopology X := by
    dsimp [X]
    infer_instance
  choose Z hZ hpoint using fun t : X => hgeo t.1 t.2
  let w (t : X) := W (t.1, Z t)
  let F (t : X) := kasteleynDressedDispersionSourceData (w t)
  choose hy hp hL hz hbudget using hpoint
  let P (t : X) := dressedSourceSetupAt (F t) s t.2.val (hy t)
  let idx (t : X) : U.weights := ⟨w t, mem_range_self (t.1, Z t)⟩
  have hphysical (t : X) :
      (Kf (idx t)).weights = w t ∧
      (∀ x, (Kf (idx t)).covariance.kernel t.2 x =
        normalizedFourierInverse (movingFastCovarianceSymbol (P t)) x) ∧
      ∀ k, (Kf (idx t)).externalMultiplier t.2 k =
        firstStepFamilyPeriodicExternal (w t) firstParametersProfile.toFun (2 * C.scale) k := by
    obtain ⟨Wt, hs', hb', _, _, _, _, hw, hcov, hExt, _, _, _⟩ := hclass (idx t)
    let G := kasteleynMovingFastFamilyOf (w t) Wt s b hb hs' hb'
    have hP : sourceFastSetup G t.2 = P t := rfl
    exact ⟨hw, fun x => (hcov t.2 x).trans
      ((firstStepFamilyMoving_normalizedInverse G t.2 x).trans
        (congrArg (fun S => normalizedFourierInverse (movingFastCovarianceSymbol S) x) hP)),
      hExt t.2⟩
  have hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (w t) := by
    have hZc : Continuous Z := by
      apply continuous_induced_rng.mpr
      change Continuous fun t : X => (Z t : ℂ)
      simp only [funext hZ]
      exact continuous_const.mul ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
    exact hW.comp (continuous_fst.prodMk hZc)
  let p (t : X) := physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1)
  have hpc : Continuous p := by
    have hval : Continuous (fun ρ : OpenDensitySimplex => ρ.val) := continuous_subtype_val
    have hsub : Continuous (fun ρ : K => (ρ : OpenDensitySimplex)) := continuous_subtype_val
    have hρ (i : Fin 3) : Continuous fun t : X => (t.1.val.val i : ℝ) :=
      (continuous_apply i).comp (hval.comp (hsub.comp continuous_fst))
    change Continuous fun t : X =>
      (↑(Real.pi * (1 - t.1.val.val 0)) : ℂ) + ↑(-Real.pi * (1 - t.1.val.val 1)) * Complex.I
    exact (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (hρ 0)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (hρ 1)))).mul
        continuous_const)
  obtain ⟨R, hR, hRpi, hlocal, hB⟩ :
      ∃ R : ℝ, 0 ≤ R ∧ R < Real.pi ∧
        (∀ t q, R < momentumNorm q → physicalDispersionAdaptedCutoff (P t) q = 0) ∧
        (∀ t k, k ∈ momentumSquare → ‖movingFastCovarianceSymbol (P t) k‖ ≤ B) := by
    have hAs : A * s.val ≤ 1 := by
      have hs' : s.val ≤ 1 / A :=
        hs.trans ((min_le_right (min a₁ a₃) _).trans (min_le_right a₂ _))
      linarith [(le_div_iff₀ hA).mp hs']
    have hbounds (t : X) :
        (∀ q, A * s.val < momentumNorm q → physicalDispersionAdaptedCutoff (P t) q = 0) ∧
        ∀ k, k ∈ momentumSquare → ‖movingFastCovarianceSymbol (P t) k‖ ≤ B := by
      obtain ⟨Wt, hs', hb', _, _, _, hsize, hsup, _⟩ := hrow (w t) (mem_range_self (t.1, Z t))
      let G := kasteleynMovingFastFamilyOf (w t) Wt s b hb hs' hb'
      have hP : sourceFastSetup G t.2 = P t := rfl
      refine ⟨?_, ?_⟩
      · intro q hq
        by_contra hn
        have hm := fixedZeroFastAdaptedCutoff_support G t.2 q (hP.symm ▸ hn)
        rw [hsize] at hm
        exact (not_le_of_gt hq) hm
      · intro k hk
        rw [← hP]
        exact hsup t.2 k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk)
    exact ⟨A * s.val, mul_nonneg hA.le s.property.le, hAs.trans_lt (by linarith [Real.pi_gt_three]),
      fun t => (hbounds t).1, fun t => (hbounds t).2⟩
  have hscale : 0 < 2 * C.scale := by positivity [C.scale_pos]
  have hboundary (t : X) : 2 * C.scale < firstIntegrationBoundaryScale (w t) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hb, _⟩ := hclass (idx t)
    linarith [C.scale_pos]
  have hExtChart (i : range W) : (Kf i).weights = i.val ∧
      2 * C.scale < firstIntegrationBoundaryScale i.val ∧
      3 * (2 * C.scale) < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
      ∀ y k, (Kf i).externalMultiplier y k =
        firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * C.scale) k := by
    obtain ⟨_, _, _, _, _, _, _, hw, _, he, _, hb, hsep⟩ := hclass i
    exact ⟨hw, by linarith [C.scale_pos], by linarith [C.scale_pos], he⟩
  have houter (t : X) : ∃ D : AdaptedInfraredCutoffData,
      D.shell.dStar = s ∧ D.shell.p 0 = coefficientRgOrientedFermiMomentum t.1 ∧
      (∀ k, D.shell.D k = physicalDressedDispersion (P t) k) ∧
      (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus (P t) q) ∧
      (∀ q, D.A q = physicalDispersionCoordinateMap (P t) q) ∧
      (∀ q, D.shell.chi q = (P t).chi q) := by
    obtain ⟨Wt, hs', hb', hsZero, hbZero, ho, _, _, _, _, _, _, _⟩ := hclass (idx t)
    let G := kasteleynMovingFastFamilyOf (w t) Wt s b hb hs' hb'
    let E : DressedDispersionSourceExactZeroFamily :=
      { source := G.source
        s₀ := s
        bStar := b
        bStar_pos := hb
        s₀_small := hsZero
        bStar_small := hbZero }
    obtain ⟨D, hD⟩ := coefficientRgMovingOuterCutoffs_of_scale E ho
    obtain ⟨hscale, hpoints, hsymbol, hlinear, hcoord, hcut⟩ := hD t.2
    have hF : sourceFastSetup E.toFast t.2 = P t := rfl
    rw [hF] at hsymbol hlinear hcoord hcut
    refine ⟨D t.2, hscale, ?_, hsymbol, hlinear, hcoord, hcut⟩
    rw [← hpoints]
    change Complex.equivRealProd (physicalDispersionPlusPoint (sourceFastSetup E.toFast t.2)) = _
    rw [hF, hp t]
    simp [physicalPlaneToComplex, Complex.equivRealProd]
  choose D hD using houter
  have hReal (t : X) (x : ℤ × ℤ) :
      conj ((Kf (idx t)).covariance.kernel t.2 x) = (Kf (idx t)).covariance.kernel t.2 x := by
    obtain ⟨Wt, hs', hb', _, _, _, _, _, hCov, _, _, _, _⟩ := hclass (idx t)
    let G := kasteleynMovingFastFamilyOf (w t) Wt s b hb hs' hb'
    have hSym (k : ℝ × ℝ) :
        movingFastCovarianceSymbol (sourceFastSetup G t.2) (-k) =
          conj (movingFastCovarianceSymbol (sourceFastSetup G t.2) k) := by
      have hCut : physicalDispersionCutoff (sourceFastSetup G t.2) (-k) =
          physicalDispersionCutoff (sourceFastSetup G t.2) k := G.physicalCutoff_even t.2 k
      have hMu : (sourceFastSetup G t.2).mu = kasteleynSymbol (w t) :=
        kasteleynMovingFastFamilyOf_mu (w t) Wt s b hb hs' hb' t.2
      unfold movingFastCovarianceSymbol
      rw [hCut]
      simp only [hMu, firstIntegration_symbol_conj]
      by_cases hz : kasteleynSymbol (w t) k = 0
      · simp [hz]
      · have hc : conj (kasteleynSymbol (w t) k) ≠ 0 := by simpa using hz
        simp [hz, hc]
    rw [hCov t.2 x, firstStepFamilyMoving_normalizedInverse G t.2 x]
    exact firstIntegrationNormalizedInverse_real hSym x
  refine ⟨C, Kf, P₀, E₀, a₀, hspatial, henv, hextRow, hExtChart, Z, P, D, Cgeo, hCgeo,
    hZ, fun t => ⟨hy t, rfl⟩, hz, hD, hbudget, hphysical, hReal, fun x => ?_⟩
  have hfast := coefficientRgFixedZeroFastRows_continuous_of_chartBounds w P (fun t : X => t.2.val)
    p s hw (continuous_subtype_val.comp continuous_snd) hpc hp hL (fun _ => rfl) (fun _ => rfl)
    (fun t => kasteleynBareDispersion_plane (w t)) hR hRpi hlocal hB x
  have hExt (j : Fin 2) := coefficientRgExternalRows_continuous_of_weightCoordinates U w hw
    (fun t => (idx t).property) hscale hboundary j x
  refine ⟨hfast.congr (fun t => ((hphysical t).2.1 x).symm), (hExt 0).congr ?_, (hExt 1).congr ?_⟩
  · intro t
    change _ = (Kf (idx t)).externalKernel t.2 x
    rw [(Kf (idx t)).external_fourier, funext (hphysical t).2.2]
    simpa using firstStepFamily_periodicExternal_fourier (w t) firstParametersProfile.support
      hscale (hboundary t) 0 x
  · intro t
    change _ = (Kf (idx t)).externalInterior t.2 x
    rw [(Kf (idx t)).external_interior_fourier, (Kf (idx t)).symbol_eq, (hphysical t).1,
      funext (hphysical t).2.2]
    simpa using firstStepFamily_periodicExternal_fourier (w t) firstParametersProfile.support
      hscale (hboundary t) 1 x

end TiltedIsing.Impl.RG

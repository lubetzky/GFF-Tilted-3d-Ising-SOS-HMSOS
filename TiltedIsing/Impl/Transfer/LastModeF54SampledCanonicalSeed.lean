-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberUltraviolet
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The compact signed ultraviolet seed at the realized interaction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

private theorem sampledUvError_le
    {H Nreal s sMin sMax β cd Cd uvRate amplitude cB a aEx BB bB C c B b : ℝ}
    (hH : 0 < H) (hNreal : 1 ≤ Nreal) (hs : 0 < s) (hsMin : 0 < sMin)
    (hsmin : sMin ≤ s) (hsmax : s ≤ sMax) (hβ₀ : 0 ≤ β)
    (hBB : 0 < BB) (hC : 0 < C) (hB : 0 < B) (haEx : 0 ≤ aEx) (huvr : 0 < uvRate)
    (hcd : cd ≤ min bB (min c b))
    (hspatial : uvRate ≤ min (min cB a / Real.sqrt (6 * H * sMax)) (aEx / Real.sqrt sMax))
    (hsize : (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * Cd) :
    ENNReal.ofReal ((s ^ 2)⁻¹ * (Real.exp (-cB * Real.sqrt (Nreal / (6 * H))) *
      (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
    (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) *
      Real.exp (-a * Real.sqrt (Nreal / (6 * H))))) +
      ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(aEx * Nreal))))) ≤
      ENNReal.ofReal (amplitude * coefficientRgMovingScale Cd cd β *
        Real.exp (-uvRate * Real.sqrt (Nreal * s))) := by
  let time := Real.exp (-cd * Real.rpow β (2 / 5))
  let spatial := Real.exp (-uvRate * Real.sqrt (Nreal * s))
  have hSmax : 0 < sMax := hs.trans_le hsmax
  have htime {r : ℝ} (hr : cd ≤ r) :
      Real.exp (-r * Real.rpow β (2 / 5)) ≤ time :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hr) (Real.rpow_nonneg hβ₀ _))
  have hsp {r : ℝ} (hr : min cB a ≤ r) :
      Real.exp (-r * Real.sqrt (Nreal / (6 * H))) ≤ spatial := by
    have he : Real.sqrt (Nreal * s) =
        Real.sqrt (6 * H * s) * Real.sqrt (Nreal / (6 * H)) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 * H * s)]
      congr 1
      field_simp
    have hcap : uvRate * Real.sqrt (6 * H * sMax) ≤ min cB a :=
      (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).mp (hspatial.trans (min_le_left _ _))
    have hr' : uvRate * Real.sqrt (6 * H * s) ≤ r :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left hsmax (by positivity))) huvr.le).trans (hcap.trans hr)
    apply Real.exp_le_exp.mpr
    rw [he, ← mul_assoc]
    simpa only [neg_mul] using
      mul_le_mul_of_nonneg_right (neg_le_neg hr') (Real.sqrt_nonneg (Nreal / (6 * H)))
  have hspEx : Real.exp (- (aEx * Nreal)) ≤ spatial := by
    have hcap : uvRate * Real.sqrt sMax ≤ aEx :=
      (le_div_iff₀ (Real.sqrt_pos.2 hSmax)).mp (hspatial.trans (min_le_right _ _))
    have hr : uvRate * Real.sqrt s ≤ aEx :=
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmax) huvr.le).trans hcap
    have hroot : Real.sqrt Nreal ≤ Nreal :=
      (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    apply Real.exp_le_exp.mpr
    rw [mul_comm Nreal s, Real.sqrt_mul hs.le, ← mul_assoc]
    simpa only [neg_mul] using neg_le_neg
      ((mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg Nreal)).trans
        (mul_le_mul_of_nonneg_left hroot haEx))
  have he₁ := mul_le_mul (hsp (min_le_left _ _))
    (mul_le_mul_of_nonneg_left (htime (hcd.trans (min_le_left _ _))) hBB.le)
    (by positivity) (Real.exp_pos _).le
  have he₂ := mul_le_mul
    (mul_le_mul_of_nonneg_left (htime (hcd.trans ((min_le_right _ _).trans (min_le_left _ _)))) hC.le)
    (hsp (min_le_right _ _)) (Real.exp_pos _).le (by positivity)
  have he₃ := mul_le_mul
    (mul_le_mul_of_nonneg_left (htime (hcd.trans ((min_le_right _ _).trans (min_le_right _ _)))) hB.le)
    hspEx (Real.exp_pos _).le (by positivity)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (s ^ 2)⁻¹ * (spatial * (BB * time)) +
        ((s ^ 2)⁻¹ * (C * time * spatial) + (s ^ 2)⁻¹ * (B * time * spatial)) :=
      add_le_add (mul_le_mul_of_nonneg_left he₁ (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left he₂ (by positivity))
          (mul_le_mul_of_nonneg_left he₃ (by positivity)))
    _ = ((s ^ 2)⁻¹ * (BB + C + B)) * time * spatial := by ring
    _ ≤ (amplitude * Cd) * time * spatial := by
      have hinv : (s ^ 2)⁻¹ ≤ (sMin ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hsMin 2) (pow_le_pow_left₀ hsMin.le hsmin 2)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hinv (by positivity)).trans hsize)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = _ := by dsimp only [coefficientRgMovingScale, time, spatial]; ring

/-- A common size cutoff absorbs the temperature cost of the signed
ultraviolet comparison while retaining half its spatial decay. The scale
floor is fixed before the cutoff and the active scale is chosen after it
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledUvError_nativeCutoff
    {H sMin sMax β cd Cd uvRate amplitude cB a aEx BB bB C c B b : ℝ}
    (hH : 0 < H) (hsMin : 0 < sMin) (hβ₀ : 0 ≤ β) (hCd : 0 < Cd) (hcd : 0 ≤ cd)
    (hAmp : 0 ≤ amplitude) (hBB : 0 < BB) (hC : 0 < C) (hB : 0 < B)
    (hbB : 0 ≤ bB) (hc : 0 ≤ c) (hb : 0 ≤ b) (hEx : 0 ≤ aEx) (huvr : 0 < uvRate)
    (hrate : cd ≤ min bB (min c b) ∨
      2 * uvRate ≤ min (min cB a / Real.sqrt (6 * H * sMax)) (aEx / Real.sqrt sMax))
    (hspatial : uvRate ≤ min (min cB a / Real.sqrt (6 * H * sMax)) (aEx / Real.sqrt sMax))
    (hsize : (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * Cd) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n → 1 ≤ (n : ℝ) → ∀ (s : ℝ), sMin ≤ s → s ≤ sMax →
      ENNReal.ofReal ((s ^ 2)⁻¹ * (Real.exp (-cB * Real.sqrt ((n : ℝ) / (6 * H))) *
        (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) *
        Real.exp (-a * Real.sqrt ((n : ℝ) / (6 * H))))) +
        ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
          Real.exp (-(aEx * (n : ℝ)))))) ≤
        ENNReal.ofReal (amplitude * coefficientRgMovingScale Cd cd β *
          Real.exp (-uvRate * Real.sqrt ((n : ℝ) * s))) := by
  rcases hrate with hrate | hspatial'
  · exact ⟨0, fun n _ hn s hsmin hsmax =>
      sampledUvError_le hH hn (hsMin.trans_le hsmin) hsMin hsmin hsmax hβ₀
        hBB hC hB hEx huvr hrate hspatial hsize⟩
  let q := (cd * Real.rpow β (2 / 5) / uvRate) / Real.sqrt sMin
  have hsqrt : 0 < Real.sqrt sMin := Real.sqrt_pos.2 hsMin
  have hq : 0 ≤ q := div_nonneg
    (div_nonneg (mul_nonneg hcd (Real.rpow_nonneg hβ₀ _)) huvr.le) hsqrt.le
  obtain ⟨N, hN⟩ := exists_nat_ge (q ^ 2)
  refine ⟨N, ?_⟩
  intro n hn hNreal s hsmin hsmax
  have hs : 0 < s := hsMin.trans_le hsmin
  have hscale : q ^ 2 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  have hroot := (Real.le_sqrt hq (by positivity : 0 ≤ (n : ℝ))).2 hscale
  have hdecay : cd * Real.rpow β (2 / 5) ≤ uvRate * Real.sqrt ((n : ℝ) * s) := by
    have hr := (div_le_iff₀ hsqrt).1 hroot
    have hr' := (div_le_iff₀ huvr).1 hr
    rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
    calc
      _ ≤ uvRate * (Real.sqrt (n : ℝ) * Real.sqrt sMin) := hr'.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsmin)
        (Real.sqrt_nonneg _)) huvr.le
  refine (sampledUvError_le (cd := 0) hH hNreal hs hsMin hsmin hsmax hβ₀
    hBB hC hB hEx (mul_pos (by norm_num) huvr)
    (le_min hbB (le_min hc hb)) hspatial' hsize).trans ?_
  apply ENNReal.ofReal_le_ofReal
  dsimp only [coefficientRgMovingScale]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  let x := Real.sqrt ((n : ℝ) * s)
  let t := -cd * Real.rpow β (2 / 5)
  change amplitude * Cd * Real.exp (-(2 * uvRate) * x) ≤
    amplitude * (Cd * Real.exp t) * Real.exp (-uvRate * x)
  calc
    _ ≤ amplitude * Cd * Real.exp (t + -uvRate * x) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hAmp hCd.le)
      apply Real.exp_le_exp.mpr
      dsimp only [x, t]
      linarith only [hdecay]
    _ = _ := by rw [Real.exp_add]; ring

set_option backward.isDefEq.respectTransparency false in
/-- Apply both first-step trims and the signed ultraviolet comparison
to the member's exact compensated input. The scalar is the planar vacuum
at that input. The error is written in the units of the sampled restart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). With twice the required
spatial rate available, the size cutoff at each temperature absorbs
the comparison's temperature dependence. -/
theorem lastMode_sampledUltravioletReadout_of_matchedEndpoint
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (activity : {x : ℝ // 0 < x})
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : activity.val * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : activity.val * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * activity.val) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (aTrim : {x : ℝ // 0 < x}) (rate : ℝ) (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < rate ∧
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (Cflow Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cflow →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = Cflow.κ →
      ∀ (ε : ConditionalRGDegreeParameter), Cflow.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ sMin sMax ηTrim : ℝ, 0 < sMin → sMax ≤ 1 → 0 < ηTrim → MP.cd < rate →
      4 / ε.val * Real.sqrt sMax ≤ MP.c.val →
      2 * Cflow.κ * Real.sqrt sMax + ηTrim ≤ aTrim.val →
      ∀ (uvRate amplitude Cuv : ℝ),
        0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
        (MP.cd ≤ min bB (min c b) ∨
          2 * uvRate ≤ min (min cB a / Real.sqrt (6 * A.shapeConstant * sMax))
            ((2 * η * min A.cstar (18 * A.shapeConstant)⁻¹) / Real.sqrt sMax)) →
        uvRate ≤ min (min cB a / Real.sqrt (6 * A.shapeConstant * sMax))
          ((2 * η * min A.cstar (18 * A.shapeConstant)⁻¹) / Real.sqrt sMax) →
        (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * MP.Cd →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    let out := torusFirstStepImageSiteEquiv T
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y MP.c.val out →
    ∀ {E : DressedDispersionSourceExactZeroFamily}
      (M : LastModeSampledNormalizationMember E),
    let P := M.chart
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    s = setup.s0.val → sMin ≤ s → s ≤ sMax →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) MP.a MP.c ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      MP.a MP.c MP.r p₀ hsep hK).toJetKernel
    M.interaction = coefficientRgCompensatedInitialInteraction bulk s setup.y →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    2 * Cflow.ρ * Real.sqrt s ≤ MP.c.val →
    (Cflow.κ / 2) * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ‖grassmannScalarPart (torusFirstStepSiteCount T) (∑' j, log j) -
      (rgTorusVolume T : ℂ) * M.ultravioletScalar‖ ≤ Cuv * δ →
    LastModeSampledUltravioletReadout hT β ξ S cut M MP Cflow Cvac uvRate amplitude Cuv := by
  obtain ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, huv⟩ :=
    lastMode_sampledUltravioletAndTrims_uniform_atActivity A hexistence hparity K family
      cutOf C₁ activity hcut p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hRegularCost hPlanarCost
  refine ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
  intro MP hActivity
  subst activity
  intro Cflow Cvac hcalc hcalcVac hκ ε hρε hρvac sMin sMax ηTrim hsMin hsMax hηTrim
    hRate hDegree hMargin uvRate amplitude Cuv huvr hAmp _ hcd hspatial hsize
  have hβ₀ : ∀ᶠ β : ℝ in atTop, 0 ≤ β := eventually_ge_atTop 0
  filter_upwards [huv MP rfl Cflow Cvac hcalc hcalcVac hκ ε hρε hρvac sMin sMax ηTrim
    hsMin hsMax hηTrim hRate hDegree hMargin, hβ₀] with β huv hβ₀
  intro hβ
  obtain ⟨N, huv⟩ := huv hβ
  have hEx : 0 ≤ 2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) hη.le)
      (le_min A.cstar_pos.le (inv_nonneg.mpr (mul_nonneg (by norm_num) A.shapeConstant_pos.le)))
  obtain ⟨Nnative, hNnative⟩ := lastMode_sampledUvError_nativeCutoff A.shapeConstant_pos
    hsMin hβ₀ MP.Cd_pos MP.cd_pos.le hAmp hBB hC hB hbB.le hc.le hb.le hEx huvr hcd hspatial hsize
  refine ⟨max N Nnative, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut y hy₀ hy₁ hy₂ S z hF hmu hcov hscale hext out log hsum
    htuple E M P setup p₀ s hOuter hsmin hsmax hCenter hCoord hChi L packing hsep hK bulk hV
    δ hρReserve hκReserve hScalar
  obtain ⟨_, hVfull, hTrim, hTrimVac, hSeed⟩ :=
    huv ξ hξ Q T hT ((le_max_left _ _).trans hN) w D hw y hy₀ hy₁ hy₂ S z hF hmu hcov hscale hext out hsum htuple
      P hOuter hsmin hsmax hCenter hCoord hChi L packing hsep hK M.interaction hV hρReserve hκReserve
  have hs : 0 < s := div_pos P.shell.dStar.property (by positivity)
  let κ := Cflow.κ / 2
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist p₀ θ
  let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
    (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
      else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
  have hVfin : M.interaction.FiniteAt κ Cflow.ρ s :=
    (M.interaction.normAt_le_of_spatialWeight_le hs.le (half_le_self Cflow.κ_pos.le)).trans_lt hVfull
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (p₀ ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hphase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (x : Γ) :
      ‖phase n α i x‖ = 1 := by
    dsimp only [phase, AddChar.compAddMonoidHom_apply]
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let hρ : 0 < Cflow.ρ := zero_lt_one.trans_le Cflow.rho_ge_one
  let U := witnessGridChartAlternating Γ τ hτ κ Cflow.ρ s hρ hs
    (S.ultravioletSignedSameGridChart β ξ hT cut MP.c.val out p₀ κ Cflow.ρ s hρ hs +
      lastMode_compensatingChart Γ τ κ Cflow.ρ s setup)
  obtain ⟨hBalanced, hIdentity, hError⟩ := hSeed hVfin hτ hphase grid
  refine ⟨hTrim, hTrimVac, hphase, hVfin, U, hsum, hScalar, ?_, hBalanced, hIdentity⟩
  have hδ : 0 ≤ δ := mul_nonneg MP.Cd_pos.le (Real.exp_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hAmp hδ) (Real.exp_nonneg _))).mp
  refine hError.trans ?_
  have hNreal : (1 : ℝ) ≤ (T.scale : ℝ) := by
    simpa only [Nat.cast_one] using
      (Nat.cast_le.mpr (Nat.succ_le_of_lt T.scale.pos) : ((1 : ℕ) : ℝ) ≤ (T.scale : ℝ))
  exact hNnative T.scale ((le_max_right _ _).trans hN) hNreal s hsmin hsmax

end TiltedIsing.Impl.Transfer

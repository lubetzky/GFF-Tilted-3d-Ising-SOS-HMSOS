-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGuardedRgPorts
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceBulkGrowth
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalShellUniform
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelectedCalculus
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelectedOrdinary
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePrescribedMarkedNorm
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePrescribedSeed
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer
import Mathlib.Tactic

/-! # One-source reserves before the common sampled cutoff -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers Transfer
open scoped ENNReal

/-- The coefficient of the square-root cutoff in the marked-norm exponent. -/
@[expose] noncomputable def hmsosSampledOneSourceMarkedCoeff (row exterior P₀ : ℝ) : ℝ :=
  min (min (row / 4) (exterior / 4)) (min (1 / 4) (P₀ / 96))

/-- The coefficient of the square-root cutoff in the finite-torus line exponent. -/
@[expose] noncomputable def hmsosSampledOneSourceLineCoeff (row exterior P₀ : ℝ) : ℝ :=
  min (row / 2) (min (exterior / 3) (min (1 / 3) (P₀ / 96)))

/-- The receiving spatial weight available from the compact geometry before a cutoff is fixed. -/
@[expose] noncomputable def hmsosSampledOneSourceSpatialCap (row exterior P₀ : ℝ) : ℝ :=
  min (hmsosSampledOneSourceMarkedCoeff row exterior P₀ / 2)
    (min (hmsosSampledOneSourceLineCoeff row exterior P₀ / 4) (exterior / 4))

/-- Positive compact row, exterior and pressure bounds give a positive source spatial cap. -/
theorem hmsosSampledOneSourceSpatialCap_pos {row exterior P₀ : ℝ}
    (hRow : 0 < row) (hExterior : 0 < exterior) (hP : 0 < P₀) :
    0 < hmsosSampledOneSourceSpatialCap row exterior P₀ := by
  unfold hmsosSampledOneSourceSpatialCap hmsosSampledOneSourceMarkedCoeff
    hmsosSampledOneSourceLineCoeff
  positivity

/-- The folded marked, rooted and exterior reserve has a positive lower
bound after division by the square-root cutoff. This bound is uniform
even when the exterior row provides only a lower bound on its exponent
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledOneSourceSpatialCap_le_scaledReserve_of_rows
    {row exterior P₀ s extExponent : ℝ} (hs : 0 < s)
    (hExt : exterior * Real.sqrt s ≤ extExponent) :
    let aMarked := Real.sqrt s * hmsosSampledOneSourceMarkedCoeff row exterior P₀
    let sLine := Real.sqrt s * hmsosSampledOneSourceLineCoeff row exterior P₀
    let bUV := sLine / 4
    let b := min (aMarked / 2) (min bUV (extExponent / 4))
    hmsosSampledOneSourceSpatialCap row exterior P₀ ≤ b / Real.sqrt s := by
  dsimp only
  have hRoot := Real.sqrt_pos.2 hs
  apply (le_div_iff₀ hRoot).2
  unfold hmsosSampledOneSourceSpatialCap
  rw [min_mul_of_nonneg _ _ hRoot.le, min_mul_of_nonneg _ _ hRoot.le]
  refine min_le_min (le_of_eq (by ring)) (min_le_min (le_of_eq (by ring)) ?_)
  calc
    exterior / 4 * Real.sqrt s = exterior * Real.sqrt s / 4 := by ring
    _ ≤ extExponent / 4 := div_le_div_of_nonneg_right hExt (by norm_num)

set_option backward.isDefEq.respectTransparency false in
/-- Preflight the receiving calculus and its centered one-source row.
The geometry and degree reserves and the UV rate precede the first step.
The endpoint trim, shell rows and centered seed are then available at
every guarded member of the chosen moving class
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourcePreflight_of_compactGeometry
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (slopes : Set (ℝ × ℝ)) (hSlopes : CompactPositiveSlopes slopes)
    (W : CoefficientRgCompactLiquidWeightSet)
    (support κEndpoint κUV row exterior P₀ : ℝ) (hSupport : 0 < support)
    (hEndpoint : 0 < κEndpoint) (hUV : 0 < κUV)
    (hRow : 0 < row) (hExterior : 0 < exterior) (hP : 0 < P₀) :
    ∃ (C : JetFlowConstants) (ρ₀ sCap rate : ℝ),
      0 < ρ₀ ∧ ρ₀ ≤ C.ρ ∧ 0 < sCap ∧ 0 < rate ∧
      Real.sqrt 2 * C.κ ≤ κEndpoint ∧
      C.κ ≤ min κUV (hmsosSampledOneSourceSpatialCap row exterior P₀) ∧
    ∀ (s : {x : ℝ // 0 < x}) {Cf : FirstStepFamilyConstants}
      (F : W.weights → DressedDispersionSourceFastFamily)
      (K : ∀ i : W.weights, FirstStepFamilyData
        (DressedSourceParameter (F i).s₀.val (F i).bStar) Cf),
    s.val ≤ 1 →
    (∀ i, (F i).s₀ = s) →
    (∀ i, (K i).weights = i.val) →
    (∀ i : W.weights, (F i).source.chart = kasteleynFamilyChart i.val) →
    (∀ i, firstStepFamilyMovingSupportConstant (F i).source ≤ support) →
    (∀ i, 2 * Cf.scale < firstIntegrationBoundaryScale (K i).weights) →
    (∀ i, P₀ ≤ freeDimerPressure (K i).weights) →
    row * Real.sqrt s.val ≤ Cf.rowExponent →
    exterior * Real.sqrt s.val ≤ Cf.externalExponent →
    firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * max 1 C.ρ) *
      Real.sqrt Cf.scale ≤ P₀ / 32 →
    ∀ (MP : CoefficientRgMatchedFlowParameters),
    MP.s₀ = s → MP.s₀.val ≤ sCap → κEndpoint ≤ MP.κ →
    Real.sqrt 2 * C.ρ ≤ MP.ε⁻¹ → MP.cd ≤ rate →
    ∃ Kflow Cflow rflow : ℝ, Kflow = MP.C ∧
      ∀ᶠ β : ℝ in atTop, let S := (FH slopes hSlopes).slice β
      ∀ (hβ : β ∈ S.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ S.parameterRange)
        (Q : RGCoefficientSplitCertificate S β hβ ξ hξ)
        (i : W.weights) (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2 * Cf.scale) k) →
      ∀ (ℓ : ℕ+) (P : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
        S2PhysicalChart (F i) q D → O.IsMatchedFlowMember MP S β hβ ξ hξ (K i).weights →
        let kernel := movingFirstStepBulkKernel Q (K i) ℓ P sites q
        ∀ e : CoefficientRgEdge, ∃ blocks state free, CoefficientRgPhysicalSourceFlowInputsAt D O
          (F := {e}) (coefficientRgFirstStepSourceField kernel D.shell.p)
          (fun _ => 1) C.κ C.ρ Kflow Cflow rflow blocks state free := by
  obtain ⟨J, M, etaShell, sShell, hJ, hM, hEtaShell, hSShell, shell⟩ :=
    hmsosSampledPhysicalCenteredShell_uniform_of_supportBound support hSupport
  let L := max 1 (4 * J)
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨κ₀, hκ₀, growth⟩ :=
    hmsosSampledOneSourceBulkGrowth_slice_uniform_degree_before_endpointBound hM.le hJ.le hL
  obtain ⟨cInit, κTrim, _, hκTrim, trim⟩ := Transfer.lastMode_sampledMatchedInitialTrims_of_endpointReserves
  obtain ⟨κCalc, hκCalc, chooseCalculus⟩ :=
    @hmsosSampledOneSourceCalculus_of_trimCost_and_degreeFloor
      Transfer.lastMode_commonF54SamplingKernel cInit
  have hRoot : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let spatialCap := min κUV (hmsosSampledOneSourceSpatialCap row exterior P₀)
  have hSpatialCap : 0 < spatialCap :=
    lt_min hUV (hmsosSampledOneSourceSpatialCap_pos hRow hExterior hP)
  let κCap := min (min κ₀ spatialCap) (min κTrim (min κCalc (κEndpoint / Real.sqrt 2)))
  have hκCap : 0 < κCap :=
    lt_min (lt_min hκ₀ hSpatialCap) (lt_min hκTrim (lt_min hκCalc (div_pos hEndpoint hRoot)))
  obtain ⟨κ, c₁, cΓ, Cmem, hκ, hκLe, hc₁, hcΓ, _, hShell⟩ := shell κCap hκCap
  have hSpatial := hκLe.trans (min_le_left _ _)
  obtain ⟨ρ₀, hρ₀, growth⟩ := growth hκ (hSpatial.trans (min_le_left _ _))
    (c₁ := c₁) (Cmem := Cmem) hcΓ
  have hκRest := hκLe.trans (min_le_right _ _)
  have hκInit : κ ≤ κTrim := hκRest.trans (min_le_left _ _)
  have hκEnd : Real.sqrt 2 * κ ≤ κEndpoint := by
    rw [mul_comm, ← le_div_iff₀ hRoot]
    exact hκRest.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hCκ, hC₁, hCΓ, hCInit, hCρ, hCalc⟩ :=
    chooseCalculus ⟨κ, hκ⟩ (hκRest.trans ((min_le_right _ _).trans (min_le_left _ _))) c₁ cΓ ρ₀ hc₁ hcΓ
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  let sCap := min sShell ((1 / (4 * C.ρ)) ^ 2)
  obtain ⟨rate, hRate, prepareSeed⟩ :=
    hmsosSampledOneSourceInitialAt_uniform_of_prescribedExponent slopes hSlopes hexistence hparity P₀ hP
  refine ⟨C, ρ₀, sCap, rate, hρ₀, hCρ, lt_min hSShell (by positivity), hRate,
    hCκ.symm ▸ hκEnd, hCκ.symm ▸ hSpatial.trans (min_le_right _ _), ?_⟩
  intro s Cf F K hsOne hFScale hWeight hChart hSupp hBoundary hPressure hRowAt hExtAt hCost
  have hRootS : 0 < Real.sqrt s.val := Real.sqrt_pos.2 s.property
  have hRootOne : Real.sqrt s.val ≤ 1 := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).2 (by simpa using hsOne)
  let a₀ := min row exterior * Real.sqrt s.val
  have ha₀ : 0 < a₀ := mul_pos (lt_min hRow hExterior) hRootS
  let E := firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * max 1 C.ρ)
  have hCostOne :
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * 1) ≤ E :=
    firstStepFamilyExternalCostConstant_mono Cf
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  have hInputs : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => Cf)
      (fun i => freeDimerPressure (K i).weights) 1 P₀ Cf.scale Cf.ordinaryMass E
      a₀ Cf.externalMass Cf.rowMass :=
    ⟨⟨by positivity, hP, Cf.scale_pos, hCost, hPressure, fun _ => rfl, fun _ => le_rfl,
      fun _ => hCostOne⟩, zero_le_one, ha₀,
      fun _ => (mul_le_mul_of_nonneg_right (min_le_left _ _) hRootS.le).trans hRowAt,
      fun _ => (mul_le_mul_of_nonneg_right (min_le_right _ _) hRootS.le).trans hExtAt,
      fun _ => le_rfl, fun _ => le_rfl⟩
  have hExtFactor : 1 ≤ 3 * Real.exp Cf.externalExponent := by
    linarith [Real.one_le_exp Cf.externalExponent_pos.le]
  have hMargin : 2 * C.ρ * Real.exp 1 * Cf.externalMass * Real.sqrt Cf.scale ≤ P₀ / 32 := by
    refine le_trans ?_ hCost
    unfold firstStepFamilyExternalCostConstant
    rw [show 2 * C.ρ * Real.exp 1 = 2 * Real.exp 1 * C.ρ by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hExtFactor Cf.externalMass_pos.le
    · exact Cf.externalMass_pos.le
    · positivity
  let aCoeff := hmsosSampledOneSourceMarkedCoeff row exterior P₀
  let sCoeff := hmsosSampledOneSourceLineCoeff row exterior P₀
  have haCoeff : 0 < aCoeff := by dsimp [aCoeff, hmsosSampledOneSourceMarkedCoeff]; positivity
  have hsCoeff : 0 < sCoeff := by dsimp [sCoeff, hmsosSampledOneSourceLineCoeff]; positivity
  let aMarked : {x : ℝ // 0 < x} := ⟨Real.sqrt s.val * aCoeff, mul_pos hRootS haCoeff⟩
  let sLine := Real.sqrt s.val * sCoeff
  have haEdge : 4 * aMarked.val ≤ a₀ := by
    have hCoeff : 4 * aCoeff ≤ min row exterior := by
      have hr : aCoeff ≤ row / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have he : aCoeff ≤ exterior / 4 := (min_le_left _ _).trans (min_le_right _ _)
      exact le_min (by linarith) (by linarith)
    calc
      _ = (4 * aCoeff) * Real.sqrt s.val := by dsimp [aMarked]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff hRootS.le
  have haLe : aMarked.val ≤ aCoeff := mul_le_of_le_one_left haCoeff.le hRootOne
  have haOne : 4 * aMarked.val ≤ 1 := by
    have h : aCoeff ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have haPressure : 24 * aMarked.val ≤ P₀ / 4 := by
    have h : aCoeff ≤ P₀ / 96 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hsLine : 0 < sLine := mul_pos hRootS hsCoeff
  have hsLineRow : 2 * sLine ≤ Cf.rowExponent := by
    have h : sCoeff ≤ row / 2 := min_le_left _ _
    calc
      _ = (2 * sCoeff) * Real.sqrt s.val := by dsimp [sLine]; ring
      _ ≤ row * Real.sqrt s.val := mul_le_mul_of_nonneg_right (by linarith) hRootS.le
      _ ≤ _ := hRowAt
  have hsLineExt : 3 * sLine ≤ Cf.externalExponent := by
    have h : sCoeff ≤ exterior / 3 := (min_le_right _ _).trans (min_le_left _ _)
    calc
      _ = (3 * sCoeff) * Real.sqrt s.val := by dsimp [sLine]; ring
      _ ≤ exterior * Real.sqrt s.val := mul_le_mul_of_nonneg_right (by linarith) hRootS.le
      _ ≤ _ := hExtAt
  have hsLineLe : sLine ≤ sCoeff := mul_le_of_le_one_left hsCoeff.le hRootOne
  have hsLineOne : 3 * sLine ≤ 1 := by
    have h : sCoeff ≤ 1 / 3 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hsLinePressure : 6 * sLine ≤ P₀ / 16 := by
    have h : sCoeff ≤ P₀ / 96 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let family := FH slopes hSlopes
  obtain ⟨R, mass, hR, hMass, marked⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_uniform_of_prescribedExponent
      hexistence hparity K family hInputs aMarked haEdge haOne haPressure
  have seed := prepareSeed W F K hWeight hBoundary (by positivity : 0 < 2 * C.ρ) hMargin
    hInputs sLine hsLine hsLineRow hsLineExt hsLineOne hsLinePressure
  let bMarked : {x : ℝ // 0 < x} := ⟨aMarked.val / 2, half_pos aMarked.property⟩
  let bUV := sLine / 4
  let b := min bMarked.val (min bUV (Cf.externalExponent / 4))
  intro MP hMPs hsCap hκMP hρMP hRateMP
  have hSpace : C.κ * Real.sqrt MP.s₀.val ≤ b := by
    rw [hMPs]
    apply (le_div_iff₀ hRootS).1
    have hCap : C.κ ≤ hmsosSampledOneSourceSpatialCap row exterior P₀ := by
      rw [hCκ]
      exact (hSpatial.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact hCap.trans (hmsosSampledOneSourceSpatialCap_le_scaledReserve_of_rows s.property hExtAt)
  obtain ⟨A, hA, ordinary⟩ :=
    hmsosSampledOneSourceOrdinaryBudget_eventually_of_selectedTrim MP C hCalc
  obtain ⟨Cseed, _, seed⟩ := seed MP hRateMP C.κ C.ρ C.κ_pos.le hρ.le le_rfl
  obtain ⟨Kflow, Cflow, rflow, hKflow, flow⟩ :=
    growth C.ρ hCρ hA.le hexistence hparity K family MP hInputs
      Cseed aMarked bMarked ⟨1, one_pos⟩ R hR (aMarked.val / 2) (half_pos aMarked.property)
      (by change aMarked.val / 2 + aMarked.val / 2 ≤ aMarked.val; linarith)
  let d (β : ℝ) := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
  have hd : Tendsto d atTop (nhds 0) :=
    firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hd₂ : Tendsto (fun β => MP.C * (d β) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hd.pow 2).const_mul MP.C
  have hSmall := hd₂.eventually_le_const hEtaShell
  refine ⟨Kflow, Cflow, rflow, hKflow, ?_⟩
  filter_upwards [flow, marked, seed, ordinary, hSmall] with β hFlow hMarked hSeed hOrdinary hSmall
  intro S hβ ξ hξ Q i q hFast hMu hProfile ℓ P sites D O hPhys hMember kernel
  have hDScale : D.shell.dStar = MP.s₀ := hPhys.1.trans ((hFScale i).trans hMPs.symm)
  have hZeroScale : infraredScale D.shell 0 = MP.s₀.val := by simp [infraredScale, hDScale]
  have hSpace' : C.κ * Real.sqrt (infraredScale D.shell 0) ≤ b := hZeroScale.symm ▸ hSpace
  have hKernelNorm : firstBulkSourceMarkedNorm kernel aMarked ⟨1, one_pos⟩ R < ⊤ :=
    (hMarked hβ ξ hξ Q i q ℓ P sites).trans_lt hMass
  have hEq : O.dBeta = d β := by
    obtain ⟨hBeta, _, hCd, hcd, _⟩ := hMember
    rw [O.dBeta_eq, hBeta, hCd, hcd]
  have hCausal : O.FlowIsCausal := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hCausal, _⟩ := hMember
    exact hCausal
  obtain ⟨hDJ, hDM, hCut, hShell⟩ :=
    hShell i.val (F i) (hChart i) (hSupp i) (by rw [hFScale i, ← hMPs]; exact hsCap.trans (min_le_left _ _))
      q D hPhys
  have hShell := hShell O hCausal hMember.hasCausalNormalization (by rwa [hEq])
  have hOrdShell (j : ℕ) : SourceRGShellBounds D j C.κ C.c₁ C.cΓ (O.normalizedShells j) := by
    simpa only [hCκ, hC₁, hCΓ] using (hShell j).2.1
  have hκTrim' : C.κ ≤ κTrim := by simpa only [hCκ] using hκInit
  have hκEnd' : Real.sqrt 2 * C.κ ≤ MP.κ := by simpa only [hCκ] using hκEnd.trans hκMP
  have hTrim := (trim MP O sites MP.Cd MP.cd C.κ C.ρ C.ρ hMember
    (S.beta_positive β hβ).le C.κ_pos hκTrim' hρ le_rfl hκEnd' hρMP).2.1
  have hRateEq : coefficientRgMovingScale (max MP.Cd MP.Cd) (min MP.cd MP.cd) β = O.dBeta := by
    rw [max_self, min_self, hEq]
    simp only [d, coefficientRgMovingScale, neg_mul]
  rw [hRateEq] at hTrim
  have hOrd := hOrdinary O hMember hOrdShell (hTrim.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCInit (by norm_num)) O.dBeta_pos.le)))
  have hSeed := hSeed hβ i ξ hξ Q q hFast hMu hProfile ℓ P sites D O hMember
    ((infraredScale_le_dStar D.shell 0).trans hCut) (hSpace'.trans (min_le_right _ _))
  have hDegree : 2 * C.ρ * Real.sqrt (infraredScale D.shell 0) < 1 := by
    have hsqrt : Real.sqrt MP.s₀.val ≤ 1 / (4 * C.ρ) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, hsCap.trans (min_le_right _ _)⟩)
    rw [hZeroScale]
    refine (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans_lt ?_
    have hHalf : 2 * C.ρ * (1 / (4 * C.ρ)) = 1 / 2 := by
      rw [← mul_div_assoc, div_eq_iff (mul_ne_zero (by norm_num) hρ.ne')]
      ring
    rw [hHalf]
    norm_num
  have inputs : HmsosSampledOneSourceBulkGrowthInputsAt D O kernel
      C.κ C.ρ Cseed M J L c₁ cΓ Cmem A aMarked bMarked ⟨1, one_pos⟩ R := by
    refine ⟨hDM, hDJ, hCut, hSpace'.trans (min_le_left _ _), hDegree, hKernelNorm, ?_, ?_, hSeed⟩
    · intro j
      rw [hCκ]
      obtain ⟨hSampling, hOrd, ⟨sh⟩⟩ := hShell j
      exact ⟨hSampling, hOrd,
        ⟨{ sh with inverse_bound := sh.inverse_bound.trans (le_max_right _ _) }⟩⟩
    · simpa only [hCκ] using hOrd
  have inputs' : HmsosSampledOneSourceBulkGrowthInputsAt D O kernel
      κ C.ρ Cseed M J L c₁ cΓ Cmem A aMarked bMarked ⟨1, one_pos⟩ R := by
    simpa only [hCκ] using inputs
  simpa only [hCκ] using hFlow hβ ξ hξ Q i q ℓ P sites D O hMember inputs'

end TiltedIsing.Impl.RG

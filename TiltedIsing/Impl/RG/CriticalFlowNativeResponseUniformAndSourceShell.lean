-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticUniformAndSourceShell
public import TiltedIsing.Impl.RG.CriticalFlowNativeAnalyticUniform
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningResponseFromSeed
public import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CriticalFlowNativeResponseReserves
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceInitial
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceTranslation
import TiltedIsing.Impl.RG.CriticalFlowNativeUVResponse
import Mathlib.Tactic

/-! # A common analytic response on capped native trajectories -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Transfer Weak51
open scoped NNReal ENNReal

/-- The outer and running source budgets give a common source response
on one scale. The radii and constants precede temperature,
the trajectory and the source labels. The UV and all regular shell
terms are the native functions, and their sum agrees with the native
source limit on the response ball (§5.5.1 [`sec:bulk-sources`]; Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalPacketFive_nativeResponse_of_outer_and_sampledCapsAndSourceShell
    (s : {v : ℝ // 0 < v}) (hs : s.val ≤ 1) (c : {v : ℝ // 0 < v})
    (σ : ℝ≥0) (hσ : 0 < σ) (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    {κ ρ Ci Cg Cp CUi CUg CUp x₀ u : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hCi : 0 < Ci) (hCg : 0 < Cg) (hCp : 0 < Cp)
    (hCUi : 0 < CUi) (hCUg : 0 < CUg) (hCUp : 0 < CUp) (hx₀ : 0 < x₀) (hu : 0 ≤ u)
    (hOrdinarySmall : (Ci / Cg) * u ≤ 1 / 32)
    (hTau : Real.sqrt Cg / ρ ≤ 1 / 128)
    (hUTau : Real.sqrt CUg / ρ ≤ 1 / 128)
    (hUOrdinary : max (CUp / CUg) (CUi / CUg) * x₀ ≤ 1 / 4)
    (hUFermion : 16 * Real.sqrt (CUg * s.val) / min 1 c.val ≤ 1 / 2)
    (hFermion : 2 * ρ * Real.sqrt s.val / min 1 c.val < 1) :
    ∃ Cr > 0, ∃ R : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < R E) ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      T.scale = s → T.fieldWeight = c →
      2 * κ * Real.sqrt s.val ≤ T.spatialWeight.val →
      firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ Bmax →
      T.outerInput.normAt (2 * κ) ρ (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal (x₀ / 2) →
      (∀ (b : Bool),
        let κ' := if b then 2 * κ else κ
        let so := infraredScale T.outer.shell 0
        let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
        Nonempty (JetKernelTreeShellControl g κ' so CUi CUg) ∧
        ∀ l m : JetLeg × Pt, ‖g.value l m‖ * jetKernelOneStepLineWeight κ' so (l.2 - m.2) ≤
          CUp * so ^ (1 + (l.1.2.order + m.1.2.order))) →
      (∀ (b : Bool) j,
        let κ' := if b then 2 * κ else κ
        let sn := infraredScale T.native.shell j
        let g := sourceRGPairing T.native T.shells j
        Nonempty (JetKernelTreeShellControl g κ' sn Ci Cg) ∧
        ∀ l m : JetLeg × Pt, ‖g.value l m‖ * jetKernelOneStepLineWeight κ' sn (l.2 - m.2) ≤
          Cp * sn ^ (1 + (l.1.2.order + m.1.2.order))) →
      (∀ j, ‖T.prescription.normalization j - 1‖ ≤ 1 / 96) →
      (∀ j, (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt
        (2 * κ) ρ (infraredScale T.native.shell j) ≤ ENNReal.ofReal u) →
      ∃ B : HmsosCanonicalAnalyticBulkResponse, B.C = Cr ∧ B.s₀ = s.val / 2 ∧
        (∀ E, (B.sourceFunctional E).radius = R E) ∧
        (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
        (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
        (∀ E (A : CoefficientRgFiniteSource E), ‖A‖ < R E →
          (B.sourceFunctional E).limit A = T.sourceLimit A) ∧
        T.SourceShellSummabilityByEdgeSet := by
  let sn := s.val / 2
  let lam := max (CUp / CUg) (CUi / CUg)
  let reserve := 2 * ρ * Real.sqrt s.val / min 1 c.val
  have hsn : 0 < sn := half_pos s.property
  have hsn₁ : sn ≤ 1 := by dsimp only [sn]; linarith only [hs]
  have hc : 0 < min 1 c.val := lt_min one_pos c.property
  have hReserve₀ : 0 ≤ reserve := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hρ.le) (Real.sqrt_nonneg _)) hc.le
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity
  have hσ' : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hRatioU : CUi / CUg ≤ lam := le_max_right _ _
  have hτU : 0 ≤ Real.sqrt CUg / ρ := by positivity
  have hUnity : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) := by
    have hh : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    exact (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr (by nlinarith only [hh])
  obtain ⟨A, L, hA, hL, hSeed⟩ :=
    Packet8NativeTrajectoryAt.sourceField_initialTaylor_of_outerCaps s.property hReserve₀ hFermion
      hx₀ hlam hτU hUOrdinary Bmax hBmax c σ hσ
  let θ := Cp / Ci
  let a := Ci / Cg
  let B₀ := 1 / (32 * (a * θ * sn + 1))
  have hB₀ : 0 < B₀ := by dsimp only [B₀, a, θ]; positivity
  have hMass : a / 2 * (u + θ * sn * B₀) ≤ 1 / 32 := by
    have hDen : 0 < a * θ * sn + 1 := by dsimp only [a, θ]; positivity
    have h : (a * θ * sn + 1) * B₀ = 1 / 32 := by
      dsimp only [B₀]
      field_simp [hDen.ne']
    dsimp only [a] at h ⊢
    nlinarith only [h, hOrdinarySmall, hB₀.le]
  let D := (4 * Bmax.toReal / sn) * (reserve ^ 2 / (1 - reserve))
  have hD : 0 ≤ D := mul_nonneg (div_nonneg (by positivity) hsn.le)
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hFermion.le))
  obtain ⟨r, hr, hrσ, hrL, hGeo, hAux⟩ :=
    packetFive_sourceDisc_of_geometricBudgets hA hL hσ' hB₀ hD
  let seedRadius (E : Finset CoefficientRgEdge) : ℝ≥0 :=
    ⟨min (1 / (2 * L * ((E.card : ℝ) + 1))) (r / ((E.card : ℝ) + 1)), by positivity⟩
  have hSeedPos (E) : 0 < seedRadius E := by
    change (0 : ℝ) < min (1 / (2 * L * ((E.card : ℝ) + 1))) (r / ((E.card : ℝ) + 1))
    exact lt_min (by positivity) (by positivity)
  have hPack (E) : (E.card : ℝ) * (seedRadius E : ℝ) ≤ r := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (E.card : ℝ) + 1)]
    nlinarith only [hr.le]
  let t := min 1 ((x₀ - x₀ / 2) / (1 + 4 * Bmax.toReal))
  let Cuv := max 1 (x₀ / (1 / 2)) * (2 * (t * (σ : ℝ))⁻¹)
  let CU := max 1 Bmax.toReal * (σ : ℝ)⁻¹ + Cuv
  let rU (E : Finset CoefficientRgEdge) := min (σ : ℝ) (1 / (2 * Cuv * ((E.card : ℝ) + 1)))
  have ht : 0 < t := lt_min one_pos
    (div_pos (by linarith only [hx₀]) (by positivity))
  have hCUv : 0 < Cuv := by unfold Cuv; positivity
  have hCU : 0 < CU := by unfold CU; positivity
  have hrU (E) : 0 < rU E := by unfold rU; positivity
  let CS := 4 * max 1 (Cp / Cg) * max 1 (4 * (sn * B₀)) * r⁻¹
  let q := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let K := max (CS ^ 2) (max ((sn * B₀) * r⁻¹ ^ 2)
    (θ * (a / 2 / (1 - a / 2 * u)) / 2 * ((sn * B₀) * r⁻¹) ^ 2))
  let CP := 8 * (K + K / q) + K
  let rS (E : Finset CoefficientRgEdge) :=
    min (seedRadius E : ℝ) (1 / (2 * CS * ((E.card : ℝ) + 1)))
  have hCS : 0 < CS := by dsimp only [CS]; positivity
  have hCP : 0 ≤ CP := by
    have hK : 0 ≤ K := (sq_nonneg _).trans (le_max_left _ _)
    dsimp only [CP, q]
    positivity
  have hrS (E) : 0 < rS E := lt_min (hSeedPos E) (by positivity)
  let rate := κ / Real.sqrt 2
  have hRate : 0 < rate := by dsimp only [rate]; positivity
  let CM := max (max CU CS) (Real.sqrt CP)
  have hCM : 0 < CM := hCU.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hPairCM : CP ≤ CM ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg CP) (le_max_right (max CU CS) (Real.sqrt CP)) 2
    rwa [Real.sq_sqrt hCP] at h
  let rM (E : Finset CoefficientRgEdge) := min (rU E) (rS E)
  have hrM E : 0 < rM E := lt_min (hrU E) (hrS E)
  obtain ⟨Cr, hCr, hResponse⟩ :=
    Packet8NativeTrajectoryAt.analyticResponse_uniform_of_nativeTaylorAndSourceShell hCM hRate rM hrM
  let R (E : Finset CoefficientRgEdge) := min (min (rU E) (rS E))
    (1 / (2 * max (max CU CS) (Real.sqrt CP) * ((E.card : ℝ) + 1)))
  have hR (E) : 0 < R E := by
    change 0 < min (rM E) (1 / (2 * CM * ((E.card : ℝ) + 1)))
    exact lt_min (hrM E) (by positivity)
  refine ⟨Cr, hCr, R, hR, ?_⟩
  intro F β x y hb hx w d T hScale hField hSpace hMarked hOuter hUG hG hζ hU
  have hSo : infraredScale T.outer.shell 0 = s.val := T.outerScale_zero_eq.trans (congrArg Subtype.val hScale)
  have hSn : infraredScale T.native.shell 0 = sn :=
    T.nativeScale_zero_eq.trans (congrArg (fun v : {v : ℝ // 0 < v} => v.val / 2) hScale)
  have hMark := hMarked.trans_lt hBmax
  have hκ₂ : κ ≤ 2 * κ := by linarith only [hκ]
  have hSpaceO : ∀ b : Bool, (if b then 2 * κ else κ) * Real.sqrt s.val ≤ T.spatialWeight.val := by
    intro b
    cases b
    · exact (mul_le_mul_of_nonneg_right hκ₂ (Real.sqrt_nonneg _)).trans hSpace
    · exact hSpace
  have hNormO : ∀ b : Bool, T.outerInput.normAt (if b then 2 * κ else κ) ρ
      (infraredScale T.outer.shell 0) ≤ ENNReal.ofReal (x₀ / 2) := by
    intro b
    cases b
    · exact (T.outerInput.normAt_le_of_spatialWeight_le (by rw [hSo]; exact s.property.le)
        hκ₂).trans hOuter
    · exact hOuter
  have hMarked' : firstBulkSourceMarkedNorm T.bulk T.spatialWeight c σ ≤ Bmax := hField ▸ hMarked
  have hSeeds (b : Bool) := hSeed T hρ (hUG b).1.some (hUG b).2
    (hSo.symm ▸ hSpaceO b) (hSo.symm ▸ hs)
    ((hNormO b).trans (ENNReal.ofReal_le_ofReal (by linarith only [hx₀]))) hMarked'
    (by linarith only [hUnity, hUTau]) (by linarith only [hUnity, hUTau])
    (by rw [hSo]) (by rw [hSo]) le_rfl hRatioU
  have hSeedAnalytic (E : Finset CoefficientRgEdge) n α z :
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
        (fun X : CoefficientRgFiniteSource E => T.sourceField X n α z) p 0 (seedRadius E) := by
    obtain ⟨p, hp⟩ := (hSeeds false).1 E n α z
    exact ⟨p, hp.mono (by exact_mod_cast hSeedPos E)
      (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩
  have hFieldNorm (j : ℕ) := packetFive_runningFieldReserve_of_nearUnit (hζ j)
    (div_nonneg (Real.sqrt_nonneg _) hρ.le) hTau
  have hAux' :
      (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / sn) *
        ((2 * ρ * Real.sqrt sn / min 1 c.val)^2 / (1 - 2 * ρ * Real.sqrt sn / min 1 c.val)) *
        ((r / (σ : ℝ)) / (1 - r / (σ : ℝ))) ≤ B₀ := by
    let v := 2 * ρ * Real.sqrt sn / min 1 c.val
    have hv : 0 ≤ v := div_nonneg (by positivity) hc.le
    have hvs : v ≤ reserve := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (half_le_self s.property.le)) (by positivity)) hc.le
    have hvr : v < 1 := hvs.trans_lt hFermion
    have hDiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hBmax.ne hMarked) (by norm_num : (0 : ℝ) ≤ 4))
      hsn.le
    have hQ : v ^ 2 / (1 - v) ≤ reserve ^ 2 / (1 - reserve) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hv hvs 2)
        (sub_pos.mpr hFermion) (sub_le_sub_left hvs _)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hDiv hQ (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hvr.le)) (by positivity))
      (div_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one hσ').mpr hrσ.le)))).trans hAux
  have hU' (b : Bool) (j : ℕ) :
      let κ' := if b then 2 * κ else κ
      let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      V.FiniteAt κ' ρ (infraredScale T.native.shell j) ∧
        (V.normAt κ' ρ (infraredScale T.native.shell j)).toReal ≤ u := by
    intro κ' V
    have hj : 0 ≤ infraredScale T.native.shell j :=
      div_nonneg T.native.shell.dStar.property.le (by positivity)
    have hk : κ' ≤ 2 * κ := by cases b; exact hκ₂; exact le_rfl
    have h := (V.normAt_le_of_spatialWeight_le (ρ := ρ) hj hk).trans (hU j)
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hu h⟩
  have hRho : 16 * Real.sqrt Cg ≤ ρ := by
    have h := (div_le_iff₀ hρ).mp hTau
    linarith only [h, hρ.le]
  have hRunSpace : κ * Real.sqrt sn ≤ T.spatialWeight.val :=
    (mul_le_mul hκ₂ (Real.sqrt_le_sqrt (half_le_self s.property.le))
      (Real.sqrt_nonneg _) (by positivity)).trans hSpace
  have hRunDegree : 2 * ρ * Real.sqrt sn / min 1 c.val < 1 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (half_le_self s.property.le)) (by positivity)) hc.le).trans_lt hFermion
  have hRunning := T.shellSource_allScales_of_geometricSeed_and_sampledCaps σ hσ hMark
    hκ hρ hCp hRho hA hL hr hrσ hrL seedRadius hSeedPos hPack hu hB₀.le
    (by norm_num : (0 : ℝ) ≤ 17 / 16) (by norm_num : (0 : ℝ) ≤ 9 / 8)
    packetFive_runningGrowthReserve.2 (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2)
    packetFive_runningGrowthReserve.1 hGeo
    (fun b j => (hG b j).1.some) (fun b j => (hG b j).2) hU'
    (hOrdinarySmall.trans (by norm_num)) (by rw [hSn]; exact hMass) hFieldNorm
    (hSn.symm ▸ hRunSpace) (hSn.symm ▸ hsn₁) (by rw [hSn, hField]; exact hRunDegree)
    (by rw [hSn, hField]; simpa only [hField] using hAux') hSeedAnalytic
    (fun b {m} hm E e => (hSeeds b).2 (Nat.pos_of_ne_zero hm) e)
  dsimp only at hRunning
  rw [hSn] at hRunning
  have hOuterFin : T.outerInput.FiniteAt κ ρ (infraredScale T.outer.shell 0) :=
    (hNormO false).trans_lt ENNReal.ofReal_lt_top
  have hOuterReal : (T.outerInput.normAt κ ρ (infraredScale T.outer.shell 0)).toReal ≤ x₀ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hNormO false)
  have hRhoU : 4 * Real.sqrt CUg ≤ ρ := by
    have h := (div_le_iff₀ hρ).mp hUTau
    linarith only [h, hρ.le]
  have hUVAnalytic := T.uvSource_hasPowerSeries_of_compensatedBudgets σ hσ Bmax hBmax hMarked
    hρ hκ.le hCUp.le hx₀ (half_lt_self hx₀) (by norm_num : (0 : ℝ) < 1 / 2)
    (hUG false).1.some (hUG false).2 (hSo.symm ▸ hSpaceO false) (hSo.symm ▸ hs)
    hOuterFin hOuterReal hRhoU (by rw [hSo, hField]; exact hUFermion) (by linarith only [hUOrdinary])
  have hUVBound := T.uvSource_tuple_le_of_compensatedBudgets σ hσ Bmax hBmax hMarked
    hρ hκ hCUp.le hx₀ (half_lt_self hx₀) (by norm_num : (0 : ℝ) < 1 / 2)
    (hUG false).1.some (hUG false).2 (hSo.symm ▸ hSpaceO false) (hSo.symm ▸ hs)
    hOuterFin hOuterReal hRhoU (by rw [hSo, hField]; exact hUFermion) (by linarith only [hUOrdinary])
  obtain ⟨B, hBC, hBs, hRad, hUV, hSh, hSummability⟩ := hResponse T
    (fun E => by
      obtain ⟨p, hp⟩ := hUVAnalytic E
      exact ⟨p, hp.mono (ENNReal.ofReal_pos.mpr (hrM E)) (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩)
    (fun j E => by
      obtain ⟨p, hp⟩ := hRunning.2.2.2.1 j E
      exact ⟨p, hp.mono (ENNReal.ofReal_pos.mpr (hrM E)) (ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩)
    (fun m e => (hUVBound m e).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hCU.le ((le_max_left _ _).trans (le_max_left _ _)) _) (Real.exp_nonneg _)))
    (fun j m e => (hRunning.2.2.2.2.1 j m e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCS.le ((le_max_right _ _).trans (le_max_left _ _)) _)
        (by positivity)) (Real.exp_nonneg _)))
    (fun j e => (hRunning.2.2.2.2.2 j e).trans (mul_le_mul_of_nonneg_right hPairCM (by positivity)))
    (fun m e a => T.sourceTupleReadouts_translate_of_markedNorm σ hσ hMark m e a)
  refine ⟨B, hBC, hBs.trans hSn, hRad, hUV, hSh, ?_, hSummability⟩
  intro E X hX
  rw [(B.sourceFunctional E).series_eq X ((hRad E).symm ▸ hX), hUV E]
  simp only [hSh, Packet8NativeTrajectoryAt.sourceLimit, coefficientRgSourceSeriesLimit]

end TiltedIsing.Impl.RG

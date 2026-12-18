-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionFiniteKineticBound
public import TiltedIsing.Impl.Reference.PositionOrdinaryFiniteVacuum
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import all TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # Finite-period kinetic tests from a receiving row budget -/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A single finite receiving budget gives the next vacuum guard and the
kinetic bound. The bound and period threshold precede the coupling. -/
theorem selectedPositionOrdinaryKineticTest_le_of_finiteReceivingRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ ρ : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∃ M ≥ 0, ∃ L₀ : ℝ, ∀ (g : ℂ) (L : ℝ), L₀ ≤ L → 0 < L →
      ‖g‖ < d → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      let mask := nativeReceivingLowModeProjection c L j
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X', read (mask X') = read X') →
        HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors 0 l) (labels.directions 0 l) (U 0 l))) (read (mask X))) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹ →
      ‖nativeKineticTestTwo c L (V (j+1) L)‖ ≤ M ∧ nativeReceivingVacuum D g L j ≠ 0 := by
  obtain ⟨θv, Γv, d, Lv, hθv, hΓv, hd, hVac⟩ :=
    selectedPositionOrdinaryVacuum_succ_of_finiteMass P
  obtain ⟨θk, Γk, _, κ₀, hθk, hΓk, _, hκ₀, hK⟩ :=
    selectedPositionOrdinaryKineticTest_le_of_finiteReceivingBudget P
  let θ := max θv θk
  let Γ := max Γv Γk
  have hθ : 0 < θ := hθv.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := hΓv.trans (le_max_left ..)
  refine ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, ?_⟩
  intro i j κ ρ D c T R hκ hcap hρ
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hs (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hρv := hs Γv (le_max_left ..)
  have hρk := hs Γk (le_max_right ..)
  have hsqrt : Real.sqrt (1/2 : ℝ) ≤ 3/4 := (Real.sqrt_le_iff).2 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsqrt hρpos.le
  have hGram : Γk ≤ (ρ/4)^2 := by
    nlinarith [Real.sq_sqrt (zero_le_one.trans hΓk), Real.sqrt_nonneg Γk]
  obtain ⟨M, hM, Lk, hKL⟩ := hK i j κ ρ ρ hκ hcap hρpos hρpos
    (by linarith [Real.sqrt_nonneg Γk]) (by linarith) hGram
  refine ⟨M, hM, max Lv Lk, ?_⟩
  intro g L hLarge hL hg hz _ _ _ I labels U Q V X a mask hDirs hRows hVacIn hSmall
  let B := nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0) (U 0)
  change ENNReal.ofReal θ * B ≤ (2 : ℝ≥0∞)⁻¹ at hSmall
  have hFin : B < ⊤ := by
    by_contra! h
    rw [show B = ⊤ from top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hSmall
  have hActivity (t : ℝ) (ht : t ≤ θ) :
      ENNReal.ofReal t * B ≤ (2 : ℝ≥0∞)⁻¹ :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hSmall
  obtain ⟨hUV, hLog, hNext⟩ := hVac i j g L ((le_max_left ..).trans hLarge)
    hL hg hz κ ρ hκ.le (by linarith [Real.sqrt_nonneg Γv]) labels U (hDirs 0) hRows hVacIn
    (hActivity θv (le_max_left ..))
  let Z := ordinaryOnly labels (U 0)
  have hR : 0 < R := by dsimp [R]; positivity
  have hSpatial : ∀ m l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun n => R • y n)
      ∂(Z m l).variation) < ⊤ := by
    intro m
    refine Fin.cases (lintegral_torusSteinerWeight_lt_top_of_familyMass (labels.degree 0)
      (T L) κ ρ R hρpos hR (labels.directions 0) (U 0) hFin) (fun k l => ?_) m
    simp [Z, ordinaryOnly]
  let (m : Fin 2) (l : I m) : IsFiniteMeasure (Z m l).variation :=
    ⟨by
      letI : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) :=
        ⟨.inl ⟨0, labels.positive m l⟩⟩
      rw [← lintegral_one]
      exact (lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le
        (R*T L) κ hκ.le _).trans_lt (hSpatial m l)⟩
  have hSum := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
    c L (T L) κ ρ R j hκ.le hρpos hR a (labels.colors 0) (labels.directions 0) (hDirs 0) (Z 0) hFin
  have hRead := hasSum_maskedCoord_of_maskedReads c L j
    (fun l : I 0 => nativeSuccessorPairedJetWord c L (T L) a
      (labels.colors 0 l) (labels.directions 0 l) (Z 0 l)) X hRows
  refine ⟨hKL g ((le_max_right ..).trans hLarge) hz labels hDirs Z hSpatial hUV hVacIn
    ?_ hLog hSum hRead, hNext j (Nat.lt_succ_self j)⟩
  simpa only [B, Z, ordinaryOnly, Fin.cases_zero, nativeJetFamilyMass, nativeJetMass, Fin.val_zero, Nat.add_zero,
    one_div] using
    hActivity θk (le_max_right ..)

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryFiniteVacuum
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.PositionOrdinaryShellStepReads
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import Mathlib.Tactic

/-! # The ordinary masked receiving step at a single finite period -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Incoming activity, finite outgoing mass and the scalar log propagate
the masked readout at the same period. -/
theorem selectedPositionOrdinaryRows_succ_of_finiteMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ d : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (L : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let X k := gmt20NativeShellInput Q c L (nativeStepRatio D g k) (V k L)
      let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖g‖ < d → ‖nativeStepRatio D g j‖ ≤ 1/2 → 0 < L → 1 ≤ T →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      ENNReal.ofReal θ * nativeJetFamilyMass (labels.degree 0) T κ ρ R R
        (labels.directions 0) (U 0) ≤ (2 : ℝ≥0∞)⁻¹ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 0) T κ ρ (R/2) (R/2) (new.directions 0) (rows 0) < ⊤ →
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) →
      (∀ k < j+1, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute (X j)) n)‖) →
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        let mask := nativeReceivingLowModeProjection c L j
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
          (labels.colors 0 l) (labels.directions 0 l) (U 0 l))) (read (mask (X j)))) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        let mask := nativeReceivingLowModeProjection c L (j+1)
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
          (new.colors 0 l) (new.directions 0 l) (rows 0 l))) (read (mask (X (j+1)))) := by
  obtain ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, hStep⟩ :=
    selectedPositionTorusOrdinaryShellRows_succ_maskedReads P
  refine ⟨θ, Γ, κ₀, d, hθ, hΓ, hκ₀, hd, ?_⟩
  intro i g j L D c T R Q V X a hg hz hL hSide κ ρ hκ hcap hρΓ _ _ _ I labels U
    hDirs hBudget new rows hOut hUV hVac hLog hRead read mask hmask
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let Y := ordinaryOnly labels (U 0)
  have hy : Y 0 = U 0 := rfl
  let mass := nativeJetFamilyMass (labels.degree 0) T κ ρ R R (labels.directions 0) (U 0)
  have hFin : mass < ⊤ := by
    by_contra! h
    change ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ at hBudget
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hBudget
    exact (not_le_of_gt (ENNReal.inv_lt_top.mpr (by norm_num))) hBudget
  let e (m : Fin 2) (l : I m) :=
    nativeJetMass T κ ρ R R (labels.directions m l)
      (((if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^ (labels.degree m l/2)) • Y m l)
  have he₀ : ∑' l, e 0 l = mass := by simp [e, mass, hy, nativeJetFamilyMass]
  have he : ∀ m, (∑' l, e m l) < ⊤ := by
    refine Fin.cases (he₀.symm ▸ hFin) (fun k => ?_)
    simp [e, Y, ordinaryOnly, Fin.succ_ne_zero, nativeJetMass]
  have hSmall : ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 := by
    rwa [he₀, one_div]
  have hSpatial : ∀ m l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y)
      ∂(Y m l).variation) < ⊤ := by
    refine Fin.cases (fun l => ?_) (fun k l => ?_)
    · rw [hy]
      have hf := (ENNReal.le_tsum l).trans_lt hFin
      exact ENNReal.lt_top_of_mul_ne_top_right hf.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · simp [Y, ordinaryOnly]
  have hEq := nativePositionShellRowsT_withContacts_zero_congr labels D g j L Y U hy
  have hSum := summable_maskedCoord_of_mass (labels.degree 0) (labels.positive 0)
    c L T κ ρ R j hκ.le hρ hR a (labels.colors 0) (labels.directions 0)
    (hDirs 0) (U 0) hFin
  have hRead₀ := hasSum_maskedCoord_of_maskedReads c L j
    (fun l => nativeSuccessorPairedJetWord c L T a (labels.colors 0 l) (labels.directions 0 l) (U 0 l))
    (X j) hRead
  have hReserve : ρ/2 + 4 * Real.sqrt Γ ≤ ρ := by linarith [Real.sqrt_nonneg Γ]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) 2
  have hOut' : nativeJetFamilyMass (new.degree 0) T κ ρ (R/2) (R/2)
      (new.directions 0) (nativePositionShellRowsT_withContacts labels D g j L Y 0) < ⊤ := by
    rw [hEq]
    exact hOut
  have h := hStep i g j hg hz hL κ hκ hcap labels Y (ρ/2) ρ (half_pos hρ) hρ (by linarith)
    hGram hReserve hDirs hSpatial he hSmall ρ hρ hOut' hSide hUV hVac hLog
    (by simpa only [hy] using hSum) (by simpa only [hy] using hRead₀) read hmask
  change HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
    (new.colors 0 l) (new.directions 0 l) (nativePositionShellRowsT_withContacts labels D g j L U 0 l))) _
  rw [← hEq]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1

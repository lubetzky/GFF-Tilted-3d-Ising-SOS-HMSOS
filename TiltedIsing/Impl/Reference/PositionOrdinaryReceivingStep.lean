-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.PositionOrdinaryShellStepReads
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import Mathlib.Tactic

/-! # Propagating the ordinary receiving readout after contact identification -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- The ordinary masked receiving identity propagates when the outgoing
ordinary mass is finite. The estimate uses the ordinary incoming activity
and the scalar logarithm of the actual receiving action. -/
theorem selectedPositionOrdinaryTrack_receivingRows_succ_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let R' := ((2 : ℝ)^(j+1))⁻¹
      let T (L : ℝ) := c/2*L
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      let X (k : ℕ) (L : ℝ) :=
        gmt20NativeShellInput Q c L (nativeStepRatio D g k) (V k L)
      let U := nativePositionTorusTrack base D g 0 u
      let labels (k : ℕ) := (nativePositionTrackLabels base k).2
      let row := nativePositionTorusTrackRow base D
      ‖g‖ < δ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ᶠ L : ℝ in atTop,
        nativeJetFamilyMassAt ((labels j).degree 0) (T L) κ ρ R R
          ((labels j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1 / (2 * θ)) ∧
        nativeJetFamilyMassAt ((labels (j+1)).degree 0) (T L) κ ρ R' R'
          ((labels (j+1)).directions 0) (U (j+1) L 0) < ⊤) →
      (∀ᶠ L : ℝ in atTop,
        (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
          packet7Gaussian g L N) ≠ 0) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute (X j L)) n)‖) ∧ ∀ k < j+1, nativeReceivingVacuum D g L k ≠ 0) →
      (∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ Z, read (nativeReceivingLowModeProjection c L j Z) = read Z) →
        HasSum (fun l => read (row j L hT 0 (U j L) l))
          (read (nativeReceivingLowModeProjection c L j (X j L)))) →
      ∀ᶠ L : ℝ in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ Z, read (nativeReceivingLowModeProjection c L (j+1) Z) = read Z) →
        HasSum (fun l => read (row (j+1) L hT 0 (U (j+1) L) l))
          (read (nativeReceivingLowModeProjection c L (j+1) (X (j+1) L))) := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, hStep⟩ :=
    selectedPositionTorusOrdinaryShellRows_succ_maskedReads P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g j base u D c R R' T Q V X U labels row hg hz hd κ ρ hκ hcap hρΓ hMass hLog hRows
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hR : 0 < R := by dsimp [R]; positivity
  have hNext : R' = R/2 := by dsimp [R', R]; rw [pow_succ, mul_inv_rev]; ring
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ T L := by
    filter_upwards [eventually_ge_atTop (1/(c/2))] with L hL
    exact ((div_le_iff₀ (packet7InitialRadius_half_pos D)).mp hL).trans_eq (mul_comm _ _)
  filter_upwards [hMass, hLog, hRows, hSide, eventually_gt_atTop (0 : ℝ)]
    with L hMassL hLogL hRowsL hSideL hL
  intro hT read hread
  let : Fact (0 < T L) := ⟨hT⟩
  let : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T L) := ⟨mul_pos (half_pos hR) hT⟩
  let Y := ordinaryOnly (labels j) (U j L 0)
  have hy : Y 0 = U j L 0 := rfl
  have hFin : nativeJetFamilyMass ((labels j).degree 0) (T L) κ ρ R R
      ((labels j).directions 0) (Y 0) < ⊤ := by
    simpa only [hy, nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] using
      hMassL.1.trans_lt ENNReal.ofReal_lt_top
  let e (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :=
    nativeJetMass (T L) κ ρ R R ((labels j).directions m l)
      (((if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^
        ((labels j).degree m l/2)) • Y m l)
  have hE0 : ∑' l, e 0 l = nativeJetFamilyMass ((labels j).degree 0) (T L) κ ρ R R
      ((labels j).directions 0) (Y 0) := by simp [e, nativeJetFamilyMass]
  have hE : ∀ m, (∑' l, e m l) < ⊤ := by
    intro m
    refine Fin.cases ?_ (fun k => ?_) m
    · rwa [hE0]
    · simp [e, Y, ordinaryOnly, Fin.succ_ne_zero, nativeJetMass]
  have hSmall : ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 := by
    rw [hE0, hy]
    have hb := hMassL.1
    rw [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] at hb
    calc
      _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (1 / (2 * θ)) := mul_le_mul' le_rfl hb
      _ = ENNReal.ofReal (1/2 : ℝ) := by
        rw [← ENNReal.ofReal_mul hθ.le]
        congr 1
        field_simp
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hSpatial : ∀ m l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (R • y)
      ∂(Y m l).variation) < ⊤ := by
    intro m
    refine Fin.cases ?_ (fun k => ?_) m
    · intro l
      have hf := (ENNReal.le_tsum l).trans_lt hFin
      exact ENNReal.lt_top_of_mul_ne_top_right hf.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    · intro l
      simp [Y, ordinaryOnly]
  let shell (k : ℕ) :=
    haveI : Fact (0 < ((2 : ℝ)^k)⁻¹ * T L) := ⟨mul_pos (by positivity) hT⟩
    nativePositionShellRowsT_withContacts (labels j) D g k L (U j L)
  have hShell : U (j+1) L = shell j := by
    have h0 : U (j+1) L = shell (0+j) := by
      change nativePositionTorusTrackShell base D g 0 j L (U j L) = _
      unfold nativePositionTorusTrackShell
      exact dite_eq_left hT
    simpa only [Nat.zero_add] using h0
  have hEq := nativePositionShellRowsT_withContacts_zero_congr (labels j) D g j L Y (U j L) hy
  have hOut : nativeJetFamilyMass ((labels (j+1)).degree 0) (T L) κ ρ (R/2) (R/2)
      ((labels (j+1)).directions 0) (nativePositionShellRowsT_withContacts (labels j) D g j L Y 0)
      < ⊤ := by
    rw [hEq]
    have hb := hMassL.2
    rw [hNext, nativeJetFamilyMassAt, dite_eq_left (mul_pos (half_pos hR) hT), hShell] at hb
    exact hb
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hd j
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  have hSum := summable_maskedCoord_of_mass ((labels j).degree 0) ((labels j).positive 0)
    c L (T L) κ ρ R j hκ.le hρ hR a ((labels j).colors 0) ((labels j).directions 0)
    (hDirs 0) (Y 0) hFin
  have hRead := hasSum_maskedCoord_of_maskedReads c L j (row j L hT 0 (U j L)) (X j L) (hRowsL hT)
  have hReserve : ρ/2 + 4 * Real.sqrt Γ ≤ ρ := by linarith [Real.sqrt_nonneg Γ]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg Γ]) 2
  have hRead' := hStep i g j hg hz hL κ hκ hcap (labels j) Y (ρ/2) ρ
    (half_pos hρ) hρ (by linarith) hGram hReserve hDirs hSpatial hE hSmall ρ hρ hOut
    hSideL hLogL.1 hLogL.2.2 hLogL.2.1 hSum (by simpa only [hy, row, nativePositionTorusTrackRow] using hRead) read hread
  change HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
    ((labels (j+1)).colors 0 l) ((labels (j+1)).directions 0 l) (U (j+1) L 0 l))) _
  rw [hShell]
  change HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
    ((labels (j+1)).colors 0 l) ((labels (j+1)).directions 0 l)
    (nativePositionShellRowsT_withContacts (labels j) D g j L (U j L) 0 l))) _
  rw [← hEq]
  exact hRead'

end TiltedIsing.Impl.Reference.Packet7R1

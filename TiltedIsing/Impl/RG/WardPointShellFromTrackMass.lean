-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAdaptiveOrdinaryReconstruction
public import TiltedIsing.Impl.RG.WardPointShellFromReconstruction
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSeed
import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import Mathlib.Tactic

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A masked ultraviolet seed and small ordinary mass through the
actual volume-scale prefix supply the three Ward responses. -/
theorem selectedWardPointShell_of_ordinaryTrackMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ κ₀ ρ ε d : ℝ, 0 < θ ∧ 0 < κ₀ ∧ 0 < ρ ∧ 0 < ε ∧ 0 < d ∧
      Real.sqrt 1000 * ε ≤ 1/64 ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let Q := packet7C3Parameters D
    let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian (g : ℂ)
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels (j : ℕ) := (nativePositionTrackLabels base j).2
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    ∀ [Fact (0 < T)] (H N : ℕ), H ≤ N →
      1 ≤ T → ‖(g : ℂ)‖ < d →
      L / (2 : ℝ)^N ≤ Real.pi / (2*c) →
      (∀ j < N, 1 ≤ R j * L) →
      (∀ j < N, ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/201) →
      (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian (g : ℂ) L M) ≠ 0) →
      scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
        (V 0 L) (0,0,0)).ordinary ≠ 0 →
      ∀ (u : ℝ → NativePositionWords base.2),
      let U := nativePositionTorusTrack base D (g : ℂ) 0 u
      (∀ read : Field D L →ₗ[ℂ] ℂ,
        let mask := nativeReceivingLowModeProjection c L 0
        (∀ Z, read (mask Z) = read Z) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D 0 L Fact.out 0 (U 0 L) l))
          (read (mask (nativePositionTorusTrackTarget D (g : ℂ) 1 0 0 L 0)))) →
      (∀ j ≤ N, ENNReal.ofReal θ * nativeJetFamilyMassAt ((labels j).degree 0) T κ ρ
        (R j) (R j) ((labels j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/800)) →
      PointShellDecay D g L κ ε H := by
  obtain ⟨θw, κw, ρw, ε, hθw, hκw, hρw, hε, hεsmall, hPoint⟩ :=
    selectedWardPointShell_of_positiveMaskedRows P
  obtain ⟨θr, Γr, κr, d, hθr, hΓr, hκr, hd, hRec⟩ :=
    selectedWardOrdinaryTrack_reconstruct_of_prefixMass P
  let θ := max θw θr
  let ρ := max ρw (20*Real.sqrt Γr)
  have hρ : 0 < ρ := hρw.trans_le (le_max_left _ _)
  refine ⟨θ, min κw κr, ρ, ε, d, hθw.trans_le (le_max_left _ _), lt_min hκw hκr, hρ,
    hε, hd, hεsmall, ?_⟩
  intro κ hκ hcap i g L hL D c T Q V base labels R hT H N hHN hSide hg hCut hVolume
    hRatio hUV hInitial u U hSeed hMass
  have hR j : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two _)
  have hθRec : ENNReal.ofReal θr ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hHalf : ENNReal.ofReal (1/800 : ℝ) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hBase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hRec' := hRec i (g : ℂ) L κ ρ N base u hg hL hSide hκ
    (hcap.trans (min_le_right _ _)) (le_max_right _ _)
    (fun j hj => (hRatio j hj).trans (by norm_num)) hBase
    (fun j hj => (mul_le_mul' hθRec le_rfl).trans ((hMass j hj).trans hHalf))
    hUV (fun _ => hSeed)
  refine hPoint κ hκ.le (hcap.trans (min_le_left _ _)) i g L hL H N hHN hCut hVolume hRatio
    hUV hInitial ?_
  intro j hj
  dsimp only
  letI : Fact (0 < R j*T) := ⟨mul_pos (hR j) hT.out⟩
  let A := (99/100:ℝ)*ρw
  have hA : 0 < A := mul_pos (by norm_num) hρw
  have hAρ : A ≤ ρ := (mul_le_of_le_one_left hρw.le (by norm_num)).trans (le_max_left _ _)
  have hθWard : ENNReal.ofReal θw ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hBudget : ENNReal.ofReal θw * nativeJetFamilyMass ((labels j).degree 0) T κ A (R j) (R j)
        ((labels j).directions 0) (U j L 0) ≤ ENNReal.ofReal (1/800) := by
    have hMono := nativeJetFamilyMassAt_mono_degreeWeight ((labels j).degree 0)
      T κ A ρ (R j) (R j) hA.le hAρ (hR j).le ((labels j).directions 0) (U j L 0)
    rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R j*T)] at hMono
    exact (mul_le_mul' hθWard hMono).trans (hMass j hj.le)
  have hFin : nativeJetFamilyMass ((labels j).degree 0) T κ A (R j) (R j)
      ((labels j).directions 0) (U j L 0) < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθw).ne'] at hBudget
    exact ENNReal.ofReal_lt_top.not_ge hBudget
  obtain ⟨hRead, _, hScalar⟩ := hRec' j hj.le
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase j 0
  let X := nativePositionTorusTrackTarget D (g : ℂ) 1 0 j L 0
  obtain ⟨hVar, hSum, hCoords⟩ := wardOrdinaryRows_rootedReadout_of_mass (labels j) D L (R j)
    κ A j (hR j) hκ.le hA (U j L) X hDirs hFin (hRead hT.out)
  refine ⟨?_, (nativePositionTrackLabels base j).1 0, nativePositionOrdinaryTrackLabels_countable j 0,
    (labels j).degree 0, (labels j).positive 0, (labels j).even 0, (labels j).colors 0,
    (labels j).directions 0, hDirs, U j L 0, hVar, ?_, hSum, ?_⟩
  · simpa only [nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hScalar
  · simpa only [nativeJetFamilyMass, nativeJetMass, Fin.val_zero, Nat.add_zero] using hBudget
  · simpa only [X, nativePositionTorusTrackTarget, ite_true, Nat.zero_add] using hCoords

end TiltedIsing.Impl.RG.Weak51.WardMerger

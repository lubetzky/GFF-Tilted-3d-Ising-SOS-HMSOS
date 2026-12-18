-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeResponseMember
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2RunningPairing
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells

/-! # Running line and Gram caps on the causal native trajectory -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The scalar radius cap is inherited from the matching normalization
bound on the same history. The zero ratio and the cumulative field
factors use the actual causal normalization (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem scalar_cap_of_matched
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ ρ C r : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ)
    (hZ : T.normalization.Z = M.referenceNormalization) (hM : M.UniformBounds C r) :
    ∀ j, |T.normalization.z j| ≤ C * M.dBeta ^ 2 := by
  intro j
  cases j with
  | zero =>
    rw [T.normalization.z_zero, abs_zero]
    exact (abs_nonneg _).trans (hM.2.2.2 0)
  | succ j =>
    have hne : T.normalization.Z j ≠ 0 := by rw [hZ]; exact (M.referenceNormalization_pos j).ne'
    have hRatio : T.normalization.Z (j + 1) / T.normalization.Z j - 1 =
        T.normalization.z (j + 1) := by
      rw [(T.normalization.step j).2, mul_div_cancel_left₀ _ hne, add_sub_cancel_left]
    rw [← hRatio, hZ]
    exact hM.2.2.2 j

/-- Both spatial weights used by the two-source estimate are available
on the causal native shells. The common cutoff cap, scalar radius, line,
Gram and pointwise constants precede the member and scale
(Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem runningShellCaps_of_supportBound (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η κ Ci Cg Cp : ℝ,
      0 < cap ∧ 0 < η ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧ 0 < Cp ∧
      ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
        {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
        (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support →
        T.scale.val ≤ cap → (∀ j, |T.normalization.z j| ≤ η) →
      ∀ (b : Bool) j,
        let κ' := if b then 2 * κ else κ
        let s := infraredScale T.native.shell j
        SourceRGShellBounds T.native j κ' Ci Cg (T.shells j) ∧
        ∀ l m : JetLeg × Pt, ‖(sourceRGPairing T.native T.shells j).value l m‖ *
          jetKernelOneStepLineWeight κ' s (l.2 - m.2) ≤
          Cp * s ^ (1 + (l.1.2.order + m.1.2.order)) := by
  obtain ⟨cap, η, K, Ci, Cg, Cp, hcap, hη, hK, hCi, hCg, hCp, hPair⟩ :=
    physicalT2_runningPairingBudgets_of_supportBound support hsupport
  refine ⟨cap, η, K / 2, Ci, Cg, Cp, hcap, hη, half_pos hK, hCi, hCg, hCp, ?_⟩
  intro F β x y hb hx w d T hSupport hCap hScalar b j κ' s
  let z := T.normalization.z
  let hist : Hist j := fun k => (0, (z k : ℂ))
  have hHist (k : Fin (j + 1)) : ‖(hist k).2‖ ≤ η := by
    simpa only [hist, Complex.norm_real, Real.norm_eq_abs] using hScalar k
  have hPrefix (k : ℕ) (hk : k ≤ j) : physicalShellRatio hist k = (z k : ℂ) := by
    simp only [physicalShellRatio, dite_eq_left hk, hist]
  have hCum := criticalComplexCumulativeNormalization_congr_prefix
    (z := physicalShellRatio hist) (z' := fun k => (z k : ℂ)) (j - 1)
    (fun k hk => hPrefix k (hk.trans (Nat.sub_le ..)))
  have hShell : criticalComplexShells T.native (physicalShellRatio hist) false j = T.shells j := by
    have h := criticalComplexShells_ofReal T.native z T.normalization.z_zero false j
    change _ = criticalCausalShells (criticalHalfCutoff T.native)
      (criticalMatchingShell (criticalHalfCutoff T.native) (adaptedInfraredCutoff T.native 0) false)
      z (criticalCumulativeNormalization z) false j
    rw [← h]
    funext ω p
    simp only [criticalComplexShells, hPrefix _ le_rfl, hCum]
  obtain ⟨⟨⟨hSupp, ⟨G⟩⟩, hSmooth⟩, hPoint⟩ :=
    hPair T.weight.val (T.packetOne.fast T.weight) rfl
      ((T.packetOne.support_eq T.weight).le.trans_eq hSupport) hCap
      T.parameter T.outer (T.packetOne.chart T.weight T.parameter) j hist hHist
  have hκ₀ : 0 ≤ κ' := by cases b <;> dsimp [κ'] <;> linarith
  have hκ₁ : κ' ≤ K := by cases b <;> dsimp [κ'] <;> linarith
  change ∀ l m, ‖(sourceRGShellPairing T.native
    (criticalComplexShells T.native (physicalShellRatio hist) false j)).value l m‖ *
      jetKernelOneStepLineWeight K s (l.2 - m.2) ≤ _ at hPoint
  change ∀ ω, Function.support (criticalComplexShells T.native (physicalShellRatio hist) false j ω)
    ⊆ adaptedInfraredMomentumAnnulus T.native j at hSupp
  change JetKernelTreeShellControl (sourceRGShellPairing T.native
    (criticalComplexShells T.native (physicalShellRatio hist) false j)) K s Ci Cg at G
  change ∀ ω (n : ℕ), ContDiff ℝ n
    (criticalComplexShells T.native (physicalShellRatio hist) false j ω) at hSmooth
  rw [hShell] at hSupp G hSmooth hPoint
  refine ⟨⟨⟨hSupp, ⟨G.shrinkSpatialExponent hκ₀ hκ₁⟩⟩, hSmooth⟩, ?_⟩
  intro l m
  refine le_trans ?_ (hPoint l m)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ₁ (Real.sqrt_nonneg _))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

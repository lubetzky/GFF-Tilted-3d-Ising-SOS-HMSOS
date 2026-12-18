-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledAbsorbedBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeReserve
import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # Order summability for the absorbed shells in their incoming units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped InnerProductSpace

/-- The self-contraction reserve in the constants leaves enough degree
weight for the inflated Gram cost of the absorbed shells. This uses the
self-contraction bound at complete degree ten (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_absorbedDegreeReserve_of_f54
    (C : JetFlowConstants) (hcR : 1 ≤ C.cR) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 192) :
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt ((5 / 4 : ℝ) * C.cΓ) / C.ρ)) ≤ 1 := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hCs : (15 / 2 : ℝ) ≤ jetKernelOneStepSelfConstant := by
    apply le_trans _ (jetKernelOneStep_le_self_constant 8)
    norm_num [Nat.choose]
  have hbase : (2 : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 523 / 1000 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (16 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstep : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 209 / 200 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (16 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hgap : (2 : ℝ) ^ (-(7 / 8 : ℝ)) - (2 : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 3 / 125 := by
    rw [show (-(7 / 8 : ℝ)) = -(15 / 16 : ℝ) + 1 / 16 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_sub_one]
    calc
      _ ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) * (9 / 200) :=
        mul_le_mul_of_nonneg_left (by linarith only [hstep]) (by positivity)
      _ ≤ (523 / 1000 : ℝ) * (9 / 200) :=
        mul_le_mul_of_nonneg_right hbase (by norm_num)
      _ ≤ _ := by norm_num
  let x := Real.sqrt C.cΓ / C.ρ
  have hx : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hcoef : (30 : ℝ) ≤ 4 * C.cR * jetKernelOneStepSelfConstant := by
    calc
      _ ≤ 4 * C.cR * (15 / 2) := by linarith only [hcR]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCs (by positivity [hcR])
  have hself : 4 * C.cR * jetKernelOneStepSelfConstant * x ^ 2 ≤ 3 / 250 :=
    C.self_reserve.trans (by linarith only [hgap])
  have hsq := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)).trans hself
  have hx' : x ≤ 1 / 50 := by
    apply (sq_le_sq₀ hx (by norm_num)).mp
    nlinarith only [hsq]
  have hGram : Real.sqrt ((5 / 4 : ℝ) * C.cΓ) / C.ρ ≤ 14 / 625 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 4), mul_div_assoc]
    change Real.sqrt (5 / 4) * x ≤ _
    have hs : Real.sqrt (5 / 4 : ℝ) ≤ 28 / 25 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul hs hx' hx (by norm_num)).trans_eq (by norm_num)
  have hreverse := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hreverse
  have hnorm : (100 / 71 : ℝ) ^ 2 ≤ 2 * ‖ζ‖ := by
    linarith only [hreverse, hζ]
  have hsqrt : (100 / 71 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100 / 71)] using Real.sqrt_le_sqrt hnorm
  have hinv : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (71 / 100 : ℝ) := by
    apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 100 / 71).trans_le hsqrt)).mpr
    linarith only [hsqrt]
  linarith only [hGram, hinv]

set_option backward.isDefEq.respectTransparency false in
/-- Every step of the absorbed prefix has an absolutely summable ordinary
chart series once its incoming norm is in the common ball. The Gram
and line estimates use the actual (t_j^2g_{j+1}) covariance at (s_{j+1})
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.sampledAbsorbedOrders_summable_of_f54
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (H cstar : ℝ) (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hbudget : LastModeF54ShellBudgetAt M H cstar C)
    (T : RGTorusShape) (hT : rgTorusShapeNorm T ≤ H)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (J : ℕ) (hstop : cstar ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let Z := M.bulk.referenceNormalization
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let G j ν q := t j ^ 2 * g (j + 1) ν q
    let s j := infraredScale D.shell (j + 1)
    let ζ j := (Z (j + 1) : ℂ) / (Z j : ℂ)
    let κ := C.κ / 2
    let cGram := (5 / 4 : ℝ) * C.cΓ
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    ∀ (hτ : ∀ ν x, ‖τ ν x‖ = 1) (d : ℕ)
      (U₀ : FiniteVolumeJetChart Γ) (A shift : ℕ → FiniteVolumeJetChart Γ),
    let U := lastModeSampledChartHistory Γ d τ hτ G κ C.ρ s (fun _ => cGram) hρ hs ζ A shift U₀
    (∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ ≤ 1) →
    ∀ j < J, Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ (G j)
      κ C.ρ (s j) cGram hρ (hs j) (ζ j) (U j + A j) r‖) := by
  letI := lastMode_commonF54SamplingKernel
  intro Γ D Z g t τ G s ζ κ cGram hρ hs hτ d U₀ A shift U hsmall j hj
  obtain ⟨_, _, hline, L, W, hLW, hL, hW⟩ :=
    (M.sampledAbsorbedBudget_of_f54 H cstar C hbudget T hT θ hθ J hstop).2 j hj
  let gram := finiteVolumeJetBBFUnitPairing Γ τ (G j) (s j) (cGram * s j)
  have htranslate (a : (ℤ × ℤ) ⧸ Γ) (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
      gram (l.1, l.2 + a) (m.1, m.2 + a) = gram l m := by
    simp only [gram, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hζ : ζ j ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (M.bulk.referenceNormalization_pos (j + 1)).ne')
      (Complex.ofReal_ne_zero.mpr (M.bulk.referenceNormalization_pos j).ne')
  exact finiteVolumeBBFGridOrderChart_summable_of_reservedShell Γ d τ hτ (G j)
    κ C.ρ (s j) cGram (C.c₁ / C.cΓ) (half_pos C.κ_pos).le hρ (hs j)
    (mul_pos (by norm_num) C.cΓ_pos) (div_nonneg C.c₁_pos.le C.cΓ_pos.le) (ζ j) hζ
    (lastMode_absorbedDegreeReserve_of_f54 C hcalc.cR_ge_one (ζ j)
      ((hbudget.2.1 j).1.trans hcalc.radius_le))
    (U j + A j) (hsmall j hj) htranslate L W hLW hL hW hline

end TiltedIsing.Impl.Transfer

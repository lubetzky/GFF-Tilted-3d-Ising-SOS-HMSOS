-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarFlow
public import TiltedIsing.Impl.Transfer.LastModeMovingMatchedInputBudget
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import Mathlib.Tactic

/-! # The compensated matched flow at the common constants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The compensation is a local jet and disappears from the initial 
trim. The initialization therefore uses the bound of the uncorrected moving
endpoint (eq. (5.23) [`eq:moving-input-smallness`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_compensatedInitialTrim_le_of_endpoint
    (C : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (D : AdaptedInfraredCutoffData) (W : RenormalizedQuasiparticleInteraction)
    (l : JetLocalCoefficients) (ε : ConditionalRGDegreeParameter) (δ : ℝ)
    (hρ : C.ρ ≤ ε.val⁻¹)
    (hfin : W.toJetKernel.FiniteAt C.κ C.ρ (infraredScale D.shell 0))
    (hW : conditionalRGInfraredEndpointNorm ε
      ⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩
      ⟨C.κ, C.κ_pos⟩ W.kernel ≤ ENNReal.ofReal δ) :
    letI := lastMode_commonF54SamplingKernel
    let s := infraredScale D.shell 0
    let V := W.toJetKernel.add (JetKernel.localize W.fermiPoint s l)
    (V.trim D.shell 0).normAt C.κ C.ρ s ≤ ENNReal.ofReal (3 * C.cS * δ) := by
  letI := lastMode_commonF54SamplingKernel
  intro s V
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hd : JetSamplingKernel.Valid D.shell 0 :=
    (lastMode_commonF54SamplingKernel_eq_on_chart D 0).2.2.mpr (jetF54SamplingKernel_valid D 0)
  have he : V.trim D.shell 0 = W.toJetKernel.trim D.shell 0 := by
    dsimp only [V]
    rw [JetKernel.trim_add_of_finiteAt hfin (JetKernel.localize_finiteAt _ _ _ _ _)
      C.κ_pos (zero_lt_one.trans_le C.rho_ge_one) hs D.shell 0 hd, JetKernel.trim_localize]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  rw [he]
  refine (hcalc.initial_bound D.shell hd ε hρ W).trans ?_
  rw [ENNReal.ofReal_mul (by positivity [C.cS_pos] : 0 ≤ 3 * C.cS)]
  exact mul_le_mul_right hW _

set_option backward.isDefEq.respectTransparency false in
/-- The normalized multiplier and field ratio of the causal history are
exactly those used by the physical shell budget. This identifies the
shells at the bare index as well as all absorbed indices
(Theorem 5.29 [`thm:matched-bulk-flow`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMatchedDispersion.f54Shells_eq_of_causalReadouts
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
    let Z := M.bulk.referenceNormalization
    let z j := if j = 0 then 0 else Z j / Z (j - 1) - 1
    Z = R.Z →
    M.bulk.normalizedShells = criticalCausalShells Dh full R.z R.Z false →
    M.bulk.prescribedHistory =
      criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history
        (fun j => 1 + (R.z (j + 1) : ℂ))) →
    M.bulk.normalizedShells = criticalCausalShells Dh full z Z false ∧
      ∀ j, M.bulk.prescribedHistory.normalization j = (Z (j + 1) : ℂ) / (Z j : ℂ) := by
  intro D Dh full R Z z hZ hg hH
  have hz (j : ℕ) : M.torusHistory.z (j + 1) = (R.z (j + 1) : ℂ) :=
    M.torusHistory_z_eq_of_causalNormalization hZ j
  have hrat (j : ℕ) : (Z (j + 1) : ℂ) / (Z j : ℂ) - 1 = (R.z (j + 1) : ℂ) := hz j
  have he : z = R.z := by
    funext j
    cases j with
    | zero => simpa only [z, ite_eq_left rfl] using R.z_zero.symm
    | succ j =>
      simp only [z, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one]
      exact_mod_cast hrat j
  refine ⟨?_, ?_⟩
  · rw [hg, he, hZ]
  · intro j
    rw [hH]
    change 1 + (R.z (j + 1) : ℂ) = _
    rw [← hrat j]
    ring

set_option backward.isDefEq.respectTransparency false in
/-- Apply the common shell estimate to the recorded matched bulk
history. The local magnitude and normalization bounds use the same
prescribed history and the resulting input is in the full spatial
norm needed for winding. The estimate also gives the half-weight
periodized chart and the outgoing trim bound (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54IncomingChart_of_planarCausalReadouts
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1)
    (J : ℕ) (B r : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r) (hδ₁ : δ ≤ 1)
    (hε : 2 * B * δ ≤ C.ε₀)
    (hshell : ∀ j, SourceRGShellBounds M.infrared j C.κ C.c₁ C.cΓ (M.bulk.normalizedShells j))
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
      |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
      |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
        B * δ * (((2 : ℝ) ^ (-r)) ^ j))
    (hlim : |M.bulk.flow.lambdaLimit| ≤ B * δ)
    (hinit : letI := lastMode_commonF54SamplingKernel
      (M.bulk.initialInteraction.trim M.infrared.shell 0).normAt C.κ C.ρ
        (infraredScale M.infrared.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
    let Z := M.bulk.referenceNormalization
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    Z = R.Z →
    M.bulk.normalizedShells = criticalCausalShells Dh full R.z R.Z false →
    M.bulk.prescribedHistory =
      criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history ζ) →
    (∀ j ≤ J, |Z (j + 1) / Z j - 1| ≤ 2 * B * δ) →
    letI := jetF54SamplingKernel D
    let V := M.bulk.initialInteraction
    let A := M.bulk.prescribedHistory
    let g := M.bulk.normalizedShells
    let G := sourceRGIntegration D g
    let s := infraredScale D.shell
    let K := 3 * C.cS + C.C₁ * (C.CLoc * (2 * B)) ^ 2 + C.CLoc * (2 * B)
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell A V J (2 * B * δ) δ ∧
      ∀ j ≤ J + 1,
        (G.flowInput D.shell A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (K * δ) ∧
        ∃ hfin : (G.flowInput D.shell A V j).FiniteAt (C.κ / 2) C.ρ (s j),
          ‖(G.flowInput D.shell A V j).periodizedChart Γ phase hphase (C.κ / 2) C.ρ (s j)
            (half_pos C.κ_pos).le (zero_lt_one.trans_le C.rho_ge_one)
            (div_pos D.shell.dStar.property (by positivity)) hfin‖ ≤ K * δ := by
  intro D Dh full R Z ζ hZ hg hA hratio V A g G s K
  have hδ : 0 ≤ δ := M.decay_eq ▸ M.bulk.dBeta_pos.le
  have hB' : 0 ≤ B := zero_le_one.trans hB
  have hδB : δ ≤ 2 * B * δ :=
    calc
      δ = 1 * δ := (one_mul δ).symm
      _ ≤ 2 * B * δ := mul_le_mul_of_nonneg_right (by linarith only [hB]) hδ
  have htied := M.f54Shells_eq_of_causalReadouts hZ hg hA
  have hζ (j : ℕ) (hj : j ≤ J) : ‖A.normalization j - 1‖ ≤ 2 * B * δ := by
    change ‖M.bulk.prescribedHistory.normalization j - 1‖ ≤ _
    rw [htied.2, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact hratio j hj
  have hlocal (j : ℕ) : ((A.localCoefficients j).magnitude : ℝ) ≤ 2 * B * δ := by
    change ((M.bulk.prescribedHistory.localCoefficients j).magnitude : ℝ) ≤ _
    rw [hA]
    exact M.outerHistory_magnitude_le_of_flowBounds B r hB' hr hflow hlim ζ j
  have htheorem := lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc D g A V J
    (2 * B * δ) δ hδ hδB hε (fun j _ => hshell j) hζ (fun j _ => hlocal j) hinit
  refine ⟨htheorem, ?_⟩
  have hin := M.sampledInputBudget_of_theoremOne C Γ phase hphase J B r hB' hr hδ₁
    hflow hlim ζ hA htheorem
  intro j hj
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  exact ⟨(hin j hj C.κ C.ρ C.κ_pos.le hρ le_rfl le_rfl).1,
    (hin j hj (C.κ / 2) C.ρ (half_pos C.κ_pos).le hρ (half_le_self C.κ_pos.le) le_rfl).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Recover the winding-chart estimate from the planar clause of the
joint shell budget, using the covariance of the same matched history. -/
theorem LastModeMatchedDispersion.f54IncomingChart_of_causalReadouts
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1)
    (J : ℕ) (B r H cstar : ℝ) (hB : 1 ≤ B) (hr : 0 ≤ r) (hδ₁ : δ ≤ 1)
    (hε : 2 * B * δ ≤ C.ε₀) (hbudget : LastModeF54ShellBudgetAt M H cstar C)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (M.bulk.flow.history.q j) +
      |M.bulk.flow.history.lambda (j + 1) - M.bulk.flow.history.lambda j| +
      |M.bulk.flow.history.lambda j - M.bulk.flow.lambdaLimit| ≤
        B * δ * (((2 : ℝ) ^ (-r)) ^ j))
    (hlim : |M.bulk.flow.lambdaLimit| ≤ B * δ)
    (hinit : letI := lastMode_commonF54SamplingKernel
      (M.bulk.initialInteraction.trim M.infrared.shell 0).normAt C.κ C.ρ
        (infraredScale M.infrared.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) :
    let D := M.infrared
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.bulk.flow.history.lambda)
    let Z := M.bulk.referenceNormalization
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    Z = R.Z →
    M.bulk.normalizedShells = criticalCausalShells Dh full R.z R.Z false →
    M.bulk.prescribedHistory =
      criticalOuterHistory (sourceCriticalPrescribedHistory M.bulk.flow.history ζ) →
    (∀ j ≤ J, |Z (j + 1) / Z j - 1| ≤ 2 * B * δ) →
    letI := jetF54SamplingKernel D
    let V := M.bulk.initialInteraction
    let A := M.bulk.prescribedHistory
    let g := M.bulk.normalizedShells
    let G := sourceRGIntegration D g
    let s := infraredScale D.shell
    let K := 3 * C.cS + C.C₁ * (C.CLoc * (2 * B)) ^ 2 + C.CLoc * (2 * B)
    JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
        D.shell A V J (2 * B * δ) δ ∧
      ∀ j ≤ J + 1,
        (G.flowInput D.shell A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (K * δ) ∧
        ∃ hfin : (G.flowInput D.shell A V j).FiniteAt (C.κ / 2) C.ρ (s j),
          ‖(G.flowInput D.shell A V j).periodizedChart Γ phase hphase (C.κ / 2) C.ρ (s j)
            (half_pos C.κ_pos).le (zero_lt_one.trans_le C.rho_ge_one)
            (div_pos D.shell.dStar.property (by positivity)) hfin‖ ≤ K * δ := by
  intro D Dh full R Z ζ hZ hg hA hratio
  have htied := M.f54Shells_eq_of_causalReadouts hZ hg hA
  have hshell (j : ℕ) : SourceRGShellBounds D j C.κ C.c₁ C.cΓ (M.bulk.normalizedShells j) := by
    rw [htied.1]
    exact hbudget.1 j
  exact M.f54IncomingChart_of_planarCausalReadouts C hcalc Γ phase hphase J B r
    hB hr hδ₁ hε hshell hflow hlim hinit hZ hg hA hratio

end TiltedIsing.Impl.Transfer

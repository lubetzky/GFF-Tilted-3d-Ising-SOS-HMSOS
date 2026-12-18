-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
public import TiltedIsing.Impl.RG.CriticalFlowReferenceTrimReality
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.Transfer.WitnessGridChartAlternating
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionChart
import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionBudget
import Mathlib.Tactic

/-! # Finite restart counterterm from the sampled forward equation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ComplexConjugate

/-- The prescribed field ratio is the ratio of adjacent cumulative
normalizations. In particular this applies to the sampled reference
recursion without an identification with a different recursion. -/
theorem lastMode_prescribedRatio_eq_of_referenceRecursion
    {J : ReferenceNormalizationJet} (R : ReferenceNormalizationRecursion J)
    (hZ : ∀ j, 0 < R.Z j) (j : ℕ) :
    1 + (R.z (j + 1) : ℂ) = (R.Z (j + 1) : ℂ) / (R.Z j : ℂ) := by
  rw [(R.step j).2, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    mul_comm, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hZ j).ne')]

set_option backward.isDefEq.respectTransparency false in
/-- The counterterm given by the forward equation is the negative
kinetic term in outgoing fields. Its mass and quartic parts vanish.
The forward equation reads the untrimmed output in half-chart
units (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCounterterm_readout_of_forwardStep
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H) (hV : V.PhysicalReal) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let A := criticalOuterHistory P
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let output j := (G.flowOutput D.shell A V j).localReadout
      (infraredScale Dh.shell (j + 1))
    SourceCriticalForwardStep (fun _ j =>
      ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
        fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
          (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
        (output j).quartic - (P.localCoefficients j).quartic⟩) H →
    ∀ j, let coeff := P.localCoefficients (j + 1)
      (∀ w, coeff.nu w = (output j).nu w) ∧
      (∀ w i, coeff.slope w i - (output j).slope w i =
        -(R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) / ζ j) ∧
      coeff.quartic = (output j).quartic := by
  letI := jetF54SamplingKernel D
  intro Dh R ζ P A g G output hstep j coeff
  have hloc (k : ℕ) : CriticalLocalCoefficientsReal (A.localCoefficients k) := by
    refine ⟨?_, hH.2 k, Complex.conj_ofReal _⟩
    intro w
    change (H.q k).1 (criticalFermiExchange w) / 2 = conj ((H.q k).1 w / 2)
    rw [hH.1 k w, map_div₀, map_ofNat]
  have hreflect := criticalCausalShells_reflect Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
    (criticalMatchingShell_reflect Dh (adaptedInfraredCutoff D 0)
      (adaptedInfraredCutoff_even D 0) false) R.z R.Z false
  have hinput (k : ℕ) (hI : (G.irrelevantFlow D.shell A V k).PhysicalReal) :
      (G.flowInput D.shell A V k).PhysicalReal := by
    have hL := JetKernel.localize_physicalReal D.shell.p (infraredScale D.shell k)
      (A.localCoefficients k) (hloc k)
    intro n a x
    simp only [JetKernelIntegration.flowInput, JetKernel.add, hL n a x, hI n a x, map_add]
  have hout (k : ℕ) (hI : (G.irrelevantFlow D.shell A V k).PhysicalReal) :
      (G.flowOutput D.shell A V k).PhysicalReal := by
    have hnorm : A.normalization k = ((1 + R.z (k + 1) : ℝ) : ℂ) := by
      change 1 + (R.z (k + 1) : ℂ) = _
      push_cast
      rfl
    rw [JetKernelIntegration.flowOutput, hnorm]
    exact (sourceRGGaussianStep_physicalReal_of_reflect D k g (hreflect k) _
      (hinput k hI)).normalize _
  have hI (k : ℕ) : (G.irrelevantFlow D.shell A V k).PhysicalReal := by
    induction k with
    | zero => exact hV.trim_f54 D 0
    | succ k ih => exact (hout k ih).trim_f54 D (k + 1)
  have hreal : conj (output j).quartic = (output j).quartic :=
    ((hout j (hI j)).localReadout _).2.2
  obtain ⟨hmass, hslope, hquartic⟩ := hstep j
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have he := congrFun hmass w
    change coeff.nu w = (2 : ℝ) • (P.localCoefficients j).nu w +
      ((output j).nu w - 2 * (P.localCoefficients j).nu w) at he
    simpa only [Complex.real_smul, Complex.ofReal_ofNat, add_sub_cancel] using he
  · intro w i
    have he := congrFun hslope (w, i)
    change coeff.slope w i = (P.localCoefficients j).slope w i +
      ((output j).slope w i - (P.localCoefficients j).slope w i -
        (R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis i) / ζ j) at he
    linear_combination he
  · change H.lambda (j + 1) - H.lambda j =
      ((output j).quartic - (H.lambda j : ℂ)).re at hquartic
    rw [Complex.sub_re, Complex.ofReal_re, sub_left_inj] at hquartic
    change (H.lambda (j + 1) : ℂ) = (output j).quartic
    rw [hquartic]
    exact Complex.conj_eq_iff_re.mp hreal

/-- Positivity of the cumulative normalization lets the matched ratio
bound be used as a bound on the same sampled history's scalar increments
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledScalarBound_of_normalizationRatios
    (D : AdaptedInfraredCutoffData) (history : SourceCriticalHistory)
    (Z : ℕ → ℝ) (b : ℝ) (hZ : ∀ j, 0 < Z j)
    (hRatio : ∀ j, |Z (j + 1) / Z j - 1| ≤ b) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
    Z = R.Z → (∀ j, 0 < R.Z j) ∧ ∀ j, |R.z (j + 1)| ≤ b := by
  intro R he
  subst Z
  refine ⟨hZ, fun j => ?_⟩
  have hstep : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
    rw [(R.step j).2, mul_comm, mul_div_cancel_right₀ _ (hZ j).ne', add_sub_cancel_left]
  simpa only [hstep] using hRatio j

/-- The terminal sampled correction is bounded in the same signed
norm as the ultraviolet seed and the shell iteration. The constant
uses only the common slope, ratio bound, and activity radius
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCorrection_norm_le_of_scalarBound
    (C : JetFlowConstants) (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (D : AdaptedInfraredCutoffData) (history : SourceCriticalHistory)
    (hL : ∀ ν, ‖D.shell.differential ν‖ ≤ B)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
    (∀ j, |R.z (j + 1)| ≤ 1 / 2) →
    (∀ j, |R.z (j + 1)| ≤ E * δ ^ 2) →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
      (hτ : ∀ ν x, ‖τ ν x‖ = 1) (j : ℕ),
    let s := infraredScale D.shell (j + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let z := (R.z (j + 1) : ℂ)
    ‖witnessGridChartAlternating Γ τ hτ (C.κ / 2) C.ρ s hρ hs
        (lastMode_causalLinearCorrectionChart Γ τ D.shell (C.κ / 2) C.ρ s (z / (1 + z)))‖ ≤
      (8 * C.ρ ^ 2 * B * E) * δ := by
  intro R hsmall hratio Γ _ τ hτ j s hs hρ z
  have hz (b : ℝ) (h : |R.z (j + 1)| ≤ b) : ‖z‖ ≤ b := by
    simpa only [z, Complex.norm_real, Real.norm_eq_abs] using h
  have hden : 1 / 2 ≤ ‖1 + z‖ := by
    have h := norm_sub_le ((1 : ℂ) + z) z
    rw [add_sub_cancel_right, norm_one] at h
    linarith only [h, hz _ (hsmall j)]
  have hquot : ‖z / (1 + z)‖ ≤ 2 * (E * δ ^ 2) := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden).trans (by
      linarith only [hz _ (hratio j)])
  have hsum : (∑ ν : Fin 2, ∑ k : Fin 2,
      ‖linearDispersion D.shell ν (if k = 0 then (1, 0) else (0, 1))‖) ≤ 4 * B := by
    calc
      _ ≤ ∑ _ν : Fin 2, ∑ _k : Fin 2, B := by
        refine Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun k _ => ?_
        let q : ℝ × ℝ := if k = 0 then (1, 0) else (0, 1)
        have hq : ‖q‖ = 1 := by dsimp only [q]; split_ifs <;> norm_num [Prod.norm_def]
        change ‖D.shell.differential ν q‖ ≤ B
        exact ((D.shell.differential ν).le_opNorm q).trans (by rw [hq, mul_one]; exact hL ν)
      _ = 4 * B := by simp; ring
  refine (witnessGridChartAlternating_norm_le Γ τ hτ _ _ _ hρ hs _).trans
    ((lastMode_causalLinearCorrectionChart_norm_le Γ τ hτ _ _ _ _ hρ hs _).trans ?_)
  calc
    _ ≤ (C.ρ ^ 2 * (2 * (E * δ ^ 2))) * (4 * B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hquot (sq_nonneg _)) hsum (by positivity) (by positivity)
    _ = (8 * C.ρ ^ 2 * B * E) * δ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]) (by positivity)

end TiltedIsing.Impl.Transfer

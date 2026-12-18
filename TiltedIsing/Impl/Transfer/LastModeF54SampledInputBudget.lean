-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledShellBudget
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
public import TiltedIsing.Impl.Transfer.LastModeMovingF54PlanarFlow
import TiltedIsing.Impl.Transfer.LastModeMovingSampledInputBudget
import Mathlib.Tactic

/-! # Sampled input bounds at the ordinary and enlarged degree weights -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

private theorem sampledOuterHistory_magnitude_le
    (Hflow : SourceCriticalHistory) (quarticLimit B decay δ : ℝ)
    (hB : 0 ≤ B) (hr : 0 ≤ decay) (hδ : 0 ≤ δ)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
      |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - quarticLimit| ≤
        B * δ * (((2 : ℝ) ^ (-decay)) ^ j))
    (hlim : |quarticLimit| ≤ B * δ) (ζ : ℕ → ℂ) (j : ℕ) :
    let H := criticalOuterHistory (sourceCriticalPrescribedHistory Hflow ζ)
    ((H.localCoefficients j).magnitude : ℝ) ≤ 2 * B * δ := by
  intro H
  let q := Hflow.q j
  let l := Hflow.lambda j
  have hrate := Real.rpow_le_one_of_one_le_of_nonpos
    (show (1 : ℝ) ≤ 2 by norm_num) (neg_nonpos.mpr hr)
  have hflow' : criticalFlowQuadraticCoefficientNorm q +
      |Hflow.lambda (j + 1) - l| + |l - quarticLimit| ≤ B * δ :=
    (hflow j).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (Real.rpow_nonneg (by norm_num) _) hrate (n := j)) (mul_nonneg hB hδ))
  have hquad₀ : 0 ≤ criticalFlowQuadraticCoefficientNorm q :=
    (norm_nonneg q.1).trans (le_max_left _ _)
  have hquad : criticalFlowQuadraticCoefficientNorm q ≤ B * δ := by
    linarith only [hflow', abs_nonneg (Hflow.lambda (j + 1) - l), abs_nonneg (l - quarticLimit)]
  have hquart : |l| ≤ 2 * B * δ := by
    have htriangle := abs_add_le (l - quarticLimit) quarticLimit
    rw [sub_add_cancel] at htriangle
    linarith only [hflow', hquad₀, hlim, htriangle,
      abs_nonneg (Hflow.lambda (j + 1) - l)]
  let b : NNReal := ⟨2 * B * δ, by positivity⟩
  change (↑((H.localCoefficients j).magnitude) : ℝ) ≤ (b : ℝ)
  rw [NNReal.coe_le_coe, JetLocalCoefficients.magnitude, max_le_iff, max_le_iff]
  refine ⟨⟨Finset.sup_le fun v _ => ?_, Finset.sup_le fun va _ => ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe]
    change ‖q.1 v / 2‖ ≤ 2 * B * δ
    have hν := (norm_le_pi_norm q.1 v).trans
      ((le_max_left ‖q.1‖ ‖q.2‖).trans hquad)
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num [Complex.norm_natCast]]
    linarith only [hν, mul_nonneg hB hδ]
  · rw [← NNReal.coe_le_coe]
    change ‖q.2 va‖ ≤ 2 * B * δ
    have hv := (norm_le_pi_norm q.2 va).trans
      ((le_max_right ‖q.1‖ ‖q.2‖).trans hquad)
    linarith only [hv, mul_nonneg hB hδ]
  · rw [← NNReal.coe_le_coe]
    change ‖(l : ℂ)‖ ≤ 2 * B * δ
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hquart

set_option backward.isDefEq.respectTransparency false in
/-- The same compensated initial kernel supplies the sampled interaction at
every input scale, in both the ordinary and enlarged degree norms. The
ratio bound is on the reference recursion. The enlarged-degree
bound includes every scale beyond the torus stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledF54InputBudget_of_uniformHistory
    (C Cvac : JetFlowConstants)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (B decay : ℝ) (hB : 1 ≤ B) (hdecay : 0 ≤ decay)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (Hflow : SourceCriticalHistory)
    (quarticLimit δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hε : 2 * B * δ ≤ min C.ε₀ Cvac.ε₀)
    (hflow : ∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
      |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - quarticLimit| ≤
        B * δ * (((2 : ℝ) ^ (-decay)) ^ j))
    (hlim : |quarticLimit| ≤ B * δ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (phase : (n : ℕ) → (Fin (n + 2) → JetLeg) → Fin (n + 1) → AddChar Γ ℂ)
    (hphase : ∀ n a i x, ‖phase n a i x‖ = 1) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let Dh := criticalHalfCutoff D
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory Hflow ζ)
    letI := jetF54SamplingKernel D
    let G := sourceRGIntegration D g
    let s := infraredScale D.shell
    let K (C : JetFlowConstants) :=
      3 * C.cS + C.C₁ * (C.CLoc * (2 * B)) ^ 2 + C.CLoc * (2 * B)
    (∀ j, 0 < R.Z j) →
    (∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ B * δ ^ 2) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) →
    (∀ j, SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j)) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      C.κ C.ρ (s 0) ≤ ENNReal.ofReal (3 * C.cS * δ) →
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      Cvac.κ Cvac.ρ (s 0) ≤ ENNReal.ofReal (3 * Cvac.cS * δ) →
    (∀ J, JetFlowTheorem1StatementWithSampling C (fun j => sourceRGShellPairing D (g j))
      D.shell A V J (2 * B * δ) δ) ∧
    ∀ j,
      (G.flowInput D.shell A V j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (K C * δ) ∧
      (G.flowInput D.shell A V j).normAt C.κ ((5 / 4 : ℝ) * C.ρ) (s j) ≤ ENNReal.ofReal (K Cvac * δ) := by
  intro R ζ Dh g A G s K hZ hratio hshell hshellVac htrim htrimVac
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hδε : δ ≤ 2 * B * δ := by
    exact (one_mul δ).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) hδ)
  have hδsq : δ ^ 2 ≤ δ := by nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have hζ (j : ℕ) : ‖A.normalization j - 1‖ ≤ 2 * B * δ := by
    change ‖ζ j - 1‖ ≤ _
    rw [show ζ j = _ from lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (hratio j).trans ((mul_le_mul_of_nonneg_left hδsq hB₀).trans
      (mul_le_mul_of_nonneg_right (by linarith) hδ))
  have hlocal (j : ℕ) : ((A.localCoefficients j).magnitude : ℝ) ≤ 2 * B * δ :=
    sampledOuterHistory_magnitude_le Hflow quarticLimit B decay δ hB₀ hdecay hδ hflow hlim ζ j
  have htheorem J := lastMode_chartwiseF54Flow_of_initialAndShellBounds C hcalc D g A V J
    (2 * B * δ) δ hδ hδε (hε.trans (min_le_left _ _))
    (fun j _ => hshell j) (fun j _ => hζ j) (fun j _ => hlocal j) htrim
  have htheoremVac J := lastMode_chartwiseF54Flow_of_initialAndShellBounds Cvac hcalcVac D g A V J
    (2 * B * δ) δ hδ hδε (hε.trans (min_le_right _ _))
    (fun j _ => hshellVac j) (fun j _ => hζ j) (fun j _ => hlocal j) htrimVac
  refine ⟨htheorem, fun j => ⟨?_, ?_⟩⟩
  · exact (lastMode_sampledIncomingChart_le_of_theoremOne C D (fun k => sourceRGShellPairing D (g k))
      A V Γ phase hphase j δ (2 * B) hδ hδ₁ (by positivity) (htheorem j)
      (fun k _ => hlocal k) j (Nat.le_succ j) C.κ C.ρ C.κ_pos.le
      (zero_lt_one.trans_le C.rho_ge_one) le_rfl le_rfl).1
  · exact (lastMode_sampledIncomingChart_le_of_theoremOne Cvac D (fun k => sourceRGShellPairing D (g k))
      A V Γ phase hphase j δ (2 * B) hδ hδ₁ (by positivity) (htheoremVac j)
      (fun k _ => hlocal k) j (Nat.le_succ j) C.κ ((5 / 4 : ℝ) * C.ρ) C.κ_pos.le
      (by positivity [zero_lt_one.trans_le C.rho_ge_one]) hκ.ge hρ).1

end TiltedIsing.Impl.Transfer

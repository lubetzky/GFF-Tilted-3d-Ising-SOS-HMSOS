-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasHmarkSum
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent

/-! # The all-sector absolute budget of the marked gas at the interface

Eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`] and the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]:
for every finite set `W` of reference faces, the sum of the absolute weights of all configurations of the corrected
gas (components and marks) whose footprints lie in `W` is at most `exp((5 δ_t + ε^I_{t-δ_t}) |W|)`,
`δ_t = ‖U‖ e^{-c t}`, `ε^I_s = C e^{-s/64}`.

Proof: `GasData.absWeight_tsum_le` with the premise `hmark` from `interfaceMarkedGas_hmark` (`ρ = 5 δ_t |W|`,
`e_B = δ_t E_B`) and the premise `hcomp` from `interfaceGasFamilies_weightSum_le` at the shifted temperature
`t - δ_t` together with `interfacePositiveBudget_prop`: indeed `|cw_t(B)| e^{e_B} = e^{-(t-δ_t) E_B}`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)

/-- **The all-sector absolute budget of the corrected marked gas** (`eq:interface-perturbed-all-sector-absolute-budget`,
with the absolute constant `5` in place of `3`).  There are `C_b > 0` and `t₀` such that for all `t ≥ t₀`, every
geometry parameter `β`, every tiling `M` in the local-embedding regime and every finite set `Wf` of reference
faces, the sum of `|weight|` over the configurations with all footprints in `Wf` is at most
`exp((5 δ_t + C_b e^{-(t-δ_t)/64}) |Wf|)`, `δ_t = ‖U‖ e^{-c t}`. -/
theorem interfaceMarkedGas_absBudget :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ t : ℝ, t₀ ≤ t → ∀ (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (Wf : Finset (InterfaceFaceOf n Θ₁ Θ₂)),
      ∑' c : (interfaceMarkedGasData U hn M β t).Config,
          (if (∀ o ∈ c.support, ∀ f ∈ (interfaceMarkedGasData U hn M β t).foot o, f ∈ Wf) then
            (interfaceMarkedGasData U hn M β t).absWeight c else 0) ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * t)) +
          interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t))) * (Wf.card : ℝ))) := by
  classical
  obtain ⟨Cb, tb, hCb, hbud⟩ := interfacePositiveBudget_prop
  refine ⟨Cb, max (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)) (tb + U.normC), hCb, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn M Wf
  have htU : U.threshold ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
  have ht4 : 4 * (C₀ : ℝ) * Real.log 3 ≤ t :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
  have htb : tb + U.normC ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 ≤ t := U.threshold_pos.le.trans htU
  have hδ0 : 0 ≤ U.normC * Real.exp (-U.normc * t) := mul_nonneg U.normC_pos.le (Real.exp_pos _).le
  have hδle : U.normC * Real.exp (-U.normc * t) ≤ U.normC := by
    have : Real.exp (-U.normc * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [U.normc_pos])
    nlinarith [U.normC_pos]
  have ht' : tb ≤ t - U.normC * Real.exp (-U.normc * t) := by linarith
  have hrate : 0 ≤ interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t)) :=
    mul_nonneg hCb.le (Real.exp_pos _).le
  have hcomp : ∑' 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
        (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ Wf) 𝒳},
      ∏ B ∈ 𝒳.1, (ENNReal.ofReal |(interfaceMarkedGasData U hn M β t).cw B| *
        ENNReal.ofReal (Real.exp ((U.normC * Real.exp (-U.normc * t)) *
          interfaceExpandedComponentExcess M B.1))) ≤
      ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate Cb
        (t - U.normC * Real.exp (-U.normc * t)) * (Wf.card : ℝ))) := by
    have hpos := hbud (t - U.normC * Real.exp (-U.normc * t)) ht' n Θ₁ Θ₂
      (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)
    have hW := hpos.1 (Wf.filter fun q => q ∈ interfaceQuotientFaces n Θ₁ Θ₂
      (interfaceReferenceSurface M).1) (by
        intro q hq
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2)
    have hfam := interfaceGasFamilies_weightSum_le U hn M β t
      (t - U.normC * Real.exp (-U.normc * t)) Wf
    have heq : ∀ 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
        (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ Wf) 𝒳},
        ∏ B ∈ 𝒳.1, (ENNReal.ofReal |(interfaceMarkedGasData U hn M β t).cw B| *
          ENNReal.ofReal (Real.exp ((U.normC * Real.exp (-U.normc * t)) *
            interfaceExpandedComponentExcess M B.1))) =
        ∏ B ∈ 𝒳.1, ENNReal.ofReal (Real.exp (-(t - U.normC * Real.exp (-U.normc * t)) *
          interfaceExpandedComponentExcess M B.1)) := by
      intro 𝒳
      refine Finset.prod_congr rfl fun B _ => ?_
      show ENNReal.ofReal |Real.exp (-t * interfaceExpandedComponentExcess M B.1)| * _ = _
      rw [abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    calc _ = ∑' 𝒳 : {𝒳 : Finset (InterfaceGasComp M) //
            (interfaceMarkedGasData U hn M β t).GoodFamily (fun q => q ∈ Wf) 𝒳},
          ∏ B ∈ 𝒳.1, ENNReal.ofReal (Real.exp (-(t - U.normC * Real.exp (-U.normc * t)) *
            interfaceExpandedComponentExcess M B.1)) := tsum_congr heq
      _ ≤ _ := hfam
      _ ≤ _ := hW
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_filter_le _ _) hrate))
  have key := GasData.absWeight_tsum_le (interfaceMarkedGasData U hn M β t) (fun q => q ∈ Wf)
    ((U.normC * Real.exp (-U.normc * t)) * (5 * (Wf.card : ℝ)))
    (interfacePositiveBudgetRate Cb (t - U.normC * Real.exp (-U.normc * t)) * (Wf.card : ℝ))
    (fun B => (U.normC * Real.exp (-U.normc * t)) * interfaceExpandedComponentExcess M B.1)
    (fun B => mul_nonneg hδ0 (interfaceExpandedComponentExcess_nonneg M B.1))
    (fun 𝒳 hg => interfaceMarkedGas_hmark U hn M β t htU ht4 Wf 𝒳 hg) hcomp
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine tsum_congr fun c => ?_
    congr
  · refine congrArg ENNReal.ofReal (congrArg Real.exp ?_)
    ring

end

end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: eq. (4.15) [`eq:interface-perturbed-all-sector-absolute-budget`], the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`].
* `interfaceMarkedGas_absBudget U`: `∃ C_b t₀, 0 < C_b ∧ ∀ t ≥ t₀, ∀ β {n Θ₁ Θ₂} (hn : 3 ≤ n) (M) (Wf : Finset faces)`,
  `∑'_{configurations c with all footprints in Wf} |weight c| ≤ exp((5 δ_t + C_b e^{-(t-δ_t)/64}) |Wf|)`,
  `δ_t = ‖U‖ e^{-c t}` (`U.normC`, `U.normc`).  Quantifier order: the perturbation `U` is fixed first; constants
  `C_b, t₀` depend only on `U` (through `U.threshold`, `U.normC`, `C_0`, and the absolute constant of
  `interfacePositiveBudget_prop`); `t ≥ t₀` is the weight temperature and `β` is the geometry parameter of the
  enlargement, which does not enter the bound (the footprints enter only through the sets `Wf`).
  The source's `3 δ_t` is `5 δ_t` here (absolute constant), and `ε^I_{t-δ_t}` is `C_b e^{-(t-δ_t)/64}`.
  No premise beyond the displayed. PROVEN.
-/

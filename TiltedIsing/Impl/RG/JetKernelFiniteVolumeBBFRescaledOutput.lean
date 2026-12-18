-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartDatum
public import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import Mathlib.Tactic

/-! # Half-scale chart norm of a normalized selected row -/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Restore the physical output powers after computing the actual signed
contraction in unit Gram coordinates. The surviving gauge is undone
before the half-scale chart is encoded. -/
noncomputable def finiteVolumeBBFRescaledOutput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (ρ s cΓ : ℝ) (ζ : ℂ) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) : ℂ :=
  (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
    (∏ j, finiteVolumeBBFLegGauge Γ twist (α j.succ).1 (x j))⁻¹ *
    (((ρ ^ (2 * q + (n + 2)) * (Real.sqrt s) ^ (2 * q + (n + 2)) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)⁻¹ *
    jetKernelOneStepNormalizedContraction a g K α (Fin.cons 0 x)

set_option backward.isDefEq.respectTransparency false in
/-- The primitive signed datum norm bounds the concrete half-scale chart.
The half-scale spatial weight only decreases, so the estimate
uses the original full spatial reserve. -/
theorem finiteVolumeBBFRescaledOutput_chart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (htwist : ∀ w x, ‖twist w x‖ = 1)
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    ‖finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
      (finiteVolumeBBFRescaledOutput Γ twist ρ s cΓ ζ a g K)‖ ≤
    jetKernelOneStepDatumNorm a g K
      (fun _ x => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x) 0
      (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ (n + 2) * (Real.sqrt cΓ / ρ) ^ (2 * q)) := by
  rw [finiteVolumeJetChartOfDegree_norm, jetKernelOneStepDatumNorm, tsum_fintype,
    Fintype.sum_prod_type]
  let Q := Q[Γ]
  let e : (Fin (n + 1) → Q) ≃ {x : Fin (n + 2) → Q // x 0 = 0} :=
    { toFun := fun x => ⟨Fin.cons 0 x, rfl⟩
      invFun := fun x => Fin.tail x.val
      left_inv := by intro x; simp
      right_inv := fun x => Subtype.ext (by
        change Fin.cons 0 (Fin.tail x.val) = x.val
        exact (congrArg (fun v => Fin.cons v (Fin.tail x.val)) x.property.symm).trans
          (Fin.cons_self_tail x.val)) }
  apply Finset.sum_le_sum
  intro α _
  rw [← e.sum_comp]
  apply Finset.sum_le_sum
  intro x _
  let f := n + 2
  let J := jetKernelOneStepNormalizedContraction a g K α (Fin.cons 0 x)
  let W (t : ℝ) := finiteVolumeJetBBFPositionWeight Γ κ t (Fin.cons 0 x)
  let c := (((ρ ^ (2 * q + f) * (Real.sqrt s) ^ (2 * q + f) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α)
  have hc : c ≠ 0 := by
    dsimp [c]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hg : (((cΓ * s : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (inv_ne_zero hg)))
      (pow_ne_zero _ hsc)
  let z := c⁻¹ * J
  have hz : c * z = J := by dsimp [z]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hpos : 0 ≤ finiteVolumeJetDiameter Γ (Fin.cons 0 x) := NNReal.coe_nonneg _
  have hspatial : W (s / 2) ≤ W s := by
    unfold W finiteVolumeJetBBFPositionWeight
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith) hpos)) hκ
  obtain ⟨k, hk⟩ := heven
  have hf : f = 2 * k := by dsimp [f]; omega
  have hhalf : f / 2 = k := by omega
  have hbound := jetKernelOneStep_engineering_jet_le (r + 1) q k (jetWordOrder α)
    ρ s cΓ ζ z hρ hs hcΓ hζ
  rw [← hf] at hbound
  change _ ≤ _ * (s ^ 2)⁻¹ * ‖c * z‖ at hbound
  rw [hz, ← hhalf] at hbound
  have hn : ‖finiteVolumeBBFRescaledOutput Γ twist ρ s cΓ ζ a g K α x‖ =
      ‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖ := by
    simp only [finiteVolumeBBFRescaledOutput, norm_mul, norm_inv, norm_prod,
      finiteVolumeBBFLegGauge_norm Γ twist htwist, Finset.prod_const_one, inv_one, one_mul,
      z, c, J, f, mul_assoc]
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ f * (Real.sqrt cΓ / ρ) ^ (2 * q)
  rw [hn]
  simp only [finiteVolumeJetChartWeight]
  change (ρ ^ f * (s / 2) ^ (((n : ℝ) + 2) / 2 - 2) / (f.factorial : ℝ) *
    ((s / 2) ^ jetWordOrder α * W (s / 2))) *
      (‖((r + 1).factorial : ℂ)⁻¹‖ * ‖ζ⁻¹ ^ (f / 2)‖ * ‖z‖) ≤
    C * ((s ^ 2)⁻¹ * W s) * (‖J‖ / (f.factorial : ℝ))
  have hcast : (f : ℝ) = (n : ℝ) + 2 := by simp [f]
  rw [← hcast]
  calc
    _ = (W (s / 2) / (f.factorial : ℝ)) *
        ((ρ ^ f * (s / 2) ^ ((f : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (f / 2)‖ *
          ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α * ‖z‖) := by ring
    _ ≤ (W s / (f.factorial : ℝ)) * (C * (s ^ 2)⁻¹ * ‖J‖) :=
      mul_le_mul (div_le_div_of_nonneg_right hspatial (by positivity)) hbound
        (by positivity) (by dsimp [W, finiteVolumeJetBBFPositionWeight]; positivity)
    _ = _ := by ring

/-- Place a nonconstant normalized selected output in its own degree
of the same half-scale quotient chart. -/
noncomputable def finiteVolumeBBFRescaledDatumChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    {r q n : ℕ} (hn : 2 ≤ n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) : FiniteVolumeJetChart Γ := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact finiteVolumeJetChartOfDegree Γ κ ρ (s / 2) hρ (by positivity) n
        (finiteVolumeBBFRescaledOutput Γ twist ρ s cΓ ζ a g K)

theorem finiteVolumeBBFRescaledDatumChart_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (htwist : ∀ w x, ‖twist w x‖ = 1)
    (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ) :
    ‖finiteVolumeBBFRescaledDatumChart Γ twist κ ρ s cΓ hρ hs ζ hn a g K‖ ≤
    jetKernelOneStepDatumNorm a g K
      (fun _ x => (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x)
      ⟨0, by omega⟩ (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ n * (Real.sqrt cΓ / ρ) ^ (2 * q)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      exact finiteVolumeBBFRescaledOutput_chart_norm_le Γ twist htwist
        κ ρ s cΓ hκ hρ hs hcΓ ζ hζ heven a g K

end TiltedIsing.Impl.RG

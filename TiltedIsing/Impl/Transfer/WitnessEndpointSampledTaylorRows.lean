-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowDerivatives
public import TiltedIsing.Impl.RG.JetKernelTaylorRow
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTaylorGauge
import TiltedIsing.Impl.RG.JetKernelSampledLowTaylor
import Mathlib.Tactic

/-! # The two sampled derivative rows of a localized marked bilinear -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

variable [JetSamplingKernel]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Moving both fields of the bilinear to the
fixed insertion anchor leaves a sum of two first-derivative sampling
rows. Both legs may start away from the anchor. Each row differentiates
one leg and keeps the original order of the two factors. -/
theorem witnessEndpoint_sampledBilinearTaylor_at
    {R : ℝ} {α β : Fin 4} (φ : JetLowFunction R α) (ψ : JetLowFunction R β)
    (D : InfraredShellData) (k : ℕ) (hvalid : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (x : ℂ) (z w : ℤ × ℤ) :
    let asComplex (v : ℤ × ℤ) : ℂ := ⟨(v.1 : ℝ), (v.2 : ℝ)⟩
    let Dφ (y : ℤ × ℤ) := (φ.directional (asComplex z)).value (x + asComplex y)
    let Dψ (y : ℤ × ℤ) := (ψ.directional (asComplex w)).value (x + asComplex y)
    φ.value (x + asComplex z) * ψ.value (x + asComplex w) - φ.value x * ψ.value x =
      (∑' y, jetTaylorSampling D k 1 z y * Dφ y) * ψ.value (x + asComplex w) +
      φ.value x * (∑' y, jetTaylorSampling D k 1 w y * Dψ y) := by
  intro asComplex Dφ Dψ
  have hz := φ.sampled_taylor_first_at D k hvalid hR hchart x z
  have hw := ψ.sampled_taylor_first_at D k hvalid hR hchart x w
  change (∑' y, jetTaylorSampling D k 1 z y * Dφ y) =
    φ.value (x + asComplex z) - φ.value x at hz
  change (∑' y, jetTaylorSampling D k 1 w y * Dψ y) =
    ψ.value (x + asComplex w) - ψ.value x at hw
  rw [hz, hw]
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The sampled spatial row of either derivative
branch costs only one scaled displacement. The absolute estimate
retains the anchored spatial weight. Its constants precede the shell
and both relative positions. -/
theorem witnessEndpoint_sampledBilinearTaylor_row_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ (z : Fin 2 → ℤ × ℤ) (i : Fin 2),
      let s := infraredScale D k
      let x : RGAnchoredPositionTuple 2 := ⟨Fin.cons 0 z, rfl⟩
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (s * ‖rgIntegerDisplacement (z i)‖) *
          (ENNReal.ofReal (jetPositionWeight κ s (jetTaylorOutput x i.succ y)) *
            ‖jetTaylorSampling D k 1 (z i) y‖ₑ)) ≤
        ENNReal.ofReal (B * (s * ‖rgIntegerDisplacement (z i)‖) * jetPositionWeight κ s x.val) := by
  obtain ⟨B, c, hB, hc, hrow⟩ := jetTaylorSampling_output_mass_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro D k hvalid κ hκ hκc z i s x
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hd : 0 ≤ s * ‖rgIntegerDisplacement (z i)‖ := mul_nonneg hs (norm_nonneg _)
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right (hrow D k hvalid κ hκ hκc 2 x i.succ 1) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hd]
  congr 1
  ring

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. On the finite quotient the same weighted
absolute bound holds for each folded derivative branch. The fold
uses the charged phase of the actual shifted grid, and the quotient
diameter is bounded by the diameter of the sampled lifted word. -/
theorem witnessEndpoint_sampledBilinearTaylorQuotientRow_le :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
        (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w y, ‖τ w y‖ = 1) →
      ∀ (α : Fin 4) (z : Fin 2 → ℤ × ℤ) (i : Fin 2),
      let s := infraredScale D k
      let x : RGAnchoredPositionTuple 2 := ⟨Fin.cons 0 z, rfl⟩
      let out (b : Q[Γ]) : Fin 3 → Q[Γ] := Fin.cons 0 (fun l =>
        if l = i then b else if l.val < i.val then 0 else (z l : Q[Γ]))
      (∑ b, ENNReal.ofReal (s * ‖rgIntegerDisplacement (z i)‖) *
        (ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out b)))) *
          ‖witnessEndpointSampledTaylorQuotientRow D k Γ τ α (z i) b‖ₑ)) ≤
        ENNReal.ofReal (B * (s * ‖rgIntegerDisplacement (z i)‖) * jetPositionWeight κ s x.val) := by
  obtain ⟨B, c, hB, hc, hrow⟩ := witnessEndpoint_sampledBilinearTaylor_row_le
  refine ⟨B, c, hB, hc, ?_⟩
  intro D k hvalid κ hκ hκc Γ _ τ hτ α z i s x out
  let W (b : Q[Γ]) := ENNReal.ofReal (s * ‖rgIntegerDisplacement (z i)‖) *
    ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out b))))
  have hfold := witnessEndpoint_sampledTaylorQuotientRow_mass_le D k Γ τ hτ α (z i) W
  simp only [W, mul_assoc] at hfold
  refine hfold.trans ?_
  refine le_trans ?_ (hrow D k hvalid κ hκ hκc z i)
  apply ENNReal.tsum_le_tsum
  intro y
  have hy : out (y : Q[Γ]) = fun l => (jetTaylorOutput x i.succ y l : Q[Γ]) := by
    funext l
    fin_cases i <;> fin_cases l <;> simp [out, jetTaylorOutput, x]
    all_goals
      rw [show (2 : Fin 3) = (1 : Fin 2).succ by decide]
      simp only [Fin.cons_succ]
      simp
  have hdiam := finiteVolumeJetDiameter_le_lift Γ (jetTaylorOutput x i.succ y)
  rw [← hy] at hdiam
  have hs : 0 ≤ s := (div_pos D.dStar.property (by positivity)).le
  have hw : Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (out (y : Q[Γ])))) ≤
      jetPositionWeight κ s (jetTaylorOutput x i.succ y) := by
    unfold jetPositionWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)) hκ)
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw) _) _

end TiltedIsing.Impl.Transfer

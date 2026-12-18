-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUniformF54Budget
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # Sampled line and Gram bounds after the bare contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledAbsorbed_pairing_scale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (s c r : ℝ) (a : ℂ) (l m : JetLeg × Q[Γ]) :
    finiteVolumeJetBBFUnitPairing Γ τ (fun ν q => a * g ν q) s (r * c) l m =
      (a / (r : ℂ)) * finiteVolumeJetBBFUnitPairing Γ τ g s c l m := by
  have h (ν : Fin 2) (z : Q[Γ]) :
      finiteVolumeJetGaugeShell Γ (τ ν) (fun q => a * g ν q) ν l.1.2 m.1.2 z =
        a * finiteVolumeJetGaugeShell Γ (τ ν) (g ν) ν l.1.2 m.1.2 z := by
    unfold finiteVolumeJetGaugeShell jetFiniteVolumeShellJet jetShellJetSymbol
    simp only [show ∀ x y z : ℂ, x * (a * y) * z = a * (x * y * z) by intros; ring,
      ← Finset.mul_sum]
    ring
  simp only [finiteVolumeJetBBFUnitPairing]
  split_ifs
  · rw [h, show (r * c) * s ^ (l.1.2.order + m.1.2.order) =
      r * (c * s ^ (l.1.2.order + m.1.2.order)) by ring,
      Complex.ofReal_mul, mul_inv_rev, div_eq_mul_inv]
    ring
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- On the post-bare prefix, the shell at step `j` is the physical
 successor shell in the incoming field units. A factor `5 / 4` in
the Gram cost covers the change of units, leaving the same normalized
line constant and the reserves for the marked iteration (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMatchedDispersion.sampledAbsorbedBudget_of_f54
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (H cstar : ℝ) (C : JetFlowConstants)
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
    let cGram := (5 / 4 : ℝ) * C.cΓ
    let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ))
    Real.sqrt cGram / C.ρ ≤ 1 / 16 ∧
    ∀ j < J,
      let s := infraredScale D.shell (j + 1)
      let P := finiteVolumeJetBBFUnitPairing Γ τ (G j) s (cGram * s)
      ‖t j / (Real.sqrt 2 : ℝ)‖ + Real.sqrt cGram / C.ρ ≤ 3 / 4 ∧
      (∀ ν q, adaptedInfraredCutoff D (j + 1) q = 0 → G j ν q = 0) ∧
      (∀ l m, (∑' x, ‖P (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ (C.κ / 2) s x) ≤
        (C.c₁ / C.cΓ) / s ^ 2) ∧
      ∃ A B : JetLeg × Q[Γ] → E,
        (∀ l m, P l m = ⟪A l, B m⟫_ℂ) ∧ (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
  intro Γ D Z g t τ G cGram E
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hcost : Real.sqrt cGram / C.ρ ≤ 9 / 320 := by
    rw [show cGram = (5 / 4 : ℝ) * C.cΓ from rfl, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
      mul_div_assoc]
    have hsq : Real.sqrt (5 / 4 : ℝ) ≤ 5 / 4 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
    have h := mul_le_mul_of_nonneg_right hsq
      (div_nonneg (Real.sqrt_nonneg C.cΓ) hρ.le)
    linarith [C.gram_reserve]
  refine ⟨hcost.trans (by norm_num), ?_⟩
  intro j hj s P
  have hz₀ := M.bulk.referenceNormalization_pos j
  have hz₁ := M.bulk.referenceNormalization_pos (j + 1)
  have hε : C.ε₀ ≤ 1 / 96 := C.epsilon_le.trans (min_le_left _ _)
  have hsmall := (hbudget.2.1 j).1
  change ‖(Z (j + 1) : ℂ) / (Z j : ℂ) - 1‖ ≤ C.ε₀ at hsmall
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hsmall
  have hratio : (95 / 96 : ℝ) ≤ Z (j + 1) / Z j := by linarith [(abs_le.mp hsmall).1]
  have hq : Z j / Z (j + 1) ≤ 96 / 95 := by
    rw [← inv_div]
    exact ((inv_le_inv₀ (div_pos hz₁ hz₀) (by norm_num : (0 : ℝ) < 95 / 96)).mpr hratio).trans_eq
      (by norm_num)
  have ht : ‖t j‖ ^ 2 = Z j / Z (j + 1) := by
    change ‖(Real.sqrt (Z j / Z (j + 1)) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg hz₀.le hz₁.le)]
  have hcarry : ‖t j / (Real.sqrt 2 : ℝ)‖ ≤ 18 / 25 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [div_pow, ht, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hq]
  let a := t j ^ 2 / (5 / 4 : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    have hden : ‖(5 / 4 : ℂ)‖ = 5 / 4 := by
      rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    dsimp only [a]
    rw [norm_div, norm_pow, ht, hden]
    linarith only [hq]
  let P₀ := finiteVolumeJetBBFUnitPairing Γ τ (g (j + 1)) s (C.cΓ * s)
  have hP (l m) : P l m = a * P₀ l m := by
    change finiteVolumeJetBBFUnitPairing Γ τ _ s (cGram * s) l m = _
    rw [show cGram * s = (5 / 4 : ℝ) * (C.cΓ * s) by dsimp [cGram]; ring,
      sampledAbsorbed_pairing_scale]
    rw [show ((5 / 4 : ℝ) : ℂ) = (5 / 4 : ℂ) by norm_num]
  obtain ⟨_, _, _, hline, A, B, hAB, hA, hB⟩ := hbudget.2.2 T hT θ hθ J hstop (j + 1) hj
  refine ⟨by linarith only [hcarry, hcost], ?_, ?_, A, fun m => a • B m, ?_, hA, ?_⟩
  · intro ν q hq
    have hq' := adaptedCutoff_eq_zero_at_succ D (j + 1) q hq
    change t j ^ 2 * criticalAbsorbedShell (criticalHalfCutoff D) j (Z j) _ false ν q = 0
    rw [criticalAbsorbedShell_halfCutoff]
    simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff, hq, hq']
  · intro l m
    refine le_trans ?_ (hline l m)
    simp only [tsum_fintype, hP, norm_mul]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) ha) (Real.exp_nonneg _)
  · intro l m
    rw [hP, inner_smul_right, ← hAB]
  · intro m
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hB m)).trans ha

end TiltedIsing.Impl.Transfer

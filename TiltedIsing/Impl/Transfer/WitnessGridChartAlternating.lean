-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartDegree
import Mathlib.Tactic

/-! # Exterior projection on the finite-volume weighted jet chart -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The exterior average decreases the weighted row norm. -/
theorem witnessGridAlternatingRows_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (R : FiniteVolumeJetRows Γ) :
    finiteVolumeJetRowNorm Γ (fun n => finiteVolumeBBFAlternatingRow Γ τ (R n)) κ ρ s ≤
      finiteVolumeJetRowNorm Γ R κ ρ s := by
  classical
  simp only [finiteVolumeJetRowNorm_eq_chart_sum Γ _ κ ρ s hρ hs, ENNReal.tsum_sigma',
    tsum_fintype, Fintype.sum_prod_type]
  apply ENNReal.tsum_le_tsum
  intro n
  let b := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial
  let w (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :=
    s ^ jetWordOrder a * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x)
  have hw (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) : 0 ≤ w a x :=
    mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsum (F : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
      (∑ a, ∑ x, ENNReal.ofReal (finiteVolumeJetChartWeight Γ κ ρ s ⟨n, a, x⟩ * ‖F a x‖)) =
        ENNReal.ofReal (b * ∑ a, ∑ x, w a x * ‖F a x‖) := by
    simp_rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
      (fun a _ => Finset.sum_nonneg (fun x _ => mul_nonneg hb (mul_nonneg (hw a x) (norm_nonneg (F a x))))),
      ENNReal.ofReal_sum_of_nonneg
        (fun x _ => mul_nonneg hb (mul_nonneg (hw _ x) (norm_nonneg (F _ x))))]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro x _
    exact congrArg ENNReal.ofReal (mul_assoc b (w a x) ‖F a x‖)
  rw [hsum, hsum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (finiteVolumeBBFAlternatingRow_weighted_le Γ τ hτ κ s hs.le (R n)) hb)

/-- The exterior average of decoded rows is additive. -/
theorem witnessGridAlternatingRow_add
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (u v : FiniteVolumeJetChart Γ) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (u + v) n) a x =
      finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n) a x +
      finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s v n) a x := by
  simp only [finiteVolumeBBFAlternatingRow, finiteVolumeJetChartDecode,
    lp.coeFn_add, Pi.add_apply, add_div, mul_add, Finset.sum_add_distrib]

/-- The exterior average of decoded rows commutes with scalar multiplication. -/
theorem witnessGridAlternatingRow_smul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (c : ℂ) (u : FiniteVolumeJetChart Γ) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
    finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (c • u) n) a x =
      c * finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n) a x := by
  simp only [finiteVolumeBBFAlternatingRow, finiteVolumeJetChartDecode, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm c]
  apply congrArg (((n + 2).factorial : ℂ)⁻¹ * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [div_eq_mul_inv]
  ring

/-- Project each ordered degree to its exterior average in the same
quotient gauge. Unit twists make the projection contractive. -/
@[expose] noncomputable def witnessGridChartAlternating
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    FiniteVolumeJetChart Γ →L[ℂ] FiniteVolumeJetChart Γ := by
  let V := FiniteVolumeJetChart Γ
  let R (u : V) : FiniteVolumeJetRows Γ :=
    fun n => finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n)
  have hr (u : V) : finiteVolumeJetRowNorm Γ (R u) κ ρ s ≤ ENNReal.ofReal ‖u‖ :=
    (witnessGridAlternatingRows_norm_le Γ τ hτ κ ρ s hρ hs _).trans_eq
      (finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u)
  let T (u : V) := finiteVolumeJetChartEncode Γ κ ρ s hρ hs (R u)
    ((hr u).trans_lt ENNReal.ofReal_lt_top)
  let A : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := by
        intro u v
        apply Subtype.ext
        funext i
        obtain ⟨n, a, x⟩ := i
        change _ * R (u + v) n a x = _ * R u n a x + _ * R v n a x
        rw [show R (u + v) n a x = _ from witnessGridAlternatingRow_add Γ τ κ ρ s u v n a x, mul_add]
      map_smul' := by
        intro c u
        apply Subtype.ext
        funext i
        obtain ⟨n, a, x⟩ := i
        change _ * R (c • u) n a x = c * (_ * R u n a x)
        rw [show R (c • u) n a x = _ from witnessGridAlternatingRow_smul Γ τ κ ρ s c u n a x, mul_left_comm] }
  refine A.mkContinuous 1 (fun u => ?_)
  have h := hr u
  rw [← finiteVolumeJetChartDecode_encode Γ κ ρ s hρ hs (R u)
    ((hr u).trans_lt ENNReal.ofReal_lt_top), finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs] at h
  rw [one_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

/-- Decoding the projected chart gives the exterior average of the
decoded ordered coefficients, at every positive degree. -/
theorem witnessGridChartAlternating_decode
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (u : FiniteVolumeJetChart Γ) :
    finiteVolumeJetChartDecode Γ κ ρ s (witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs u) =
      fun n => finiteVolumeBBFAlternatingRow Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u n) := by
  simp only [witnessGridChartAlternating, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, finiteVolumeJetChartDecode_encode]

/-- Exterior projection preserves a winding bound on ordered chart differences. -/
theorem witnessGridChartAlternating_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (u : FiniteVolumeJetChart Γ) :
    ‖witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs u‖ ≤ ‖u‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg u),
    ← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs,
    witnessGridChartAlternating_decode,
    ← finiteVolumeJetChartDecode_norm Γ κ ρ s hρ hs u]
  exact witnessGridAlternatingRows_norm_le Γ τ hτ κ ρ s hρ hs _

end TiltedIsing.Impl.Transfer

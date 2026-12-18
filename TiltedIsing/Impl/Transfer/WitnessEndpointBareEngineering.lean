-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareUnitRows
import TiltedIsing.Impl.RG.JetKernelOneStepEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Half-scale physical weight of the signed endpoint datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Restore the outgoing jet normalization for one retained coefficient
of the actual signed bare block. Its physical half-scale weight is
controlled by the anchored unit mass with the usual branching
factor, field normalization, and internal Gram cost (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareSelectedHalfScale_le
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) (κ ρ s cΓ : ℝ) (hκ : 0 ≤ κ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (anchor : Q[Γ]) (α : Fin a.external → JetLeg) (x : Fin a.external → Q[Γ]) (z : ℂ) :
    let F := (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
    let W (t : ℝ) := finiteVolumeJetBBFPositionWeight Γ κ t (Fin.cons anchor x)
    (ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (a.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
      (s / 2) ^ jetWordOrder α * W (s / 2) * ‖F⁻¹ * z‖ ≤
      (4 / ((r + 1).factorial : ℝ) *
        (1 / Real.sqrt (2 * ‖ζ‖)) ^ a.external * (Real.sqrt cΓ / ρ) ^ (2 * a.pairs)) *
        ((s ^ 2)⁻¹ * W s * ‖z‖) := by
  intro F W
  have hproduct : F =
      ((ρ ^ (2 * a.pairs + a.external) *
        (Real.sqrt s) ^ (2 * a.pairs + a.external) : ℝ) : ℂ) *
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α := by
    dsimp only [F]
    rw [a.input_scalar_product ρ s, two_mul]
  have hF : F ≠ 0 := by
    rw [hproduct]
    exact mul_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity))
      (pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')))))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
  obtain ⟨k, hk⟩ := a.external_even
  have hdegree : 2 * k = a.external := by omega
  have hhalf : a.external / 2 = k := by omega
  have h := jetKernelOneStep_engineering_jet_le (r + 1) a.pairs k (jetWordOrder α)
    ρ s cΓ ζ (F⁻¹ * z) hρ hs hcΓ hζ
  rw [hdegree, ← hhalf, ← hproduct, mul_inv_cancel_left₀ hF] at h
  have hW : W (s / 2) ≤ W s := by
    unfold W finiteVolumeJetBBFPositionWeight
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg _))) hκ
  have hh : 0 ≤ W (s / 2) := (Real.exp_pos _).le
  let C := 4 / ((r + 1).factorial : ℝ) *
    (1 / Real.sqrt (2 * ‖ζ‖)) ^ a.external * (Real.sqrt cΓ / ρ) ^ (2 * a.pairs)
  have hnon : 0 ≤ C * (s ^ 2)⁻¹ * ‖z‖ := by
    dsimp only [C]
    positivity
  let A := (ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (a.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) *
    (s / 2) ^ jetWordOrder α
  calc
    _ = (A * ‖F⁻¹ * z‖) * W (s / 2) := by dsimp only [A]; ring
    _ ≤ (C * (s ^ 2)⁻¹ * ‖z‖) * W s := mul_le_mul h hW hh hnon
    _ = _ := by ring

end TiltedIsing.Impl.Transfer

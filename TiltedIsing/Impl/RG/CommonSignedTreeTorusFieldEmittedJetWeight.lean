-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # The outgoing Fourier jets consume the spatial coefficient weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- On a slow momentum box each emitted Fourier jet pays its derivative
power at the native scale. The remaining multiplier is bounded by one
constant per emitted leg, including all second-order jet labels. -/
theorem emittedField_jetMultiplier_norm_le_of_slowBox
    {n : ℕ} (a : Fin n → JetLeg) (q : Fin n → ℝ × ℝ)
    {s D : ℝ} (hs : 0 < s) (hD : 1 ≤ D)
    (h : ∀ i j, |jetMomentumCoordinate (q i) j| ≤ D*s) :
    ‖jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) q‖ ≤ D^(2*n) * s^jetWordOrder a := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hWord : jetWordOrder a ≤ 2*n := by
    unfold jetWordOrder
    calc
      _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun i _ => (a i).2.property
      _ = _ := by simp [mul_comm]
  have hMul : ‖jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) q‖ ≤
      (D*s)^jetWordOrder a := by
    unfold jetWordMultiplier jetWordOrder
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      jetLegMultiplier_norm_le_of_coordinates (a i).1 (a i).2 (q i) (D*s) (h i)
  rw [mul_pow] at hMul
  exact hMul.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hWord) (pow_nonneg hs.le _))

/-- A fixed emitted Fourier word can spend its jet weight in a
coordinate readout. Unit phases, and any additional factor of norm
at most one, preserve absolute summability and the same scale
exponent. -/
theorem emittedField_jetReadout_mass_le_of_scaledMass
    {I : Type*} {n : ℕ} (a : Fin n → JetLeg) (q : Fin n → ℝ × ℝ)
    {s D C decay : ℝ} (hs : 0 < s) (hD : 1 ≤ D) (hC : 0 ≤ C) (hDecay : 0 ≤ decay)
    (hBox : ∀ i j, |jetMomentumCoordinate (q i) j| ≤ D*s)
    (phase row : I → ℂ) (hPhase : ∀ u, ‖phase u‖ ≤ 1)
    (M : I → ℝ) (hDom : ∀ u, ‖row u‖ ≤ M u)
    (hM : Summable (fun u => (s^jetWordOrder a / (n.factorial : ℝ)) * M u))
    (hBound : (∑' u, (s^jetWordOrder a / (n.factorial : ℝ)) * M u) ≤
      C^(2+n) / (Real.sqrt s)^n * decay) :
    let read u := (jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) q / (n.factorial : ℂ)) *
      phase u * row u
    Summable (fun u => ‖read u‖) ∧
      (∑' u, ‖read u‖) ≤ (D^2*C)^(2+n) / (Real.sqrt s)^n * decay := by
  intro read
  let scale := s^jetWordOrder a / (n.factorial : ℝ)
  let A := D^(2*n)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA : 0 ≤ A := by unfold A; positivity
  have hScale : 0 ≤ scale := by unfold scale; positivity
  have hCoeff : ‖jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) q / (n.factorial : ℂ)‖ ≤
      A*scale := by
    rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (emittedField_jetMultiplier_norm_le_of_slowBox a q hs hD hBox)
      (by positivity)
  have hPt (u : I) : ‖read u‖ ≤ A*(scale*M u) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (norm_nonneg (jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) q / (n.factorial : ℂ))) (hPhase u))
      (norm_nonneg (row u))
    simp only [read,norm_mul]
    exact h.trans ((mul_le_mul hCoeff (hDom u) (norm_nonneg _) (mul_nonneg hA hScale)).trans_eq
      (mul_assoc _ _ _))
  have hS := (hM.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hPt
  refine ⟨hS,(hS.tsum_le_tsum hPt (hM.mul_left A)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hBound hA).trans ?_
  have hPow : A ≤ (D^2)^(2+n) := by
    unfold A
    rw [← pow_mul]
    exact pow_le_pow_right₀ hD (by omega)
  rw [mul_pow]
  calc
    _ ≤ (D^2)^(2+n) * (C^(2+n) / (Real.sqrt s)^n * decay) :=
      mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3


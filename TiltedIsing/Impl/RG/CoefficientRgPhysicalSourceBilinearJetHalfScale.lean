-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPhysicalSplit
import Mathlib.Tactic

/-! # Half-scale mass of the contracted positive-order source jets -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The inverse area contributes a factor four when the scale is halved.
The jet powers decrease while the spatial exponential is retained. Field
normalization and the arity factorial are constant on the output degree
(eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawNormalizedHalfScaleMass_le_of_anchoredJetMass
    {n : ℕ} {κ s ρ B : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ)
    (ζ c : ℂ) (K : SourceRGRawKernel) :
    let X := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let input (u : X) := sourceAnchoredAreaWeight κ s 0 u.2 *
      (s ^ jetWordOrder u.1 * ‖K n u.1 u.2‖) / (n.factorial : ℝ)
    let output (u : X) := (ρ * Real.sqrt (s / 2)) ^ n *
      (4 * sourceAnchoredAreaWeight κ s 0 u.2) * (s / 2) ^ jetWordOrder u.1 *
      ‖sourceRGRawNormalize ζ K n u.1 u.2 * c‖ / (n.factorial : ℝ)
    Summable input → (∑' u, input u) ≤ B →
      Summable output ∧ (∑' u, output u) ≤
        4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2) * ‖c‖ * B := by
  intro X input output hinput hB
  have ht : 0 ≤ s / 2 := by positivity
  let A := 4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2) * ‖c‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hle (u : X) : output u ≤ A * input u := by
    have hpow : (s / 2) ^ jetWordOrder u.1 ≤ s ^ jetWordOrder u.1 :=
      pow_le_pow_left₀ ht (by linarith) _
    dsimp only [output, input, A, sourceAnchoredAreaWeight, sourceRGRawNormalize]
    rw [norm_mul, norm_mul, norm_pow, ← mul_assoc (4 : ℝ)]
    calc
      _ ≤ (ρ * Real.sqrt (s / 2)) ^ n *
          (4 * (s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons 0 u.2)) *
          s ^ jetWordOrder u.1 *
          (‖ζ⁻¹‖ ^ (n / 2) * ‖K n u.1 u.2‖ * ‖c‖) / (n.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hpow
        exact mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (Real.exp_nonneg _))
      _ = _ := by ring
  have hmajor := hinput.mul_left A
  have hout := hmajor.of_nonneg_of_le (fun u => by
    unfold output sourceAnchoredAreaWeight jetPositionWeight
    positivity) hle
  refine ⟨hout, (hout.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB hA

/-- For the actual signed color contraction of the positive-order
correction, the old-scale tree majorant also controls the normalized
outgoing mass including the branching factorial
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearJetCorrection_halfScale_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, 0 ≤ N i) (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (ζ : ℂ) :
    let a := d.family
    let n := d.external
    let J := Function.update U root (sourceRGRawSector
      (sourceRGRawBilinearJetCorrection d root order U))
    let F := sourceRGRawColorContraction g (r + 1) d J
    let mass (z : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 z.2) *
        (s / 2) ^ jetWordOrder z.1 *
        ‖sourceRGRawNormalize ζ F n z.1 z.2 * ((r + 1).factorial : ℂ)⁻¹‖ /
          (n.factorial : ℝ)
    Summable mass ∧ (∑' z, mass z) ≤
      (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
        (((r + 1).factorial : ℝ)⁻¹ / (∏ i, ((a.words i).length.factorial : ℝ))) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (d.pairs - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  intro a n J F mass
  obtain ⟨hs, hB⟩ := d.bilinearJetCorrection_jetTotal_le_of_shellControl
    G hb root order pivot U N hN hInputs
  have h := sourceRGRawNormalizedHalfScaleMass_le_of_anchoredJetMass
    (n := n) G.scale_pos hρ ζ ((r + 1).factorial : ℂ)⁻¹ F hs hB
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [norm_inv (((r + 1).factorial : ℂ)), Complex.norm_natCast]
  ring

end TiltedIsing.Impl.RG

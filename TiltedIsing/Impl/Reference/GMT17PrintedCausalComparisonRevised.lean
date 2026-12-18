-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGateRevised
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonRegressionsRevised
import Mathlib.Tactic

/-! # Causal guard induction and outgoing division in the units -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Run the weighted causal induction on the physical Taylor history while
testing raw quartic errors and the outgoing increment in canonical units
(Lemma 5.23 [`lem:reference-localization-comparison`]). The input bounds are uniform in the prefix and the
quartic keeps its own outgoing divisor on each side. -/
theorem printedCausalComparisonV2_of_readoutBounds
    (D : AdaptedInfraredCutoffData) (u : ℕ → ℝ) (J : ℕ) (ell z : ℕ → ℝ)
    {e g A C Q K M : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hg : 0 < g) (hg₁ : g ≤ 1 / 2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hsmall : 2 * A * e < g / 2)
    (hcontract : C * e^2 * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹ ≤ 1 / 2)
    (hz : z 0 = 0)
    (hread : let Δ := |D.A.toLinearEquiv.toLinearMap.det|
      let t : ℕ → ℝ := fun k => Δ * u k
      let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
      let raw w j := canonicalReferenceRawQuartic D t w j / (Δ : ℂ)
      let feedback j := ∑ k ∈ Finset.range j, memory (3 / 4) j k * |ρ (k + 1) - z (k + 1)|
      (∀ k ≤ J + 1, |ρ k| ≤ g / 2) ∧
      ∀ j ≤ J, (∀ k ≤ j, |z k| < g) →
        |ρ (j + 1) - z (j + 1)| ≤ A * e * memory (1 / 2) j 0 + C * e^2 * feedback j ∧
        ‖raw z j - (ell (j + 1) : ℂ) / 4‖ ≤ Q * e^2 * memory (1 / 2) j 0 ∧
        ‖raw ρ j - raw z j‖ ≤ K * e^2 * feedback j ∧
        ‖(ell (j + 1) : ℂ) / 4‖ ≤ M * e) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u k
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    (∀ k ≤ J + 1, |z k| < g) ∧
    ∀ j ≤ J, |ρ (j + 1) - z (j + 1)| ≤ 2 * A * e * memory (1 / 2) j 0 ∧
      |normalizedPureReferenceBeta D t j / Δ -
        (ell (j + 1) / (1 + z (j + 1))^2 - 4 * u j) / 4| ≤
        (4 * (Q + 2 * K * A * (1 - (2 : ℝ)^(-(1 / 4 : ℝ)))⁻¹) + 32 * M * A) *
          e^2 * memory (1 / 2) j 0 := by
  intro Δ t ρ
  have hΔ : 0 < Δ := abs_pos.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let raw (w : ℕ → ℝ) (j : ℕ) := canonicalReferenceRawQuartic D t w j / (Δ : ℂ)
  have hscale (w : ℕ → ℝ) (j : ℕ) :
      (Δ : ℂ) * raw w j = canonicalReferenceRawQuartic D t w j := by
    dsimp only [raw]
    rw [mul_comm, div_mul_cancel₀ _ hΔc]
  have hnorm (q : ℂ) : ‖(Δ : ℂ) * q‖ = Δ * ‖q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  have H := printedCausalComparison_of_readoutBounds D t J (fun k => Δ * ell k) z
    he he₁ hg hg₁ hA hC (mul_nonneg hΔ.le hQ) (mul_nonneg hΔ.le hK) (mul_nonneg hΔ.le hM)
    hsmall hcontract hz
  have hout := H ⟨hread.1, by
    intro j hj hguard
    obtain ⟨hS, hQj, hKj, hMj⟩ := hread.2 j hj hguard
    change ‖raw z j - (ell (j + 1) : ℂ) / 4‖ ≤ _ at hQj
    change ‖raw ρ j - raw z j‖ ≤ _ at hKj
    refine ⟨hS, ?_, ?_, ?_⟩
    · rw [← hscale z, Complex.ofReal_mul]
      rw [mul_div_assoc, ← mul_sub, hnorm]
      exact (mul_le_mul_of_nonneg_left hQj hΔ.le).trans_eq (by ring)
    · rw [← hscale ρ, ← hscale z, ← mul_sub, hnorm]
      exact (mul_le_mul_of_nonneg_left hKj hΔ.le).trans_eq (by ring)
    · rw [Complex.ofReal_mul, mul_div_assoc, hnorm]
      exact (mul_le_mul_of_nonneg_left hMj hΔ.le).trans_eq (by ring)⟩
  refine ⟨hout.1, fun j hj => ⟨(hout.2 j hj).1, ?_⟩⟩
  have h := (hout.2 j hj).2
  rw [← canonicalReferenceRawQuartic_beta] at h
  have hinc : Δ * (normalizedPureReferenceBeta D t j / Δ -
        (ell (j + 1) / (1 + z (j + 1))^2 - 4 * u j) / 4) =
      normalizedPureReferenceBeta D t j -
        ((Δ * ell (j + 1)) / (1 + z (j + 1))^2 - 4 * t j) / 4 := by
    rw [mul_sub, mul_comm Δ (_ / Δ), div_mul_cancel₀ _ hΔ.ne']
    dsimp only [t]
    ring
  rw [← hinc, abs_mul, abs_of_pos hΔ] at h
  exact (mul_le_mul_iff_right₀ hΔ).mp (h.trans_eq (by ring))

end TiltedIsing.Impl.Reference.GMT17Printed

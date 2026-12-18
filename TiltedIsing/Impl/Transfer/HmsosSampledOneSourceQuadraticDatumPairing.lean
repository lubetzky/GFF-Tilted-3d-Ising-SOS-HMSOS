-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredPairingFromFull
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticProjectionIdentity
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticBranchState
import Mathlib.Tactic

/-! # Centered pairing of a selected quadratic outgoing datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- A sampled quadratic representative pairs as the actual signed
centered marked contraction on the successor region. The causal
normalization and connected factorial are included, so this pairing
can be summed directly with the outgoing weighted coordinates
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceQuadraticDatum_centeredPairing_of_represents
    (D : AdaptedInfraredCutoffData) (j : ℕ) (g : JetKernelOneStepPairingData D.shell.p)
    (hcut : ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (V U : SourceRGRawKernel) (ζ : ℂ)
    (hU : ∀ n α x, (∑ l, jetKernelOneStepColorCharge (α l)) ≠ 0 → U n α x = 0)
    (raw : (Fin d.external → JetLeg) → (Fin d.external → ℤ × ℤ) → ℂ)
    (hraw : SourceRGBilinearOutgoingRepresents D j g d root order
      (Function.update (fun _ => V) root U) raw) :
    let C := sourceRGRawColorContraction g (r + 1) d
      (Function.update (fun _ => V) root (sourceRGRawMarginalRemainder U))
    let A := sourceRGRawNormalize ζ (fun n α x => ((r + 1).factorial : ℂ)⁻¹ * C n α x)
    let W := sourceRGRawNormalizedSector ζ raw
    (∀ k α, Summable (A (2 * k + 2) α)) →
    (∀ k α, Summable (W (2 * k + 2) α)) →
    HmsosSampledSourceCenteredPairingAt D (j + 1) A W := by
  intro C A W hA hW
  apply hmsosSampledSourceCenteredPairingAt_of_fullLowPairing D (j + 1) A W hA hW
  intro k R φ hR hφ
  have ht := sourceRGRawColorContraction_quadratic_eq_physicalWord g d root order V U hU
  let inputs := Function.update (fun _ => V) root U
  let K := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
    d.family g.value (Function.update (sourceRGRawMaskedInput d.family d.mask inputs) root
      (sourceRGRawPhysicalBilinearWord d root order inputs))
  have ht' : C = sourceRGRawSector K := ht
  let h (n : ℕ) (φ : JetLowFamily R n)
      (hφ : ∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D (j + 1)) :
      (∑ α, ∑' x, A n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l) := by
    by_cases hn : n = d.external
    · subst n
      have hp := (hraw φ hR hcut (fun l a => (hφ l a).mono fun q hq =>
        jetAdaptedLowRegion_antitone D (Nat.le_succ j) hq)).1
      change (((r + 1).factorial : ℂ)⁻¹ *
        (∑ α, ∑' x, K α x * ∏ l, φ.jetValue l (α l) (x l))) =
          ∑ α, ∑' x, raw α x * ∏ l, φ.jetValue l (α l) (x l) at hp
      simp only [A, W, ht', sourceRGRawNormalize, sourceRGRawNormalizedSector,
        sourceRGRawSector, dite_eq_left rfl, mul_assoc, tsum_mul_left, ← Finset.mul_sum]
      exact congrArg (ζ⁻¹ ^ (d.external / 2) * ·) hp
    · simp only [A, W, ht', sourceRGRawNormalize, sourceRGRawNormalizedSector,
        sourceRGRawSector, dite_eq_right hn, mul_zero, zero_mul, tsum_zero, Finset.sum_const_zero]
  exact h (2 * k + 2) φ hφ

end TiltedIsing.Impl.RG

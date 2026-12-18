-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceExactRows
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # Propagating the centered source representative -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Equality of the centered low-field pairings at an adapted scale,
with absolutely summable rows for every ordered outgoing word. -/
@[expose] def HmsosSampledSourceCenteredPairingAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) (U W : SourceRGRawKernel) : Prop :=
  ∀ (k : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * k + 2)), R ≤ Real.pi →
    (∀ i b, ∀ᵐ q ∂(φ i b).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
    let ψ := sourceRGRawOutgoingLowTest φ
    (∀ α, Summable (fun x => U (2 * k + 2) α x * ψ α x) ∧
      Summable (fun x => W (2 * k + 2) α x * ψ α x)) ∧
    (∑ α, ∑' x, U (2 * k + 2) α x * ψ α x) = ∑ α, ∑' x, W (2 * k + 2) α x * ψ α x

/-- The successor representative is the normalized carry plus the
signed contracted representative. On the new adapted test region the
carry uses the inclusion into the incoming region. The weighted
coordinate identity is inherited term by term (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredPairingAt_succ_of_contractedRepresentative
    (D : AdaptedInfraredCutoffData) (j : ℕ) (ζ : ℂ)
    (U R B W : SourceRGRawKernel)
    (hCarry : HmsosSampledSourceCenteredPairingAt D j U R)
    (hContract : HmsosSampledSourceCenteredPairingAt D (j + 1) B W)
    (κ ρ : ℝ) (carry contracted : SourceRGRawSourceSpace)
    (hcarryCoord : ∀ i, carry i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
        sourceRGRawNormalize ζ R (2 * i.1 + 2) i.2.1 i.2.2)
    (hcontractCoord : ∀ i, contracted i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
        W (2 * i.1 + 2) i.2.1 i.2.2) :
    let R' := sourceRGRawAdd (sourceRGRawNormalize ζ R) W
    let U' := sourceRGRawAdd (sourceRGRawNormalize ζ U) B
    HmsosSampledSourceCenteredPairingAt D (j + 1) U' R' ∧
    (∀ i, (carry + contracted) i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
        R' (2 * i.1 + 2) i.2.1 i.2.2) := by
  intro R' U'
  refine ⟨?_, fun i => ?_⟩
  · intro k r φ hr hφ ψ
    obtain ⟨hsC, hC⟩ := hCarry k φ hr fun i b => (hφ i b).mono
      (fun q hq => jetAdaptedLowRegion_antitone D (Nat.le_succ j) hq)
    obtain ⟨hsB, hB⟩ := hContract k φ hr hφ
    let c := ζ⁻¹ ^ ((2 * k + 2) / 2)
    have hlin (K L : SourceRGRawKernel) α x :
        sourceRGRawAdd (sourceRGRawNormalize ζ K) L (2 * k + 2) α x * ψ α x =
          c * (K (2 * k + 2) α x * ψ α x) + L (2 * k + 2) α x * ψ α x := by
      simp only [sourceRGRawAdd, sourceRGRawNormalize, add_mul, mul_assoc, c]
    have hsum (K L : SourceRGRawKernel) (α : Fin (2 * k + 2) → JetLeg)
        (hK : Summable (fun x => K (2 * k + 2) α x * ψ α x))
        (hL : Summable (fun x => L (2 * k + 2) α x * ψ α x)) :
        (∑' x, sourceRGRawAdd (sourceRGRawNormalize ζ K) L (2 * k + 2) α x * ψ α x) =
          c * (∑' x, K (2 * k + 2) α x * ψ α x) + ∑' x, L (2 * k + 2) α x * ψ α x := by
      simp_rw [hlin]
      rw [(hK.mul_left c).tsum_add hL, tsum_mul_left]
    refine ⟨fun α => ⟨?_, ?_⟩, ?_⟩
    · exact (((hsC α).1.mul_left c).add (hsB α).1).congr (fun x => (hlin U B α x).symm)
    · exact (((hsC α).2.mul_left c).add (hsB α).2).congr (fun x => (hlin R W α x).symm)
    change (∑ α, ∑' x, sourceRGRawAdd (sourceRGRawNormalize ζ U) B (2 * k + 2) α x * ψ α x) =
      ∑ α, ∑' x, sourceRGRawAdd (sourceRGRawNormalize ζ R) W (2 * k + 2) α x * ψ α x
    simp_rw [fun α => hsum U B α (hsC α).1 (hsB α).1, fun α => hsum R W α (hsC α).2 (hsB α).2,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hC, hB]
  · simp only [lp.coeFn_add, Pi.add_apply, hcarryCoord, hcontractCoord, R', sourceRGRawAdd, mul_add]

end TiltedIsing.Impl.RG

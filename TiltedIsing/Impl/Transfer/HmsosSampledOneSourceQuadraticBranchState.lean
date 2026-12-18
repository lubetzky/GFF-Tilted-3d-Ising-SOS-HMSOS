-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceOutgoingState
import Mathlib.Tactic

/-! # Weighted states of the signed centered quadratic branches -/

public section

namespace TiltedIsing.Impl.RG

/-- The normalized outgoing sector before applying the source weight. -/
@[expose] noncomputable def sourceRGRawNormalizedSector
    {n : ℕ} (ζ : ℂ) (raw : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ) : SourceRGRawKernel :=
  sourceRGRawNormalize ζ (sourceRGRawSector raw)

/-- The signed series of centered representatives gives a weighted
column. Its coefficients are the sums of the weighted signed sectors,
including at the vanishing contact weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceQuadraticBranchState_of_seriesMass
    {A : Type*} (n k : A → ℕ) (hn : ∀ a, n a = 2 * k a + 2)
    (raw : (a : A) → (Fin (n a) → JetLeg) → (Fin (n a) → ℤ × ℤ) → ℂ)
    (ζ : ℂ) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let X (l : ℕ) := (Fin (2 * l + 2) → JetLeg) × (Fin (2 * l + 2) → ℤ × ℤ)
    let F (z : Σ a, X (k a)) := sourceRGBilinearOutgoingTerm (raw z.1) ζ κ ρ s (k z.1) z.2
    let W (i : SourceRGRawSourceIndex) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i
    let T (a : A) (i : SourceRGRawSourceIndex) :=
      (W i : ℂ) * sourceRGRawNormalizedSector ζ (raw a) (2 * i.1 + 2) i.2.1 i.2.2
    Summable F →
    ∃ v : SourceRGRawSourceSpace,
      ‖v‖ ≤ (∑' z, F z) ∧ ∀ i, v i = ∑' a, T a i := by
  intro X F W T hF
  obtain ⟨v, hv, hcoord, _⟩ :=
    hmsosSampledSourceOutgoingState_of_representativeMass n k hn raw ζ hκ hρ hs hF
  refine ⟨v, hv, fun i => ?_⟩
  rw [hcoord i, ← tsum_mul_left]
  rfl

end TiltedIsing.Impl.RG

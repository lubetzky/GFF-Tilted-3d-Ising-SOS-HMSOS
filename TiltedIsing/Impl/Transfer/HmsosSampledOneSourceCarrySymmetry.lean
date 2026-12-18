-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredRestoration
import Mathlib.Tactic

/-! # Exterior symmetry of the centered successor representative -/

public section

namespace TiltedIsing.Impl.RG

/-- The exterior sign and charge restriction are preserved by the
normalized carry and addition of the signed outgoing kernel. -/
theorem sourceRGRawExteriorField.normalize_add
    {R W : SourceRGRawKernel} (hR : SourceRGRawExteriorField R) (hW : SourceRGRawExteriorField W)
    (ζ : ℂ) : SourceRGRawExteriorField (sourceRGRawAdd (sourceRGRawNormalize ζ R) W) := by
  refine ⟨?_, ?_⟩
  · intro n α x π
    simp only [sourceRGRawAdd, sourceRGRawNormalize, hR.1 n α x π, hW.1 n α x π]
    ring
  · intro n α x h
    simp only [sourceRGRawAdd, sourceRGRawNormalize, hR.2 n α x h, hW.2 n α x h,
      mul_zero, add_zero]

/-- Exterior symmetry passes from each signed kernel to its sum.
Multiplication by the permutation sign commutes with the sum. -/
theorem sourceRGRawExteriorField.tsum {I : Type*} {R : I → SourceRGRawKernel}
    (hR : ∀ i, SourceRGRawExteriorField (R i)) :
    SourceRGRawExteriorField (fun n α x => ∑' i, R i n α x) := by
  refine ⟨?_, ?_⟩
  · intro n α x π
    simp_rw [fun i => (hR i).1 n α x π, tsum_mul_left]
  · intro n α x h
    simp_rw [fun i => (hR i).2 n α x h, tsum_zero]

/-- The low-test pairing, weighted coordinates, exterior symmetry and
positive even support all propagate across the same normalized carry
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceCenteredPairingAt_succ_of_exteriorContractedRepresentative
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
        W (2 * i.1 + 2) i.2.1 i.2.2)
    (hR : SourceRGRawExteriorField R) (hW : SourceRGRawExteriorField W)
    (hRdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, R n α x = 0)
    (hWdeg : ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, W n α x = 0) :
    let R' := sourceRGRawAdd (sourceRGRawNormalize ζ R) W
    let U' := sourceRGRawAdd (sourceRGRawNormalize ζ U) B
    HmsosSampledSourceCenteredPairingAt D (j + 1) U' R' ∧
    (∀ i, (carry + contracted) i =
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell (j + 1)) i : ℂ) *
        R' (2 * i.1 + 2) i.2.1 i.2.2) ∧
    SourceRGRawExteriorField R' ∧
    ∀ n, (∀ k, n ≠ 2 * k + 2) → ∀ α x, R' n α x = 0 := by
  intro R' U'
  obtain ⟨hPair, hCoord⟩ := hmsosSampledSourceCenteredPairingAt_succ_of_contractedRepresentative
    D j ζ U R B W hCarry hContract κ ρ carry contracted hcarryCoord hcontractCoord
  refine ⟨hPair, hCoord, sourceRGRawExteriorField.normalize_add hR hW ζ, fun n hn α x => ?_⟩
  simp only [R', sourceRGRawAdd, sourceRGRawNormalize, hRdeg n hn α x, hWdeg n hn α x,
    mul_zero, add_zero]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeMixedTestBudget
import Mathlib.Tactic

/-!
# Mixed derivative interchanges in actual initial child evaluations

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The test may depend on all the other child positions.
The integrands retain the child's own R, so derivatives here act on the
coupled cumulant and parent test before any child position is summed.
Pinned and freely summed endpoint anchors use one common raw-integrand
formula. The hypotheses concern individual integrands, not a contracted
amplitude or the desired dimensional vertex estimate.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The distinguished endpoint anchor is fixed at zero, while all other
endpoint anchors are summed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). Multiplication by this mask
lets both cases use the same absolutely convergent series. -/
@[expose] noncomputable def renormalizedAnchorMask (pinned : Bool)
    (a : ℤ × ℤ) : ℂ := if pinned && decide (a ≠ 0) then 0 else 1

/-- Rewriting the actual anchor operation as a masked series does not
need a convergence assumption. Convergence is proved separately before
interchanging it with any other series or derivative. -/
theorem renormalizedAnchorSum_eq_mask (pinned : Bool) (F : (ℤ × ℤ) → ℂ) :
    renormalizedAnchorSum pinned F = ∑' a, renormalizedAnchorMask pinned a * F a := by
  cases pinned
  · simp [renormalizedAnchorSum, renormalizedAnchorMask]
  · simp [renormalizedAnchorSum, renormalizedAnchorMask, ite_not]
    rfl

/-- The actual initial child's integrand as a function of arbitrary
remaining spatial parameters. It includes its endpoint kernel, its own
R subtraction, and the distinguished-anchor mask (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedInitialMixedIntegrand {E : Type*}
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool)
    (F : E → RenormalizedTest (k + 2))
    (z : (ℤ × ℤ) × RGAnchoredPositionTuple (k + 1)) (p : E) : ℂ :=
  renormalizedAnchorMask pinned z.1 *
    (V₀.coefficient (k + 2) α z.2.1 *
      renormalizedTestRemainder (k + 2) α (F p)
        (fun i => rgIntegerDisplacement (z.2.1 i + z.1)))

/-- Absolute convergence justifies flattening the actual child's anchor
and relative sums. In particular no iterated summation of a divergent
series is identified with a joint spatial contraction. -/
theorem renormalizedInitialEndpoint_eq_mixedSeries {E : Type*}
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool)
    (F : E → RenormalizedTest (k + 2)) (p : E)
    (hs : Summable (fun z => renormalizedInitialMixedIntegrand V₀ k α pinned F z p)) :
    renormalizedInitialEndpoint V₀ k α pinned (F p) =
      (Nat.factorial (k + 2) : ℂ)⁻¹ *
        ∑' z, renormalizedInitialMixedIntegrand V₀ k α pinned F z p := by
  unfold renormalizedInitialEndpoint
  rw [renormalizedAnchorSum_eq_mask, hs.tsum_prod]
  congr 1
  apply tsum_congr
  intro a
  simp only [renormalizedInitialMixedIntegrand, tsum_mul_left]

/-- All mixed spatial derivatives of the ACTUAL initial child evaluation
may be passed through its anchor and relative sums, up to any prescribed
finite order. The raw summable derivative envelopes imply convergence,
the endpoint budget, and the derivative identity simultaneously.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This is a child-interchange lemma, not the vertex
comparison or a dimensional short-memory estimate. -/
theorem renormalizedInitialEndpoint_mixedBudget {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool)
    (F : E → RenormalizedTest (k + 2)) (r : ℕ)
    (b : ℕ → (ℤ × ℤ) × RGAnchoredPositionTuple (k + 1) → ℝ)
    (hF : ∀ z, RenormalizedMixedTestBudget r (fun d => b d z)
      (renormalizedInitialMixedIntegrand V₀ k α pinned F z))
    (hb : ∀ d ≤ r, Summable (b d)) :
    RenormalizedMixedTestBudget r
      (fun d => (Nat.factorial (k + 2) : ℝ)⁻¹ * ∑' z, b d z)
      (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) ∧
    ∀ d ≤ r, ∀ p,
      Summable (fun z => ‖iteratedFDeriv ℝ d
        (renormalizedInitialMixedIntegrand V₀ k α pinned F z) p‖) ∧
      iteratedFDeriv ℝ d (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) p =
        (Nat.factorial (k + 2) : ℂ)⁻¹ •
          ∑' z, iteratedFDeriv ℝ d
            (renormalizedInitialMixedIntegrand V₀ k α pinned F z) p := by
  obtain ⟨hbudget, hjet⟩ := renormalizedMixedTestBudget_tsum r _ b hF hb
  have heq (p : E) : renormalizedInitialEndpoint V₀ k α pinned (F p) =
      (Nat.factorial (k + 2) : ℂ)⁻¹ *
        ∑' z, renormalizedInitialMixedIntegrand V₀ k α pinned F z p := by
    apply renormalizedInitialEndpoint_eq_mixedSeries
    have hz := (hjet 0 (Nat.zero_le r) p).1
    have hv : Summable (fun z =>
        ‖renormalizedInitialMixedIntegrand V₀ k α pinned F z p‖) := by
      simpa only [norm_iteratedFDeriv_zero] using hz
    exact hv.of_norm
  have heqfun : (fun p => renormalizedInitialEndpoint V₀ k α pinned (F p)) =
      fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ *
        ∑' z, renormalizedInitialMixedIntegrand V₀ k α pinned F z p := funext heq
  rw [heqfun]
  refine ⟨?_, ?_⟩
  · simpa only [norm_inv, Complex.norm_natCast] using
      hbudget.const_mul (Nat.factorial (k + 2) : ℂ)⁻¹
  · intro d hd p
    refine ⟨(hjet d hd p).1, ?_⟩
    change iteratedFDeriv ℝ d (fun p => (Nat.factorial (k + 2) : ℂ)⁻¹ •
      (∑' z, renormalizedInitialMixedIntegrand V₀ k α pinned F z p)) p = _
    rw [iteratedFDeriv_const_smul_apply'
      ((hbudget.smooth.of_le (by exact_mod_cast hd)).contDiffAt), (hjet d hd p).2]

end TiltedIsing.Impl.RG

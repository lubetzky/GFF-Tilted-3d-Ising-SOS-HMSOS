-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # History parameters in the abstract norm assembly

This module uses the literal costs
`a = (2 |ζ|)^(-1/2)`, `τ_* = sqrt(cΓ)/ρ`, `λ_* = c₁/cΓ`.
The contracted single-input reserve follows from the same branching
reserve and small normalization history, without a new smallness premise.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The small normalization history and the branching reserve imply the
`0.8` reserve of the single-input estimate. No additional upper bound
on the contracted-leg cost is needed. -/
theorem jetKernelOneStep_history_self_reserve_of_branching
    (ζ : ℂ) (ε τ : ℝ) (hε : ε ≤ (1 / 96 : ℝ))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1) :
    1 / Real.sqrt (2 * ‖ζ‖) + τ ≤ (4 / 5 : ℝ) := by
  have hb := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hb
  have hz : (95 / 96 : ℝ) ≤ ‖ζ‖ := by linarith
  have hs : (15 / 11 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hp : 0 < Real.sqrt (2 * ‖ζ‖) := by linarith
  have ha : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (11 / 15 : ℝ) :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  linarith

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The branching coefficient in the literal history parameters.
The primitive datum record supplies (G1), (G2), (W1)–(W2) and exact
occurrence-coordinate identities. No kernel norm inequality is a field.
The conclusion is the sum of actual signed, normalized datum norms,
with convergence and the exact constant. -/
theorem jetKernelOneStep_lemmaA_branching {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (ζ : ℂ) (c₁ cΓ ρ : ℝ)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hρ : 0 < ρ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ f, E f ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (D : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) → JetKernelOneStepSelections f e.val →
      JetKernelOneStepNormData L X H f e.val (fun i => A i (f i)) (c₁ / cΓ)) :
    Summable (fun f => ∑ e, ∑ S,
      (D f e S).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
    (∑' f, ∑ e, ∑ S, (D f e S).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * (c₁ / cΓ) ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' f, A i f :=
  jetKernelOneStep_abstract_branching_norm hs _ _ _
    (by positivity) (by positivity) (div_nonneg hc₁ hcΓ.le) hreserve A hA hAs E hE D

/-- Contracted `s=1` estimate with the same normalization history and
reserve as the branching part. The input mass is indexed by complete
degree `f+2`; `E` selects only subsets with at least two contracted legs. -/
theorem jetKernelOneStep_lemmaA_self
    (ζ : ℂ) (ε c₁ cΓ ρ : ℝ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hρ : 0 < ρ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (A : ℕ → ℝ) (hA : ∀ f, 0 ≤ A f) (hAs : Summable A)
    (E : ℕ → Finset ℕ) (hE : ∀ f, E f ⊆ Finset.range (f + 1))
    (D : (f : ℕ) → (c : {c // c ∈ E f}) →
      JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val) →
      JetKernelOneStepNormData L X H (fun _ : Fin 1 => f + 2)
        (fun _ => f - c.val) (fun _ => A f) (c₁ / cΓ)) :
    Summable (fun f => ∑ c, ∑ S,
      (D f c S).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
    (∑' f, ∑ c, ∑ S, (D f c S).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
      4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * ∑' f, A f :=
  jetKernelOneStep_abstract_self_norm _ _ _ (by positivity) (by positivity)
    (div_nonneg hc₁ hcΓ.le)
    (jetKernelOneStep_history_self_reserve_of_branching ζ ε _ hε hζ hreserve) A hA hAs E hE D

end TiltedIsing.Impl.RG

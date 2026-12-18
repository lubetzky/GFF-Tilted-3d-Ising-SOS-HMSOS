-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
import Mathlib.Tactic

/-!
# The numerical interface consumed by the flow

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. This is a proposition,
not a proof or an additional premise of a source-node declaration.
The canonical contraction realization and its shell/Gram estimates
are the obligation. `A r` indexes its r-input data; `J` indexes
only the contracted one-input data. The one-input identity/carry
datum is deliberately excluded from J.

Here `Cs` is the source constant sup_f binom(f,2) (0.8)^(f-2),
not a new factor per external leg. The factorial, normalization,
current spatial weight, and next-scale dimensional powers all stay
inside the displayed norms.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The exact two datum-summed norm inequalities
for fixed shell/Gram constants and a fixed normalization ratio.
The source's shell/Gram hypotheses concern the realization of C and S;
they are not replaced here by an asserted estimate for those operators. -/
@[expose] def JetKernel.OneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (A : ℕ → Type*) (J : Type*)
    (C : (r : ℕ) → A r → (Fin r → JetKernel p) → JetKernel p)
    (S : J → JetKernel p → JetKernel p) : Prop :=
  ‖ζ - 1‖ ≤ ε →
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (∀ r : ℕ, 2 ≤ r → ∀ V : Fin r → JetKernel p,
      (∑' a : A r,
        (((C r a V).smul ((Nat.factorial r : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
        ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ))) *
          (c₁ / cΓ) ^ (r - 1) * ((2 : ℝ) ^ r)⁻¹) *
            ∏ i, (V i).normAt κ ρ s) ∧
    (∀ V : JetKernel p,
      (∑' a : J, ((S a V).normalize ζ).pretrimNorm κ ρ s) ≤
        ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * V.normAt κ ρ s)

end TiltedIsing.Impl.RG

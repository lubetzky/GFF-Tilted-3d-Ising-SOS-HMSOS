-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowScalarBound
import Mathlib.Tactic

/-!
# Solution of the sharp irrelevant-flow scalar recurrence

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are scalar helpers:
the kernel recurrence is a separate obligation, never a premise added
to the source node. The forcing constant is exactly `4 cR lam`.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Absorb the mixed term without changing the coefficient of the carry. -/
theorem jetSharpScalar_step (u v q₀ cR Cs tau lam l : ℝ)
    (hcR : 0 ≤ cR) (hlam : 0 ≤ lam)
    (h : v ≤ (q₀ + 4 * cR * Cs * tau ^ 2) * u +
      2 * cR * lam * (l + u) ^ 2) :
    v ≤ (q₀ + 4 * cR * Cs * tau ^ 2 + 4 * cR * lam * u) * u +
      4 * cR * lam * l ^ 2 := by
  have hh := mul_nonneg (mul_nonneg hcR hlam) (sq_nonneg (l - u))
  nlinarith

/-- The sharp nonlinear recurrence has a uniform geometric solution,
with the initial norm and the quadratic local forcing kept separate.

`u` is the sequence of actual norms once the kernel step
is established; `q₀` is the carry factor; `cR,Cs,tau,lam` are the trimming,
self, reserve and branching constants; `l` is the local input bound;
`A` bounds the initial remainder. `hsmall` is precisely the scalar
absorption condition. All binders are universal. -/
theorem jetSharpScalar_bound_of_step (u : ℕ → ℝ) (q₀ cR Cs tau lam l A q : ℝ)
    (hu : ∀ h, 0 ≤ u h) (hcR : 0 ≤ cR) (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hsmall : q₀ + 4 * cR * Cs * tau ^ 2 +
      4 * cR * lam * (A + 4 * cR * lam * l ^ 2 / (1 - q)) ≤ q)
    (hinit : u 0 ≤ A)
    (hstep : ∀ h, u (h + 1) ≤ (q₀ + 4 * cR * Cs * tau ^ 2) * u h +
      2 * cR * lam * (l + u h) ^ 2) :
    ∀ h, u h ≤ q ^ h * A + 4 * cR * lam * l ^ 2 / (1 - q) := by
  apply jetFlowScalar_bound_of_step u q₀ (4 * cR * Cs * tau ^ 2)
    (4 * cR * lam) l A q hu (by positivity) hA hq hq1 hsmall hinit
  intro h
  exact jetSharpScalar_step _ _ _ _ _ _ _ _ hcR hlam (hstep h)

end TiltedIsing.Impl.RG

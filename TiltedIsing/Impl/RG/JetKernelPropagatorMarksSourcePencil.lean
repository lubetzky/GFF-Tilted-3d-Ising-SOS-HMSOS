-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksShell
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # The propagator pencil in the literal source recursion

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The Fourier pencil induces the affine pencil on
each differentiated shell pairing and changes one integration step.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The Fourier integrand for two fixed jet labels and one displacement. -/
@[expose] noncomputable def jetShellPairingIntegrand
    (f : Fin 2 → (ℝ × ℝ) → ℂ) (m m' : JetMultiIndex)
    (w : Fin 2) (x : ℤ × ℤ) (q : ℂ) : ℂ :=
  jetShellPhase (jetBlackLabel w) q (jetShellSite x) *
    (jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
      jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * jetShellInverseDensity 1 (f w) q)

/-- Fourier integration takes an affine perturbation of a multiplier to
the affine perturbation of every shell pairing, with the same parameter. -/
theorem sourceRGShellPairing_affine_of_integrable
    (D : AdaptedInfraredCutoffData) (f df : Fin 2 → (ℝ × ℝ) → ℂ) (θ : ℂ)
    (hf : ∀ m m' w x, Integrable (jetShellPairingIntegrand f m m' w x))
    (hdf : ∀ m m' w x, Integrable (jetShellPairingIntegrand df m m' w x)) :
    sourceRGShellPairing D (fun w q => f w q + θ * df w q) =
      (sourceRGShellPairing D f).perturb (sourceRGShellPairing D df) θ := by
  have h (m m' w x) :
      jetShellPairingIntegrand (fun w q => f w q + θ * df w q) m m' w x =
        fun q => jetShellPairingIntegrand f m m' w x q +
          θ * jetShellPairingIntegrand df m m' w x q := by
    funext q
    simp only [jetShellPairingIntegrand, jetShellInverseDensity]
    ring
  have hj (m m' w x) :
      jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (fun q => f w q + θ * df w q))
        m m' w x =
      jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (f w)) m m' w x +
        θ * jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (df w)) m m' w x := by
    change (∫ q, jetShellPairingIntegrand (fun w q => f w q + θ * df w q) m m' w x q) =
      (∫ q, jetShellPairingIntegrand f m m' w x q) +
        θ * (∫ q, jetShellPairingIntegrand df m m' w x q)
    rw [h, integral_add (hf _ _ _ _) ((hdf _ _ _ _).const_mul θ), integral_const_mul]
  suffices he : (sourceRGShellPairing D (fun w q => f w q + θ * df w q)).value =
      ((sourceRGShellPairing D f).perturb (sourceRGShellPairing D df) θ).value by
    generalize sourceRGShellPairing D (fun w q => f w q + θ * df w q) = g at *
    generalize (sourceRGShellPairing D f).perturb (sourceRGShellPairing D df) θ = g' at *
    cases g
    cases g'
    cases he
    rfl
  funext a b
  simp only [sourceRGShellPairing, JetKernelOneStepPairingData.perturb,
    jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
  split_ifs with hcolor
  · exact hj _ _ _ _
  · simp

/-- In the actual canonical cumulants, the Fourier perturbation is
the algebraic one-step pairing pencil at the marked scale. -/
theorem sourceRGIntegration_pencil_of_integrable
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (k : ℕ)
    (dg : Fin 2 → (ℝ × ℝ) → ℂ) (θ : ℂ)
    (hg : ∀ m m' w x, Integrable (jetShellPairingIntegrand (shells k) m m' w x))
    (hdg : ∀ m m' w x, Integrable (jetShellPairingIntegrand dg m m' w x)) :
    sourceRGIntegration D (sourceRGShellPencil shells k dg θ) =
      jetKernelCanonicalIntegration (fun j => if j = k then
        (sourceRGShellPairing D (shells k)).perturb (sourceRGShellPairing D dg) θ
      else sourceRGShellPairing D (shells j)) := by
  change jetKernelCanonicalIntegration (fun j =>
    sourceRGShellPairing D (sourceRGShellPencil shells k dg θ j)) = _
  apply congrArg jetKernelCanonicalIntegration
  funext j
  by_cases hj : j = k
  · subst j
    have he : sourceRGShellPencil shells k dg θ k = fun w q => shells k w q + θ * dg w q := by
      funext w q
      simp only [sourceRGShellPencil, ite_true]
    rw [if_pos rfl, he]
    exact sourceRGShellPairing_affine_of_integrable D (shells k) dg θ hg hdg
  · have he : sourceRGShellPencil shells k dg θ j = shells j := by
      funext w q
      simp only [sourceRGShellPencil, hj, ite_false, add_zero]
    rw [if_neg hj, he]

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `sourceRGShellPairing_affine_of_integrable`

```lean
theorem sourceRGShellPairing_affine_of_integrable
    (D : AdaptedInfraredCutoffData) (f df : Fin 2 → (ℝ × ℝ) → ℂ) (θ : ℂ)
    (hf : ∀ m m' w x, Integrable (jetShellPairingIntegrand f m m' w x))
    (hdf : ∀ m m' w x, Integrable (jetShellPairingIntegrand df m m' w x)) :
    sourceRGShellPairing D (fun w q => f w q + θ * df w q) =
      (sourceRGShellPairing D f).perturb (sourceRGShellPairing D df) θ
```

The actual Fourier jet integrands for both multipliers are integrable. The conclusion identifies the affine perturbation of all pairing entries.

### `sourceRGIntegration_pencil_of_integrable`

```lean
theorem sourceRGIntegration_pencil_of_integrable
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (k : ℕ)
    (dg : Fin 2 → (ℝ × ℝ) → ℂ) (θ : ℂ)
    (hg : ∀ m m' w x, Integrable (jetShellPairingIntegrand (shells k) m m' w x))
    (hdg : ∀ m m' w x, Integrable (jetShellPairingIntegrand dg m m' w x)) :
    sourceRGIntegration D (sourceRGShellPencil shells k dg θ) =
      jetKernelCanonicalIntegration (fun j => if j = k then
        (sourceRGShellPairing D (shells k)).perturb (sourceRGShellPairing D dg) θ
      else sourceRGShellPairing D (shells j))
```

The source perturbation is at shell `k`. Canonical integration uses the pairing perturbation at `k` and the original pairing at every other shell.
-/

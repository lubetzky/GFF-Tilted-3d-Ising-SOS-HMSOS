-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCutoffReality
public import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
public import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
import Mathlib.Tactic

/-! # Even real cutoffs and real first-integration transformations

Node `prop:infrared-input#even-real-cutoff-choice`, the proof of Proposition 5.16 [`prop:infrared-input`].
Complex numbers fixed by conjugation are exactly the embedded reals.
The fast and external kernels and finite matrices are the existing
first-integration objects, with no replacement kernel definitions.
-/

public section
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- At the same prescribed radius and liquid weights one may choose an
even real fast cutoff and an even real Gevrey external cutoff. Their
actual kernels and the actual finite patch transformations are real.
The final clause includes the normalized determinant factor, even when
its denominator is zero under Lean's total division convention. -/
theorem infraredEvenRealCutoffChoiceNode (D : FirstIntegrationCutoff) :
    ∃ E : FirstIntegrationCutoff, ∃ ζ : ℝ × ℝ → ℂ,
      E.weights = D.weights ∧ E.d = D.d ∧
      (∀ k, E.chi (-k) = E.chi k) ∧
      IsGevreyTwo ζ ∧
      Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 ∧
      (∀ q, ‖q‖ ≤ 1 → ζ q = 1) ∧
      (∀ q, ζ (-q) = ζ q ∧ conj (ζ q) = ζ q) ∧
      (∀ x, conj (firstIntegrationFastKernel E x) = firstIntegrationFastKernel E x) ∧
      (∀ (d : ℝ) (j : Fin 2) (x : ℤ × ℤ),
        conj (firstIntegrationExternalKernel E.weights ζ d j x) =
          firstIntegrationExternalKernel E.weights ζ d j x) ∧
      (∀ (n t : ℕ) (S : SelectedPatchSupport n t),
        (∀ i j, conj (selectedPatchMatrix S E.weights i j) = selectedPatchMatrix S E.weights i j) ∧
        conj (selectedPatchMatrix S E.weights).det = (selectedPatchMatrix S E.weights).det ∧
        ∀ a : ℝ, conj ((a : ℂ)/(selectedPatchMatrix S E.weights).det) =
          (a : ℂ)/(selectedPatchMatrix S E.weights).det) := by
  let ζ : ℝ × ℝ → ℂ := fun q => (infraredExternalCutoffProfile q : ℂ)
  have hζ : ∀ q, ζ (-q) = conj (ζ q) := by
    intro q
    simp [ζ,infraredExternalCutoffProfile_even]
  refine ⟨firstIntegrationEvenCutoff D,ζ,rfl,rfl,
    firstIntegrationEvenProfile_even D,
    isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo,
    infraredExternalCutoffProfile_support,?_,?_,
    firstIntegrationEvenFastKernel_real D,?_,?_⟩
  · intro q hq
    simp only [ζ,infraredExternalCutoffProfile_one q hq,Complex.ofReal_one]
  · intro q
    simp [ζ,infraredExternalCutoffProfile_even]
  · intro d j x
    exact firstIntegrationExternalKernel_real D.weights hζ d j x
  · intro n t S
    refine ⟨selectedPatchMatrix_real S D.weights,selectedPatchMatrix_det_real S D.weights,?_⟩
    intro a
    rw [map_div₀,Complex.conj_ofReal,selectedPatchMatrix_det_real]

end TiltedIsing.Impl.RG

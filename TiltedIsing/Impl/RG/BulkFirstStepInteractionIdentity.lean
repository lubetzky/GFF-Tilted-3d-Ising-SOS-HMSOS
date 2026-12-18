-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionIdentification
import Mathlib.Tactic

/-! # Separating the extensive constant in the actual Gaussian logarithm

The split on the right of eq. (5.7) [`eq:bulk-first-step`], Theorem 5.13 [`thm:bulk-first-step`].
The logarithm is the connected series whose analytic evaluation was
proved in `FirstSourcesWindowGaussian`; it is not a chosen inverse of exp.
The remaining-field integration and its gauge consequence are separate.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- The connected analytic branch of the finite-window effective action
in eq. (5.7) [`eq:bulk-first-step`] (Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def firstBulkWindowLog
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : Algebra d :=
  ∑' m, firstSourceOrdinaryLogCoefficient
    (firstSourceInteractionWindowGaussianMomentSeries L T D ζ radius c site J coefficient window) m

/-- The extensive scalar is the empty external-monomial coefficient of
the actual connected action (eq. (5.7) [`eq:bulk-first-step`]). -/
noncomputable def firstBulkWindowConstant
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : ℂ :=
  (monomialBasis d).coord ∅ (firstBulkWindowLog L T D ζ radius c site J coefficient window)

/-- The nonconstant part of the connected action (Theorem 5.13 [`thm:bulk-first-step`]).
No scalar term is silently included in this potential. -/
noncomputable def firstBulkWindowPotential
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) : Algebra d :=
  firstBulkWindowLog L T D ζ radius c site J coefficient window -
    firstBulkWindowConstant L T D ζ radius c site J coefficient window • 1

/-- Removing the scalar coefficient gives exactly zero constant term,
for the actual Grassmann action, including the zero-generator case. -/
theorem firstBulkWindowPotential_constant_eq_zero
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) :
    (monomialBasis d).coord ∅
      (firstBulkWindowPotential L T D ζ radius c site J coefficient window) = 0 := by
  simp [firstBulkWindowPotential,firstBulkWindowConstant,← monomialBasis_empty d]

set_option backward.isDefEq.respectTransparency false in
/-- The convergent actual connected series gives the finite-window fast
Gaussian identity with its extensive scalar and constant-free potential.
The summability premise is discharged by the kernel/source nodes; this
is an internal helper, not the whole finite-window source node. -/
theorem firstBulkWindowGaussian_identity_of_summable
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex)
    (hs : ∀ U, Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceCombinedWindowCoefficient L T D ζ radius c site
        (firstSourceFiniteInputMap J) coefficient (firstSourceInteractionBoundingWindow L T J window) i U‖)) :
    firstSourceInteractionWindowGaussianExponential L T D ζ radius c site J coefficient window =
      NormedSpace.exp
        (firstBulkWindowConstant L T D ζ radius c site J coefficient window • 1 +
          firstBulkWindowPotential L T D ζ radius c site J coefficient window) ∧
    (monomialBasis d).coord ∅
      (firstBulkWindowPotential L T D ζ radius c site J coefficient window) = 0 ∧
    firstBulkWindowConstant L T D ζ radius c site J coefficient window =
      ∑' i, firstSourceInteractionWindowCoefficient L T D ζ radius c site J coefficient window i ∅ := by
  obtain ⟨_,he⟩ := firstSourceInteractionWindowGaussian_exp_log_of_summable
    L T D ζ radius c site J coefficient window hs
  refine ⟨?_,firstBulkWindowPotential_constant_eq_zero L T D ζ radius c site J coefficient window,?_⟩
  · have hsplit : firstBulkWindowConstant L T D ζ radius c site J coefficient window • 1 +
        firstBulkWindowPotential L T D ζ radius c site J coefficient window =
        firstBulkWindowLog L T D ζ radius c site J coefficient window := by
      unfold firstBulkWindowPotential
      abel
    rw [hsplit]
    exact he.symm
  · exact firstSourceInteractionWindowGaussian_log_coordinate_of_summable
      L T D ζ radius c site J coefficient window hs ∅

end TiltedIsing.Impl.RG

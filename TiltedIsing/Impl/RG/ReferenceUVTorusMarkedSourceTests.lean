-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedCumulantReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedFourier
public import TiltedIsing.Impl.RG.ReferenceUVMarkedDensityTests
public import TiltedIsing.Impl.RG.ReferenceUVTwoMarkedCumulant
import Mathlib.Tactic

/-! # Tests with appended marked source positions -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The source positions appended to a fixed exterior sector. The
quotient projection here has no fermion character. -/
@[expose] def referenceUV_appendedSourcePositions {f q k : ℕ}
    (L : ℝ) (x : (Fin f ⊕ Fin (q+k)) → ℝ × ℝ) : Fin k → ReferenceUVSquareTorus L :=
  fun i => referenceUV_toSquareTorus L (x (.inr (Fin.natAdd q i)))

theorem referenceUV_appendedSourcePositions_measurable
    {f q k : ℕ} (L : ℝ) : Measurable (referenceUV_appendedSourcePositions (f := f) (q := q) (k := k) L) :=
  Measurable.of_eval fun i => (referenceUV_toSquareTorus_measurable L).comp
    (measurable_pi_apply (Sum.inr (Fin.natAdd q i)))

/-- Appending separated tests on the marked sources multiplies the
outgoing exterior test by exactly the product of the marked tests. -/
theorem referenceUV_exteriorCoefficientTest_appendSources
    {f q k d : ℕ} (L : ℝ) (u : Finset (Fin (2*d))) (β : Fin f → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ) (ψ : Fin k → ReferenceUVSquareTorus L → ℂ)
    (x : (Fin f ⊕ Fin (q+k)) → ℝ × ℝ) :
    let χ := Fin.addCases φ (fun i x => ψ i (referenceUV_toSquareTorus L x))
    let keep := fun i : Fin f ⊕ Fin q => x (i.map id (Fin.castAdd k))
    referenceUV_exteriorCoefficientTest u β Q χ x =
      (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) *
        referenceUV_exteriorCoefficientTest u β Q φ keep := by
  intro χ keep
  unfold referenceUV_exteriorCoefficientTest
  rw [Fin.prod_univ_add]
  simp only [χ, keep, Fin.addCases_left, Fin.addCases_right, referenceUV_appendedSourcePositions,
    Sum.map_inr, Sum.map_inl, id_eq]
  ring

end TiltedIsing.Impl.RG

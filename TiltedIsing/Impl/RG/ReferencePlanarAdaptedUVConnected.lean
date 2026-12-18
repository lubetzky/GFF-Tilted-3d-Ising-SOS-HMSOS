-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedUVBand
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedDiagonalTransport

/-! # Adapted ultraviolet connected coefficients

The finite Grassmann transport also applies to positive ultraviolet shell
indices. This finite-carrier identity is a step towards, but does not assert,
the continuum measure pushforward.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The fixed adapted field map transports every finite list of integer-indexed
shell covariances, at each connected coupling order. -/
theorem referencePlanar_integerShellSequence_connected {n : ℕ}
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (q : Fin n → ℝ × ℝ) (chirality : Fin n → Bool) (js : List ℤ)
    (V : TiltedIsing.Impl.Grassmann.Algebra n) (k : ℕ) :
    let b : Fin n → ℂ := fun i => ((infraredScale D.shell 0 : ℂ) *
      (if chirality i then Complex.I else -Complex.I))⁻¹
    let C : ℤ → Matrix (Fin n) (Fin n) ℂ := fun j => Matrix.of fun i l =>
      if i = l then referenceDensityShellProfilePropagator j (chirality i)
        (D.A ((infraredScale D.shell 0)⁻¹ • q i)) else 0
    let Cadapt : ℤ → Matrix (Fin n) (Fin n) ℂ := fun j => Matrix.of fun i l =>
      if i = l then (referencePlanar_adaptedIntegerShellCutoff D j (q i) : ℂ) /
        linearDispersion D.shell (if chirality i then 0 else 1) (q i) else 0
    diracSuccessiveConnectedCoefficient (js.map C)
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
        (fun i l => if i = l then b i else 0)
        (fun i l => if i = l then 1 else 0)) V) k =
    ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (fun i l => if i = l then b i else 0)
      (fun i l => if i = l then 1 else 0))
      (diracSuccessiveConnectedCoefficient (js.map Cadapt) V k) := by
  dsimp only
  rw [referencePlanar_connectedCoefficient_diagonal]
  congr 2
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro j hj
  ext i l
  by_cases h : i = l
  · subst l
    simp only [Matrix.of_apply, ↓reduceIte, mul_one]
    exact (referencePlanar_adapted_integerShellMultiplier D hχ j (q i) (chirality i)).symm
  · simp [h]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedDiagonalTransport
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedShellMultiplier
import Mathlib.Tactic

/-! # Adapted shell sequence

The fixed initial coordinate change applies to every infrared shell, with
the reference index `-j`. This is a multiplier identity; it does not by
itself identify the continuum endpoint.
-/

public section

namespace TiltedIsing.Impl.RG

/-- Every adapted shell numerator uses the same initial coordinate frame. -/
theorem referencePlanar_shellCutoff_adapted (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (j : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff D j q =
      referenceDensityShellProfileCutoff (-(j : ℤ))
        (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  unfold adaptedInfraredShellCutoff adaptedInfraredCutoff referenceDensityShellProfileCutoff
  rw [hχ]
  simp only [neg_neg, zpow_natCast, map_smul, ← mul_smul]
  have h₁ : (infraredScale D.shell j)⁻¹ =
      (2 : ℝ) ^ j * (infraredScale D.shell 0)⁻¹ := by
    simp [infraredScale, div_eq_mul_inv, mul_inv_rev]
  have h₂ : (infraredScale D.shell (j + 1))⁻¹ =
      (2 : ℝ) ^ (j + 1) * (infraredScale D.shell 0)⁻¹ := by
    simp [infraredScale, div_eq_mul_inv, mul_inv_rev]
  rw [h₁, h₂]
  congr 2 <;> simp [zpow_add₀, pow_succ, mul_comm, mul_left_comm]

/-- Each shell multiplier, including the chiral phase, uses the same
initial-scale field normalization. -/
theorem referencePlanar_shellMultiplier_adapted (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (j : ℕ) (q : ℝ × ℝ)
    (chirality : Bool) :
    (adaptedInfraredShellCutoff D j q : ℂ) /
        linearDispersion D.shell (if chirality then 0 else 1) q =
      ((infraredScale D.shell 0 : ℂ) *
        (if chirality then Complex.I else -Complex.I))⁻¹ *
        referenceDensityShellProfilePropagator (-(j : ℤ)) chirality
          (D.A ((infraredScale D.shell 0)⁻¹ • q)) := by
  let s := infraredScale D.shell 0
  have hs : s ≠ 0 := ne_of_gt (by simp [s, infraredScale, D.shell.dStar.property])
  have hA : D.A q = s • D.A (s⁻¹ • q) := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [referencePlanar_shellCutoff_adapted D hχ j q]
  cases chirality <;>
    simp only [Bool.false_eq_true, ↓reduceIte, referenceDensityShellProfilePropagator]
  · rw [(referencePlanar_adapted_linearDispersion D q).2, hA]
    have hd : referenceDensityShellDispersion false (s • D.A (s⁻¹ • q)) =
        (s : ℂ) * referenceDensityShellDispersion false (D.A (s⁻¹ • q)) := by
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
      ring
    rw [hd]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [(referencePlanar_adapted_linearDispersion D q).1, hA]
    have hd : referenceDensityShellDispersion true (s • D.A (s⁻¹ • q)) =
        (s : ℂ) * referenceDensityShellDispersion true (D.A (s⁻¹ • q)) := by
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
      ring
    rw [hd]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- An arbitrary finite sequence of diagonal shell covariances transports
through the same field map, at every connected coupling order. -/
theorem referencePlanar_shellSequence_connected {n : ℕ}
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (q : Fin n → ℝ × ℝ) (chirality : Fin n → Bool) (js : List ℕ)
    (V : TiltedIsing.Impl.Grassmann.Algebra n) (k : ℕ) :
    let b : Fin n → ℂ := fun i => ((infraredScale D.shell 0 : ℂ) *
      (if chirality i then Complex.I else -Complex.I))⁻¹
    let C : ℕ → Matrix (Fin n) (Fin n) ℂ := fun j => Matrix.of fun i l =>
      if i = l then referenceDensityShellProfilePropagator (-(j : ℤ)) (chirality i)
        (D.A ((infraredScale D.shell 0)⁻¹ • q i)) else 0
    let Cadapt : ℕ → Matrix (Fin n) (Fin n) ℂ := fun j => Matrix.of fun i l =>
      if i = l then (adaptedInfraredShellCutoff D j (q i) : ℂ) /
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
    exact (referencePlanar_shellMultiplier_adapted D hχ j (q i) (chirality i)).symm
  · simp [h]

end TiltedIsing.Impl.RG

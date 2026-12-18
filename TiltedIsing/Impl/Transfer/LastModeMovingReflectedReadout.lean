-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalConjugation
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalConjugation
import Mathlib.Tactic

/-! # Conjugate readout of the entire shifted-grid history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ComplexConjugate Classical

private theorem gridRestriction_conjugate {d m : ℕ} (e : Fin m → Fin d) (x : GeneratorSpace d) :
    lastModeGeneratorConjugation m (lastModeGridRestriction e x) =
      lastModeGridRestriction e (lastModeGeneratorConjugation d x) := by
  let b := Pi.basisFun ℂ (Fin (2 * d))
  have h (j : Fin (2 * d)) :
      lastModeGeneratorConjugation m (lastModeGridRestriction e (b j)) =
        lastModeGridRestriction e (b j) := by
    obtain ⟨i, rfl⟩ := (colorSumEquiv d).surjective j
    cases i with
    | inl i =>
      simp only [b, colorSumEquiv_inl, Pi.basisFun_apply]
      change lastModeGeneratorConjugation m (lastModeGridRestriction e (blackVector i)) =
        lastModeGridRestriction e (blackVector i)
      simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp [fieldConjugation_black]
    | inr i =>
      simp only [b, colorSumEquiv_inr, Pi.basisFun_apply]
      change lastModeGeneratorConjugation m (lastModeGridRestriction e (whiteVector i)) =
        lastModeGridRestriction e (whiteVector i)
      simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp [fieldConjugation_white]
  have hb (j : Fin (2 * d)) : lastModeGeneratorConjugation d (b j) = b j := by
    simpa only [b, Pi.basisFun_apply] using fieldConjugation_single j
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, map_smulₛₗ, h, hb]

private theorem diagonal_conjugate {d : ℕ} (a : Fin d → ℂ) :
    lastModeExteriorConjugation (lastModeGeneratorConjugation d)
        (bilinearForm d (Matrix.diagonal a)) =
      bilinearForm d (Matrix.diagonal fun i => conj (a i)) := by
  have he (f : Fin d → ℂ) :
      bilinearForm d (Matrix.diagonal f) = ∑ i, f i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [he, he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lastModeExteriorConjugation_smul]
  change _ • lastModeExteriorConjugation (lastModeGeneratorConjugation d)
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  rw [map_mul, lastModeExteriorConjugation_ι, lastModeExteriorConjugation_ι,
    fieldConjugation_black, fieldConjugation_white]
  rfl

/-- Conjugation of the unnormalized selected history, with the field
rescalings and the masked terminal multiplier retained. -/
theorem lastMode_selectedShellHistory_conj {d m : ℕ}
    (g a : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (v : Fin d → ℂ) (e : Fin m → Fin d) (scale : ℂ) (X : Algebra d) (J : ℕ) :
    let c (n : ℕ) := lastModeExteriorConjugation (lastModeGeneratorConjugation n)
    let moment (g a : ℕ → Fin d → ℂ) (t : ℕ → ℂ) (v : Fin d → ℂ) (scale : ℂ) (Y : Algebra d) :=
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id (scale • lastModeGridRestriction e)
        (witnessUnnormalizedShellHistory (fun j => Matrix.diagonal (g j)) (fun _ => LinearMap.id)
          (fun j => t j • LinearMap.id) (fun j => bilinearForm d (Matrix.diagonal (a j))) Y J)
    moment (fun j i => conj (g j i)) (fun j i => conj (a j i)) (fun j => conj (t j))
        (fun i => conj (v i)) (conj scale) (c d X) =
      c m (moment g a t v scale X) := by
  intro c moment
  let A j := bilinearForm d (Matrix.diagonal (a j))
  let C j := Matrix.diagonal (g j)
  let F : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
  let F' : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => conj (t j) • LinearMap.id
  have hdiag (u : Fin d → ℂ) :
      Matrix.diagonal (fun i => conj (u i)) = (Matrix.diagonal u).map conj := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hprefix (k : ℕ) :
      witnessUnnormalizedShellHistory (fun j => (C j).map conj) (fun _ => LinearMap.id) F'
          (fun j => c d (A j)) (c d X) k =
        c d (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) F A X k) := by
    induction k with
    | zero => rfl
    | succ j ih =>
      rw [witnessUnnormalizedShellHistory, witnessUnnormalizedShellHistory, ih,
        ← IsNilpotent.map_exp (show IsNilpotent (A j) from ⟨_, bilinearForm_pow_eq_zero _⟩)
          (c d), ← map_mul]
      apply lastModeShellMoment_conj
      intro x
      exact (lastModeGeneratorConjugation d).map_smulₛₗ (t j) x
  have hA : (fun j => bilinearForm d (Matrix.diagonal fun i => conj (a j i))) =
      fun j => c d (A j) := funext fun j => (diagonal_conjugate (a j)).symm
  have hC : (fun j => Matrix.diagonal fun i => conj (g j i)) =
      fun j => (C j).map conj := funext fun j => hdiag (g j)
  dsimp only [moment]
  rw [hA, hC, hdiag, hprefix]
  apply lastModeShellMoment_conj
  intro x
  rw [LinearMap.smul_apply, map_smulₛₗ, gridRestriction_conjugate, LinearMap.smul_apply]

end TiltedIsing.Impl.Transfer

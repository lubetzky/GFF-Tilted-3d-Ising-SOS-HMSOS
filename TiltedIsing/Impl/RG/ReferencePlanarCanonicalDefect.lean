-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCanonicalExteriors
public import TiltedIsing.Impl.RG.ReferencePlanarSourceFreeMass
import TiltedIsing.Impl.RG.ReferenceUVTorusLatticeCoefficient
import Mathlib.Tactic

/-! # Reading the actual quotient defect in the canonical degree norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A planar coefficient has no more surviving fields than the bare
vertices supply, for every fixed Gaussian width and cutoff. -/
theorem referencePlanar_p115_widthCoefficient_eq_zero_of_lt {r q f : ℕ}
    (hf : 4*r + 2*q < f) (w : ℝ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referencePlanar_widthCoefficient (r := r) w χ α h n j = 0 := by
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} := ⟨fun s => by
    obtain ⟨x, hx⟩ := s
    rw [referenceUV_bareSelections_eq_empty hf] at hx
    exact Finset.notMem_empty _ hx⟩
  simp [referencePlanar_widthCoefficient, referenceUV_symmetrizeCoefficient,
    referencePlanar_widthOrderedCoefficient]

/-- The weighted variation of one coefficient of the torus-minus-wrapped
planar action. The vector measures are subtracted on the same chart. -/
@[expose] noncomputable def referencePlanar_p115_defectVariation
    (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (σ δ : ℝ) [Fact (0 < σ*L)]
    (r q f : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    ℝ≥0∞ :=
  ∫⁻ x, referenceUV_torusSteinerWeight (σ*L) δ (fun i => σ • x i) ∂
    (referenceUV_torusCoefficient (r := r) L hL v χ α M h N j -
      referenceUV_wrappedCoefficientReanchor L j
        (referencePlanar_widthCoefficient (r := r) w χ α h N j)).variation

/-- Every positive even source-free torus-minus-wrapped-planar
degree is accounted for by the canonical output chart. -/
theorem referencePlanar_p115_canonicalDefectMass_eq
    (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (N : ℕ)
    (σ δ : ℝ) [Fact (0 < σ*L)] (A : ℝ) (r : ℕ) :
    let X := referencePlanar_p115_defectVariation w L hL v M h N σ δ
    (∑ u : referencePlanar_p115_canonicalExteriors r, ENNReal.ofReal (A^u.val.card) *
      ∑ α : Fin u.val.card → Bool × Bool,
        X r 0 u.val.card Fin.elim0 α (referencePlanar_p115_canonicalPin r u)) =
      ∑' f, referencePlanar_p115_inputMass A X r 0 f := by
  classical
  intro X
  apply referencePlanar_p115_canonicalDegreeMass_eq
  intro f hf
  unfold referencePlanar_p115_inputMass
  split_ifs
  · have hz (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) :
        X r 0 f χ α j = 0 := by
      unfold X referencePlanar_p115_defectVariation
      rw [referenceUV_torusCoefficient_eq_zero_of_lt (by simpa only [Nat.mul_zero, Nat.add_zero] using hf) L hL,
        referencePlanar_p115_widthCoefficient_eq_zero_of_lt (by simpa only [Nat.mul_zero, Nat.add_zero] using hf),
        map_zero, sub_zero, VectorMeasure.variation_zero, lintegral_zero_measure]
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · rfl

end TiltedIsing.Impl.RG

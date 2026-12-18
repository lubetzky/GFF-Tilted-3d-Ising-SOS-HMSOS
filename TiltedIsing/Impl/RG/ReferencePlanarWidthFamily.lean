-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGaussianDilation

/-! # Width-parametrized planar reference coefficients

This module fixes the Gaussian at unit width in the GMT20 adapted physical coordinate.
In the unit-cutoff frame its width is the fixed initial scale divided by the
square root of the adapted determinant. These definitions retain the full potential
at every interaction order; the width-one specialization is the existing
planar family. The endpoint and coordinate pushforward remain separate tasks.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical

/-- The normalized Gaussian with spatial width `w`, as obtained by dilation. -/
@[expose] noncomputable def referencePlanar_widthPotential (w : ℝ) (x : ℝ × ℝ) : ℂ :=
  referencePlanar_dilatedGaussian w x

/-- The width-one Gaussian is the original potential. -/
theorem referencePlanar_widthPotential_one :
    referencePlanar_widthPotential 1 = referencePlanar_gaussianPotential := by
  funext x
  simp [referencePlanar_widthPotential, referencePlanar_dilatedGaussian]

/-- The selected density with the full width-`w` Gaussian interaction. -/
@[expose] noncomputable def referencePlanar_widthSelectedDensity {r q f : ℕ}
    (w : ℝ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) (x : ReferenceUVBarePositions r q) : ℂ :=
  referencePlanar_barePotential (referencePlanar_widthPotential w) x *
    (referencePlanar_bareSelection χ s j).bandLogDensity (referencePlanar_spatialBand h n) x

/-- The corresponding anchored selected coefficient. -/
@[expose] noncomputable def referencePlanar_widthSelectedLog {r q f : ℕ}
    (w : ℝ) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
      (referencePlanar_widthSelectedDensity w χ s j h n)).map
    (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i))

/-- Ordered coefficients with the width-`w` potential. -/
@[expose] noncomputable def referencePlanar_widthOrderedCoefficient {r q f : ℕ}
    (w : ℝ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareRetainedWord χ s = α), referencePlanar_widthSelectedLog w χ s j h n

/-- Alternating and source-symmetric planar coefficients with width `w`. -/
@[expose] noncomputable def referencePlanar_widthCoefficient {r q f : ℕ}
    (w : ℝ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun χ' α' j' => referencePlanar_widthOrderedCoefficient (r := r) w χ' α' h n j') χ α j

/-- At width one the selected density agrees with the existing family. -/
theorem referencePlanar_widthSelectedDensity_one {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) :
    referencePlanar_widthSelectedDensity 1 χ s j h n =
      referencePlanar_bareSelectedDensity χ s j h n := by
  funext x
  unfold referencePlanar_widthSelectedDensity referencePlanar_bareSelectedDensity
  rw [referencePlanar_widthPotential_one]

/-- The original planar coefficient is the width-one instance. -/
theorem referencePlanar_widthCoefficient_one {r q f : ℕ}
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referencePlanar_widthCoefficient (r := r) 1 χ α h n j =
      referencePlanar_coefficient (r := r) χ α h n j := by
  simp [referencePlanar_widthCoefficient, referencePlanar_coefficient,
    referencePlanar_widthOrderedCoefficient, referencePlanar_orderedCoefficient,
    referencePlanar_widthSelectedLog, referencePlanar_bareSelectedLog,
    referencePlanar_widthSelectedDensity_one]

/-- Fermion antisymmetry and source symmetry hold at every width. -/
theorem referencePlanar_widthCoefficient_map_permute {r q f : ℕ} (w : ℝ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
    referencePlanar_widthCoefficient (r := r) w (χ ∘ t) (α ∘ p) h n ((p.sumCongr t).symm j) =
      (p.sign : ℂ) • (referencePlanar_widthCoefficient (r := r) w χ α h n j).map
        (fun y => y ∘ p.sumCongr t) :=
  referenceUV_symmetrizeCoefficient_map_permute _ χ α j p t

end TiltedIsing.Impl.RG

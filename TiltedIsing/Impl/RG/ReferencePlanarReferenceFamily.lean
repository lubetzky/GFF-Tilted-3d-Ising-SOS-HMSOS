-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusRootFixedAntisymmetry
import Mathlib.Tactic

/-! # The planar reference coefficient family

(all orders, full Gaussian potential). The planar coefficient is the selection sum of the torus
coefficient with the profile `F` in place of its periodization and integrals over `ℝ²`. The torus
coefficients converge to it (`ReferencePlanarCoefficientTransfer.lean`), as in the plane limit of
the proof of Lemma 5.51 [`lem:reference-terminal-tail`]. See also Lemma 5.19
[`lem:all-order-reference-sampling`] and §5.7.3 [`sec:height-gaussianity`].

This file is the planar copy of the torus selection-sum construction
(`referenceUV_torusOrderedCoefficient`, `referenceUV_torusCoefficient`):

* the band of `n` shells above `h` is the sum of the PLANAR shell kernels
 `shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j ω)`,
 evaluated at `-x` (the same negative Fourier phase in which the finite torus
 shell is the signed image series of the planar shell,
 `referenceTorus_finiteShell_eq_image`, `referenceTorus_finiteShell_sub_planar_bound`);
* the potential is the planar Gaussian `v₀(y) = π⁻¹ e^{-|y|²}`, whose periodization
 is the torus potential `referenceUV_gaussianTorusPotential`;
* the pinned measure is Lebesgue measure on `ℝ²` at every non-anchor site, in place
 of Lebesgue measure on the central square;
* the combinatorial data (retained selections, occurrence families, chiralities, site
 maps, probes, monomial) are literally those of the torus construction. Only the
 measure field of `referenceUV_bareSelectedCoefficient` depends on the side and the
 potential; every other field is reused (`referencePlanar_bareSelection_*`).

Because the planar pinned measure is infinite, the potential and the logarithmic
density are combined into a single complex density before `withDensityᵥ`. Mathlib's
`withDensityᵥ` is `0` for a non-integrable density, so the definition is meaningful
only together with the integrability of the planar selected density at fixed order
and fixed cutoff. That integrability is part of the torus-to-plane transfer (
B(5)); it is not proved in this file.

Reused from the torus construction verbatim: `referenceUV_bareSelections`,
`referenceUV_bareRetainedWord`, `referenceUV_bareSelectedCoefficient` (combinatorial
fields), `referenceUV_reanchor`, `referenceUV_symmetrizeCoefficient`, and the finite
Gaussian logarithm of `ReferenceUVSelectedCoefficient.logDensity` (through
`ReferenceUVSelectedCoefficient.bandLogDensity`, which only replaces the covariance).
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The planar spatial covariance of the `n` shells above `h`, in the negative
Fourier phase of the torus band `referenceUV_spatialBand`. -/
@[expose] noncomputable def referencePlanar_spatialBand (h : ℤ) (n : ℕ) (ω : Bool)
    (x : ℝ × ℝ) : ℂ :=
  ∑ j ∈ Finset.range n,
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator (h + 1 + (j : ℤ)) ω)
      (-x)

/-- The signed black–white occurrence covariance of an arbitrary chiral band. -/
@[expose] noncomputable def referenceUV_bandOccurrenceCovariance {q : ℕ}
    (K : Bool → ℝ × ℝ → ℂ) (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => if χ i = χ' j then -K (χ i) (x i - y j) else 0

/-- The torus occurrence covariance is the band covariance of the torus band. -/
theorem referenceUV_torusOccurrenceCovariance_eq_band (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n : ℕ) {q : ℕ} (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y =
      referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n) χ χ' x y :=
  rfl

variable {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]

/-- The selected logarithmic integrand with an arbitrary chiral band in place of
the torus band: the same finite Gaussian logarithm and the same readout. -/
@[expose] noncomputable def ReferenceUVSelectedCoefficient.bandLogDensity
    (a : ReferenceUVSelectedCoefficient X G I V) (K : Bool → ℝ × ℝ → ℂ) (x : X) : ℂ :=
  let C := referenceUV_bandOccurrenceCovariance K
    a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x)
  (monomialBasis a.probeSize).coord a.monomial
    ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
      (referenceUV_finiteLog (Fintype.card V)
        (referenceUV_gaussianPartitionSeries C
          (a.occurrences.insertion
            (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))
          (a.occurrences.insertion_parityMap _ a.evenWords) - 1)) :
        Algebra.even a.probeSize) : Algebra a.probeSize)

/-- The torus logarithmic integrand is the band integrand of the torus band. -/
theorem ReferenceUVSelectedCoefficient.logDensity_eq_band
    (a : ReferenceUVSelectedCoefficient X G I V) (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (n : ℕ) (x : X) :
    a.logDensity L hL M h n x = a.bandLogDensity (referenceUV_spatialBand L hL M h n) x :=
  rfl

/-- The planar Gaussian reference potential `v₀(y) = π⁻¹ e^{-(y₁² + y₂²)}`
(§5.7.2 [`sec:height-covariance`]; `Reference.gaussianPotential`). Its periodization is
`referenceUV_gaussianTorusPotential` (`referenceUV_gaussianTorusPotential_eq_tsum`). -/
@[expose] noncomputable def referencePlanar_gaussianPotential (y : ℝ × ℝ) : ℂ :=
  ((Real.pi⁻¹ * Real.exp (-(y.1 ^ 2 + y.2 ^ 2)) : ℝ) : ℂ)

/-- The planar pinned Haar measure: the anchor site is fixed at `0`, every other site
ranges over `ℝ²`. -/
@[expose] noncomputable def referencePlanar_barePinnedMeasure {r q : ℕ}
    (anchor : Fin (2*r+q)) : Measure (ReferenceUVBarePositions r q) :=
  Measure.pi fun i : Fin (2*r+q) =>
    if i = anchor then Measure.dirac (0 : ℝ × ℝ) else (volume : Measure (ℝ × ℝ))

/-- The product of the planar potential over the coupling insertions; each insertion
joins its two density sites. -/
@[expose] noncomputable def referencePlanar_barePotential {r q : ℕ} (v : ℝ × ℝ → ℂ)
    (x : ReferenceUVBarePositions r q) : ℂ :=
  ∏ i : Fin r, v (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1))

/-- The site of each output slot (retained field or source) of a selection. -/
@[expose] noncomputable def referenceUV_bareOutputSite {r q f : ℕ}
    (s : {s // s ∈ referenceUV_bareSelections r q f}) : Fin f ⊕ Fin q → Fin (2*r+q) :=
  Sum.elim (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource

/-- The combinatorial data of a retained selection. This is the torus selection at
side `1` with the zero potential; only its measure field depends on these two
parameters, and the planar construction never reads that field. -/
@[expose] noncomputable def referencePlanar_bareSelection {r q f : ℕ} (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q)) :=
  referenceUV_bareSelectedCoefficient 1 (fun _ => 0) χ s j

/-- The band integrand of a torus selection does not depend on the side or the
potential of the torus selection. -/
theorem referencePlanar_bareSelection_bandLogDensity {r q f : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (K : Bool → ℝ × ℝ → ℂ) (x : ReferenceUVBarePositions r q) :
    (referenceUV_bareSelectedCoefficient L v χ s j).bandLogDensity K x =
      (referencePlanar_bareSelection χ s j).bandLogDensity K x := by
  dsimp only [referencePlanar_bareSelection, ReferenceUVSelectedCoefficient.bandLogDensity,
    referenceUV_bareSelectedCoefficient]

/-- The output coordinates of a torus selection are its sites. -/
theorem referencePlanar_bareSelection_positions {r q f : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    (referenceUV_bareSelectedCoefficient L v χ s j).positions =
      fun x i => x (referenceUV_bareOutputSite s i) :=
  rfl

/-- The pinned measure of a torus selection pins the site of its output anchor. -/
theorem referencePlanar_bareSelection_measure {r q f : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    (referenceUV_bareSelectedCoefficient L v χ s j).measure =
      referenceUV_barePinnedMeasure L v (referenceUV_bareOutputSite s j) :=
  rfl

/-- The planar selected density at fixed coupling order, field degree and cutoff
band: the potential product times the finite Gaussian logarithm of the planar band. -/
@[expose] noncomputable def referencePlanar_bareSelectedDensity {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) (x : ReferenceUVBarePositions r q) : ℂ :=
  referencePlanar_barePotential referencePlanar_gaussianPotential x *
    (referencePlanar_bareSelection χ s j).bandLogDensity (referencePlanar_spatialBand h n) x

/-- The planar selected pushforward in the frame of the output anchor `j`. -/
@[expose] noncomputable def referencePlanar_bareSelectedLog {r q f : ℕ}
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (n : ℕ) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
      (referencePlanar_bareSelectedDensity χ s j h n)).map
    (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i))

/-- The planar ordered coefficient: the sum of all retained selections with the given
output word, with the factorials of `referenceUV_torusOrderedCoefficient`. -/
@[expose] noncomputable def referencePlanar_orderedCoefficient {r q f : ℕ}
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
    ∑ s ∈ Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
        referenceUV_bareRetainedWord χ s = α),
      referencePlanar_bareSelectedLog χ s j h n

/-- **The planar reference coefficient family** at coupling order `r`, with the
fermion alternating and source symmetric projections of `referenceUV_torusCoefficient`. -/
@[expose] noncomputable def referencePlanar_coefficient {r q f : ℕ}
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun χ' α' j' => referencePlanar_orderedCoefficient (r := r) χ' α' h n j') χ α j

/-- **Antisymmetry of the planar family.** Moving the word by `σ` and the anchor with
it multiplies the planar coefficient by `sign σ` and permutes the coordinates. -/
theorem referencePlanar_coefficient_perm {r q f : ℕ} (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (σ : Equiv.Perm (Fin f)) (j : Fin f ⊕ Fin q) :
    referencePlanar_coefficient (r := r) χ (α ∘ σ.symm) h n (σ.sumCongr (Equiv.refl _) j) =
      (σ.sign : ℂ) • (referencePlanar_coefficient (r := r) χ α h n j).map
        (fun x => x ∘ (σ.sumCongr (Equiv.refl (Fin q))).symm) :=
  referenceUV_symmetrizeCoefficient_perm _ χ α σ j

/-- **Fermion antisymmetry and source symmetry of the planar family**, for joint
permutations of the fermion and source slots, with the pin transported. -/
theorem referencePlanar_coefficient_map_permute {r q f : ℕ} (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
    referencePlanar_coefficient (r := r) (χ ∘ t) (α ∘ p) h n ((p.sumCongr t).symm j) =
      (p.sign : ℂ) • (referencePlanar_coefficient (r := r) χ α h n j).map
        (fun y => y ∘ p.sumCongr t) :=
  referenceUV_symmetrizeCoefficient_map_permute _ χ α j p t

end TiltedIsing.Impl.RG

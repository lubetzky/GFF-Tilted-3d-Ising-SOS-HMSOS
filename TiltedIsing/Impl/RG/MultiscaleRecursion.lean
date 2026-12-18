-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
public import TiltedIsing.Impl.RG.DiracParityFourierJets

import Mathlib.Tactic

/-!
# Finite multiscale connected kernels and the one-shell forest expansion

The raw finite-scale coefficients below are the actual connected
coefficients of the finite reference model, formed by composing its Berezin
shell integrations and taking the formal logarithm (Theorem 5.17 [`thm:conditional-renormalized-trees`]). The one-shell forest identity is the `truncatedExpectationBound` specialized to a shell covariance.

This module also defines the whole-lattice translation-invariant ordered
kernel carrier, its source Fourier transform, and its corrected quadratic
and quartic localizer (§5.4.1 [`sec:infrared-scales`]). The finite torus module proves
translation invariance of the finite polynomial kernels. No summable whole-lattice kernel obtained from those finite
polynomials, nor the source's scale-by-scale localized and rescaled effective
kernel recursion, is identified here (Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG
open Grassmann

/-! ## Actual finite-scale coefficients -/

/-- The actual order-`k` moment after the first `j` finite reference shells
have been integrated. The shell covariances come from the model's adapted
cutoff and listed shell selections. -/
@[expose] noncomputable def concreteReferenceScaleMoment
    (M : ConcreteFiniteReferenceModel) (j k : ℕ) : Algebra M.n :=
  diracSuccessiveMoment (M.covarianceSequence.take j) M.interaction k

/-- The raw connected coefficient at finite scale `j`, obtained by taking
the source's ordered-partition logarithm of the actual successive moments.
This is a finite-cutoff coefficient, with no convergence limit
(Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def concreteReferenceScaleKernel
    (M : ConcreteFiniteReferenceModel) (j order : ℕ) : Algebra M.n :=
  diracLogMomentCoefficient (concreteReferenceScaleMoment M j) order

/-- At the full finite shell cutoff this is exactly the connected
coefficient of `ConcreteFiniteReferenceModel`, by the concrete definition
of its covariance sequence. -/
theorem concreteReferenceScaleKernel_at_full_cutoff
    (M : ConcreteFiniteReferenceModel) (order : ℕ) :
    concreteReferenceScaleKernel M M.covarianceSequence.length order =
      M.connectedCoefficient order := by
  change diracLogMomentCoefficient
      (diracSuccessiveMoment
        (M.covarianceSequence.take M.covarianceSequence.length) M.interaction) order =
    diracSuccessiveConnectedCoefficient M.covarianceSequence M.interaction order
  rw [diracSuccessiveConnectedCoefficient]
  congr 1
  rw [List.take_length]

/-- One actual shell integration prepended to a finite stack applies the
actual Berezin integration to every moment before its formal logarithm.
This is the finite single-scale recursion. -/
theorem concreteReferenceScaleKernel_cons
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (Cs : List (Matrix (Fin n) (Fin n) ℂ)) (V : Algebra n) (order : ℕ) :
    diracSuccessiveConnectedCoefficient (C :: Cs) V order =
      diracLogMomentCoefficient
        (fun k => diracGaussianIntegration C (diracSuccessiveMoment Cs V k)) order := rfl

/-- The corresponding moment-level recursion, exposing the actual shell
integration map rather than an abstract scale transition. -/
theorem concreteReferenceScaleMoment_cons
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (Cs : List (Matrix (Fin n) (Fin n) ℂ)) (V : Algebra n) (k : ℕ) :
    diracSuccessiveMoment (C :: Cs) V k =
      diracGaussianIntegration C (diracSuccessiveMoment Cs V k) := rfl

/-! ## Exact one-shell connected forest sum -/

/-- A one-shell coefficient of the actual covariance cumulant for an
ordered complete-vertex family. `C` is the concrete finite shell covariance;
the external coefficient is extracted only after the connected operation
(Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def finiteScaleConnectedExternalCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  (monomialBasis d).coord externalMonomial
    (gaussianCovarianceJointCumulant C
      (a.insertion (gaussianPhysicalSourceVectors b w e)))

/-- The exact finite tree amplitude sum for a one-shell coefficient. It is
the forest-interpolation sum over the actual spanning trees, compatible
distinct occurrence contractions, and residual Gram determinants
(Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def finiteScaleGNTreeAmplitudeSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  gaussianMarkedTreeCoefficient a b w e C externalMonomial

/-- Exact one-shell tree expansion for the actual scale-indexed connected
coefficient. The tree sum is finite and no cutoff-removal argument is used
(Theorem 5.10 [`thm:truncated_expectation_bound`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem finiteScaleConnectedExternalCoefficient_eq_GNTreeSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (externalMonomial : Finset (Fin (2 * d))) :
    finiteScaleConnectedExternalCoefficient C a b w e externalMonomial =
      finiteScaleGNTreeAmplitudeSum C a b w e externalMonomial := by
  exact (truncatedExpectationBound).1 C a b w e heven externalMonomial |>.1

/-! ## Scale labels on finite forest contractions -/

/-- Recursive finite sum assigning one concrete shell to each successive
marked contraction. The contraction history order is the scale-label order,
and each step restricts the remaining shell covariances to the uncontracted
occurrences (Theorem 5.10 [`thm:truncated_expectation_bound`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def rgScaleLabelledContractionSum {n : ℕ} :
    (q r : ℕ) → (Fin n → Matrix (Fin q) (Fin q) ℂ) →
      ContractionHistory q r → ℂ
  | _, 0, _, _ => 1
  | 0, _ + 1, _, h => nomatch h
  | q + 1, r + 1, C, (i, j, h) =>
      ∑ scale : Fin n,
        C scale i j * rgScaleLabelledContractionSum q r
          (fun s => (C s).submatrix i.succAbove j.succAbove) h
termination_by structural q r => r

/-- Expanding the covariance sum shell by shell gives the exact finite
scale-labeled tree contraction sum. This is the recursive scale-label step
from the one-shell forest identity (Theorem 5.10 [`thm:truncated_expectation_bound`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem contractionCovarianceProduct_eq_scaleLabelledSum
    {n q r : ℕ} (C : Fin n → Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q r) :
    contractionCovarianceProduct (∑ s : Fin n, C s) h =
      rgScaleLabelledContractionSum q r C h := by
  induction r generalizing q with
  | zero =>
      cases h
      simp [contractionCovarianceProduct, rgScaleLabelledContractionSum]
  | succ r ih =>
      cases q with
      | zero => exact h.elim
      | succ q =>
          rcases h with ⟨i, j, h⟩
          have hentry : (∑ s : Fin n, C s) i j = ∑ s, C s i j := by
            have hrow : (∑ s : Fin n, C s) i = ∑ s, C s i :=
              Finset.sum_apply _ _ _
            have hcol : (∑ s : Fin n, C s i) j = ∑ s, C s i j :=
              Finset.sum_apply _ _ _
            exact (congrFun hrow j).trans hcol
          have hsub :
              (∑ s : Fin n, C s).submatrix i.succAbove j.succAbove =
                ∑ s : Fin n, (C s).submatrix i.succAbove j.succAbove := by
            ext u v
            have hleftRow :
                (∑ s : Fin n, C s) (i.succAbove u) =
                  ∑ s, C s (i.succAbove u) := Finset.sum_apply _ _ _
            have hleftCol :
                (∑ s : Fin n, C s (i.succAbove u)) (j.succAbove v) =
                  ∑ s, C s (i.succAbove u) (j.succAbove v) :=
              Finset.sum_apply _ _ _
            have hrightRow :
                (∑ s : Fin n, (C s).submatrix i.succAbove j.succAbove) u =
                  ∑ s, (C s).submatrix i.succAbove j.succAbove u :=
              Finset.sum_apply _ _ _
            have hrightCol :
                (∑ s : Fin n, (C s).submatrix i.succAbove j.succAbove u) v =
                  ∑ s, (C s).submatrix i.succAbove j.succAbove u v :=
              Finset.sum_apply _ _ _
            calc
              (∑ s : Fin n, C s) (i.succAbove u) (j.succAbove v) =
                  ∑ s, C s (i.succAbove u) (j.succAbove v) :=
                (congrFun hleftRow (j.succAbove v)).trans hleftCol
              _ = (∑ s : Fin n, (C s).submatrix i.succAbove j.succAbove) u v := by
                symm
                calc
                  (∑ s : Fin n, (C s).submatrix i.succAbove j.succAbove) u v =
                      ∑ s, (C s).submatrix i.succAbove j.succAbove u v :=
                    (congrFun hrightRow v).trans hrightCol
                  _ = ∑ s, C s (i.succAbove u) (j.succAbove v) := by
                    simp only [Matrix.submatrix_apply]
          simp only [contractionCovarianceProduct,
            rgScaleLabelledContractionSum]
          rw [hentry, hsub, ih _ h]
          rw [Finset.sum_mul]

/-! ## Determinant and numerical majorants available for finite trees -/

/-- The forest-interpolated determinant in a one-shell tree is bounded by
the product of its actual endpoint Gram norms, using the unit-Gram
factorization of the minimum-path interpolation (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem finiteScaleGNTree_interpolatedDeterminant_bound
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : SimpleGraph (Fin n)) (h : Sym2 (Fin n) → ℝ)
    (left right : Fin n → H) :
    ‖(Matrix.of fun i j =>
        inner ℂ (left i) (right j) * (forestInterpolation G h i j : ℂ)).det‖ ≤
      (∏ i, ‖left i‖) * ∏ j, ‖right j‖ :=
  conditionalRenormalizedTree_interpolatedDeterminant_bound G h left right

/-- The already-proved finite-cutoff branching, degree, and mark majorant
gives short-memory decay for the numerical skeleton sum (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
Identifying all multiscale amplitudes with this majorant requires the
localized and rescaled recursion described in the module boundary above. -/
theorem finiteScaleGNTreeSkeleton_shortMemory_bound
    (r t : ℕ) (D ε : ℝ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hsmall : 4 * Real.sqrt (D ^ 2 * ε) < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (d : ℕ),
      (((d : ℝ) + 1) ^ t *
        (2 : ℝ) ^ (-(recursionDerivativeExponent * (d : ℝ)))) *
        (∑ n ∈ A, ((n : ℝ) + 1) ^ r * D ^ n *
          ∑ T ∈ shortMemorySkeletons n,
            ε ^ shortMemorySkeletonEndpoints T) ≤
      C * (2 : ℝ) ^ (-(shortMemoryExponent * (d : ℝ))) :=
  conditionalRenormalizedTrees_combinatorialShortMemoryBound r t D ε hD hε hsmall

/-! ## Ordered spatial kernels and their Fourier localization -/

/-- Relative positions of an ordered kernel with its first field anchored at
the origin. The source uses precisely these relative coordinates in
`M_{m,r}` (§5.4.1 [`sec:infrared-scales`]). -/
abbrev RGAnchoredPositionTuple (k : ℕ) :=
  {x : Fin (k + 1) → ℤ × ℤ // x 0 = (0, 0)}

/-- The Euclidean length of an anchored tuple of relative lattice positions.
The root contributes zero, so this is the source sum of relative lengths
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgAnchoredTupleLength {k : ℕ}
    (x : RGAnchoredPositionTuple k) : ℝ :=
  ∑ i : Fin (k + 1), momentumNorm
    (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ))

/-- Translation-invariant antisymmetric ordered kernels on the whole
lattice. `coefficient (k+1)` is the kernel of field degree `k+1`; the
weighted summability field records all finite spatial moments, including
the quadratic second moment and quartic first moment required by the local
Taylor subtraction (§5.4.1 [`sec:infrared-scales`]). -/
structure RGTranslationInvariantOrderedKernel where
  coefficient : ConditionalRGOrderedKernelFamily
  translation_invariant : ∀ (n : ℕ) (α : Fin n → Fin 4)
      (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ),
      coefficient n α (fun i => x i + a) = coefficient n α x
  alternating : ∀ (n : ℕ) (i j : Fin n), i ≠ j →
      ∀ (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ),
      coefficient n (fun k => α (Equiv.swap i j k))
        (fun k => x (Equiv.swap i j k)) = -coefficient n α x
  moment_summable : ∀ (k : ℕ) (α : Fin (k + 1) → Fin 4) (r : ℕ),
      Summable (fun x : RGAnchoredPositionTuple k =>
        ‖coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r)

/-- The anchored weighted `ℓ¹` spatial moment of a fixed ordered kernel,
including the finite sum over color and Fermi labels (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgOrderedKernelSpatialMoment
    (W : RGTranslationInvariantOrderedKernel) (k r : ℕ) : ℝ :=
  ∑' α : Fin (k + 1) → Fin 4,
    ∑' x : RGAnchoredPositionTuple k,
      ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r

/-- The source Fourier phase on relative positions, using quasi-particle
momenta measured from the appropriate Fermi points (§5.4.1 [`sec:infrared-scales`]).
The Fermi phases themselves have already been absorbed into the ordered
kernel, as in the source convention. -/
@[expose] noncomputable def rgOrderedKernelFourierPhase {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RGAnchoredPositionTuple k) : ℂ :=
  Complex.exp (Complex.I *
    (∑ i : Fin (k + 1),
      sourceMomentumDot (q i)
        (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)) : ℂ))

/-- Fourier transform of an ordered translation-invariant kernel in the
relative momenta. The source Fermi point is the origin in these
quasi-particle coordinates (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def rgOrderedKernelFourier
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  ∑' x : RGAnchoredPositionTuple k,
    W.coefficient (k + 1) α x.1 * rgOrderedKernelFourierPhase q x

/-- The coefficientwise value-and-first-derivative jet of the Fourier
transform at the Fermi point. The derivative coordinates are the absolutely
summable first spatial moments multiplied by `i`, which is the derivative
of the source phase `exp(i q·x)` at `q=0` (§5.4.1 [`sec:infrared-scales`]). -/
structure RGOrderedKernelFourierJet (k : ℕ) where
  value : ℂ
  firstDerivative : Fin (k + 1) → Fin 2 → ℂ

/-- The two real coordinates of an integer lattice displacement, embedded
in the momentum plane. -/
@[expose] def rgIntegerDisplacement (x : ℤ × ℤ) : ℝ × ℝ :=
  ((x.1 : ℝ), (x.2 : ℝ))

/-- The first moment of a kernel in a prescribed field coordinate. -/
noncomputable def rgOrderedKernelFirstMoment
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (i : Fin (k + 1)) (a : Fin 2) : ℂ :=
  ∑' x : RGAnchoredPositionTuple k,
    (((if a = 0 then (x.1 i).1 else (x.1 i).2 : ℤ) : ℂ) *
      W.coefficient (k + 1) α x.1)

/-- The actual Fourier jet at the Fermi point, with its derivative written
as the first relative-position moment. Summability of these moments is a
field of `RGTranslationInvariantOrderedKernel` (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgOrderedKernelFermiJet
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) : RGOrderedKernelFourierJet k :=
  { value := rgOrderedKernelFourier W k α (fun _ => (0, 0))
    firstDerivative := fun i a =>
      Complex.I * rgOrderedKernelFirstMoment W k α i a }

/-- Restriction of the relative-momentum Fourier transform to one real
momentum coordinate, with all other quasi-particle momenta at their Fermi
points (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def rgOrderedKernelCoordinateSlice {k : ℕ}
    (i : Fin (k + 1)) (axis : Fin 2) (t : ℝ) :
      Fin (k + 1) → ℝ × ℝ :=
  fun j => if j = i then if axis = 0 then (t, 0) else (0, t) else (0, 0)

/-- The spatial coordinate conjugate to one relative-momentum direction. -/
@[expose] noncomputable def rgOrderedKernelCoordinateFrequency {k : ℕ}
    (i : Fin (k + 1)) (axis : Fin 2) (x : RGAnchoredPositionTuple k) : ℝ :=
  if axis = 0 then ((x.1 i).1 : ℝ) else ((x.1 i).2 : ℝ)

/-- Along a coordinate slice, the full Fourier character reduces to the
one-dimensional exponential with the corresponding lattice coordinate. -/
theorem rgOrderedKernelFourierPhase_coordinateSlice {k : ℕ}
    (i : Fin (k + 1)) (axis : Fin 2) (x : RGAnchoredPositionTuple k) (t : ℝ) :
    rgOrderedKernelFourierPhase (rgOrderedKernelCoordinateSlice i axis t) x =
      Complex.exp (Complex.I *
        ((rgOrderedKernelCoordinateFrequency i axis x * t : ℝ) : ℂ)) := by
  have hdot :
      (∑ j : Fin (k + 1), sourceMomentumDot
        (rgOrderedKernelCoordinateSlice i axis t j)
        (rgIntegerDisplacement (x.1 j))) =
        rgOrderedKernelCoordinateFrequency i axis x * t := by
    calc
      _ = sourceMomentumDot (rgOrderedKernelCoordinateSlice i axis t i)
          (rgIntegerDisplacement (x.1 i)) := by
            apply Finset.sum_eq_single i
            · intro j hj hji
              simp [rgOrderedKernelCoordinateSlice, sourceMomentumDot, hji]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
      _ = rgOrderedKernelCoordinateFrequency i axis x * t := by
            by_cases ha : axis = 0 <;>
              simp [rgOrderedKernelCoordinateSlice,
                rgOrderedKernelCoordinateFrequency, rgIntegerDisplacement,
                sourceMomentumDot, ha, mul_comm]
  have hdot' :
      (∑ j : Fin (k + 1),
        (sourceMomentumDot (rgOrderedKernelCoordinateSlice i axis t j)
          (rgIntegerDisplacement (x.1 j)) : ℂ)) =
        ((rgOrderedKernelCoordinateFrequency i axis x * t : ℝ) : ℂ) := by
    exact_mod_cast hdot
  have hdot'' :
      (∑ j : Fin (k + 1),
        (sourceMomentumDot (rgOrderedKernelCoordinateSlice i axis t j)
          (((x.1 j).1 : ℝ), ((x.1 j).2 : ℝ)) : ℂ)) =
        ((rgOrderedKernelCoordinateFrequency i axis x * t : ℝ) : ℂ) := by
    simpa [rgIntegerDisplacement] using hdot'
  simp only [rgOrderedKernelFourierPhase]
  rw [hdot'']

private theorem rgOrderedKernelCoordinateFrequency_abs_le {k : ℕ}
    (i : Fin (k + 1)) (axis : Fin 2) (x : RGAnchoredPositionTuple k) :
    |rgOrderedKernelCoordinateFrequency i axis x| ≤
      rgAnchoredTupleLength x := by
  have hcoord : |rgOrderedKernelCoordinateFrequency i axis x| ≤
      momentumNorm (rgIntegerDisplacement (x.1 i)) := by
    by_cases ha : axis = 0
    · have hfst : |(rgIntegerDisplacement (x.1 i)).1| ≤
          ‖rgIntegerDisplacement (x.1 i)‖ := by
        simpa only [Real.norm_eq_abs] using norm_fst_le (rgIntegerDisplacement (x.1 i))
      simp [rgOrderedKernelCoordinateFrequency, ha, rgIntegerDisplacement]
      exact hfst.trans (momentumProductNorm_le (rgIntegerDisplacement (x.1 i)))
    · have hsnd : |(rgIntegerDisplacement (x.1 i)).2| ≤
          ‖rgIntegerDisplacement (x.1 i)‖ := by
        simpa only [Real.norm_eq_abs] using norm_snd_le (rgIntegerDisplacement (x.1 i))
      simp [rgOrderedKernelCoordinateFrequency, ha, rgIntegerDisplacement]
      exact hsnd.trans (momentumProductNorm_le (rgIntegerDisplacement (x.1 i)))
  have hsum := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin (k + 1) =>
      momentumNorm (rgIntegerDisplacement (x.1 j)))
    (fun j _ => momentumNorm_nonneg (rgIntegerDisplacement (x.1 j)))
    (Finset.mem_univ i)
  exact hcoord.trans (by simpa [rgAnchoredTupleLength, rgIntegerDisplacement] using hsum)

/-- A zeroth spatial moment gives absolute convergence of the Fourier
series at every momentum, since its phase has modulus one. -/
private theorem rgOrderedKernelCoefficient_summable
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      ‖W.coefficient (k + 1) α x.1‖) := by
  have h := W.moment_summable k α 0
  simpa [rgAnchoredTupleLength] using h

/-- The weighted `ℓ¹` zeroth moment makes the source Fourier series
absolutely convergent at every relative momentum. -/
theorem rgOrderedKernelFourier_summable
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      W.coefficient (k + 1) α x.1 * rgOrderedKernelFourierPhase q x) := by
  apply (rgOrderedKernelCoefficient_summable W k α).of_norm_bounded
  intro x
  have hphase : ‖rgOrderedKernelFourierPhase q x‖ = 1 := by
    unfold rgOrderedKernelFourierPhase
    have h := Complex.norm_exp_I_mul_ofReal
      (∑ i : Fin (k + 1),
        sourceMomentumDot (q i) (((x.1 i).1 : ℝ), ((x.1 i).2 : ℝ)))
    push_cast at h
    exact h
  simp [hphase]

/-- At the Fermi point the Fourier value is the anchored sum of the actual
ordered kernel coefficients. -/
theorem rgOrderedKernelFourier_at_Fermi_eq_tsum
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) :
    rgOrderedKernelFourier W k α (fun _ => (0, 0)) =
      ∑' x : RGAnchoredPositionTuple k,
        W.coefficient (k + 1) α x.1 := by
  unfold rgOrderedKernelFourier
  apply tsum_congr
  intro x
  simp [rgOrderedKernelFourierPhase, sourceMomentumDot]

/-- A first spatial moment proves absolute summability of the differentiated
Fourier series in each relative-momentum coordinate. -/
private theorem rgOrderedKernelCoordinateMoment_summable
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (i : Fin (k + 1)) (axis : Fin 2) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      |rgOrderedKernelCoordinateFrequency i axis x| *
        ‖W.coefficient (k + 1) α x.1‖) := by
  apply (W.moment_summable k α 1).of_nonneg_of_le
  · intro x
    positivity
  · intro x
    have hlen : 0 ≤ rgAnchoredTupleLength x := by
      unfold rgAnchoredTupleLength
      exact Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    have hcoord := rgOrderedKernelCoordinateFrequency_abs_le i axis x
    calc
      |rgOrderedKernelCoordinateFrequency i axis x| *
          ‖W.coefficient (k + 1) α x.1‖ ≤
        (1 + rgAnchoredTupleLength x) * ‖W.coefficient (k + 1) α x.1‖ :=
          mul_le_mul_of_nonneg_right (hcoord.trans (le_add_of_nonneg_left (by norm_num)))
            (norm_nonneg _)
      _ = ‖W.coefficient (k + 1) α x.1‖ *
          (1 + rgAnchoredTupleLength x) ^ 1 := by rw [pow_one]; ring

/-- The first derivative of the actual Fourier series along every momentum
coordinate exists at the Fermi point and equals the moment formula used in
`rgOrderedKernelFermiJet` (§5.4.1 [`sec:infrared-scales`]). -/
theorem rgOrderedKernelFourier_coordinateSlice_hasDerivAt
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (i : Fin (k + 1)) (axis : Fin 2) :
    HasDerivAt
      (fun t : ℝ => rgOrderedKernelFourier W k α
        (rgOrderedKernelCoordinateSlice i axis t))
      (Complex.I * rgOrderedKernelFirstMoment W k α i axis) 0 := by
  let c := fun x : RGAnchoredPositionTuple k => W.coefficient (k + 1) α x.1
  let r := fun x : RGAnchoredPositionTuple k =>
    rgOrderedKernelCoordinateFrequency i axis x
  have hc : Summable (fun x => ‖c x‖) := by
    simpa [c] using rgOrderedKernelCoefficient_summable W k α
  have hr : Summable (fun x => |r x| * ‖c x‖) := by
    simpa [c, r] using rgOrderedKernelCoordinateMoment_summable W k α i axis
  have hd := diracFourierSlice_hasDerivAt c r hc hr
  have heq :
      (fun t : ℝ => ∑' x, c x *
        Complex.exp (Complex.I * ((r x * t : ℝ) : ℂ))) =
      (fun t : ℝ => rgOrderedKernelFourier W k α
        (rgOrderedKernelCoordinateSlice i axis t)) := by
    funext t
    simp_rw [rgOrderedKernelFourier, rgOrderedKernelFourierPhase_coordinateSlice,
      c, r]
  rw [heq] at hd
  have hsum :
      (∑' x : RGAnchoredPositionTuple k,
        c x * (Complex.I * (r x : ℂ))) =
      Complex.I * rgOrderedKernelFirstMoment W k α i axis := by
    calc
      (∑' x : RGAnchoredPositionTuple k,
          c x * (Complex.I * (r x : ℂ))) =
        ∑' x, Complex.I * ((r x : ℂ) * c x) := by
          apply tsum_congr
          intro x
          ring
      _ = Complex.I * ∑' x, ((r x : ℂ) * c x) := by rw [tsum_mul_left]
      _ = Complex.I * rgOrderedKernelFirstMoment W k α i axis := by
          by_cases ha : axis = 0 <;>
            simp [rgOrderedKernelFirstMoment, c, r,
              rgOrderedKernelCoordinateFrequency, ha]
  rw [hsum] at hd
  exact hd

/-- The first-derivative field of the Fermi jet is the actual derivative
of the Fourier transform along the corresponding momentum coordinate. -/
theorem rgOrderedKernelFermiJet_firstDerivative_eq_deriv
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (i : Fin (k + 1)) (axis : Fin 2) :
    (rgOrderedKernelFermiJet W k α).firstDerivative i axis =
      deriv (fun t : ℝ => rgOrderedKernelFourier W k α
        (rgOrderedKernelCoordinateSlice i axis t)) 0 := by
  exact (rgOrderedKernelFourier_coordinateSlice_hasDerivAt W k α i axis).deriv.symm

/-- Translation invariance lets every ordered kernel coefficient be
reduced to the anchored relative tuple used by the Fourier transform. -/
theorem rgTranslationInvariantKernel_anchor
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (x : Fin (k + 1) → ℤ × ℤ) :
    W.coefficient (k + 1) α x =
      W.coefficient (k + 1) α (fun i => x i - x 0) := by
  have h := W.translation_invariant (k + 1) α (fun i => x i - x 0) (x 0)
  simpa [sub_add_cancel] using h

/-- Label order for the two local quadratic monomials:
`(black,+),(white,+)` and `(black,−),(white,−)` (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def rgLocalQuadraticLabels (ω : Fin 2) : Fin 2 → Fin 4 :=
  fun i => if i = 0 then (if ω = 0 then 0 else 2) else (if ω = 0 then 1 else 3)

/-- The local quartic label order `(black,+),(white,+),(black,−),(white,−)`
from the source local monomial (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def rgLocalQuarticLabels : Fin 4 → Fin 4 := id

/-- The local constant and first-derivative data for the two quadratic
flavors, together with the local quartic value (§5.4.1 [`sec:infrared-scales`]). -/
structure RGOrderedKernelLocalPart where
  quadraticConstant : Fin 2 → ℂ
  quadraticSlope : Fin 2 → Fin 2 → ℂ
  quarticValue : ℂ

/-- Extract the quadratic constant and slope from the Fourier jet at the
corresponding Fermi point. The slope is the Fourier derivative itself:
the coefficient multiplies `-i∇`, whose momentum multiplier is `q`
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgOrderedKernelQuadraticLocalJet
    (W : RGTranslationInvariantOrderedKernel) (ω : Fin 2) : ℂ × (Fin 2 → ℂ) :=
  let J := rgOrderedKernelFermiJet W 1 (rgLocalQuadraticLabels ω)
  (J.value, fun a => J.firstDerivative 1 a)

/-- The local quartic coefficient is the value of the ordered Fourier
kernel at the two Fermi points (zero relative quasi-momentum)
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgOrderedKernelQuarticLocalValue
    (W : RGTranslationInvariantOrderedKernel) : ℂ :=
  (rgOrderedKernelFermiJet W 3 rgLocalQuarticLabels).value

/-- Fourier multiplier of the source's local relevant and marginal
projection: the quadratic constant and linear jets and the local quartic
value. Other degrees and label patterns have zero local projection
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def rgOrderedKernelLocalizationFourier
    (W : RGTranslationInvariantOrderedKernel) :
      (k : ℕ) → (Fin (k + 1) → Fin 4) →
        (Fin (k + 1) → ℝ × ℝ) → ℂ
  | 1, α, q =>
      if h : ∃ ω : Fin 2, α = rgLocalQuadraticLabels ω then
        let ω := Classical.choose h
        let J := rgOrderedKernelQuadraticLocalJet W ω
        J.1 + (q 1).1 * J.2 0 + (q 1).2 * J.2 1
      else 0
  | 3, α, _ =>
      if α = rgLocalQuarticLabels then rgOrderedKernelQuarticLocalValue W else 0
  | _, _, _ => 0

/-- The source's irrelevant remainder multiplier `R = 1 - L` on each
ordered Fourier kernel. -/
noncomputable def rgOrderedKernelRemainderFourier
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  rgOrderedKernelFourier W k α q - rgOrderedKernelLocalizationFourier W k α q

/-- The remainder is exactly `1-L` applied to the Fourier kernel. -/
theorem rgOrderedKernelRemainder_eq_one_sub_localization
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) :
    rgOrderedKernelRemainderFourier W k α q =
      rgOrderedKernelFourier W k α q - rgOrderedKernelLocalizationFourier W k α q := rfl

/-- On every coordinate slice of a same-flavor quadratic kernel, the
remainder is exactly the Fourier Taylor remainder after subtracting its
value and first derivative at the Fermi point. The anchored root coordinate
is included; its derivative and variation vanish because its position is
zero (§5.4.1 [`sec:infrared-scales`]). -/
theorem rgOrderedKernelQuadraticRemainder_coordinateSlice
    (W : RGTranslationInvariantOrderedKernel) (ω axis : Fin 2) (t : ℝ) :
    rgOrderedKernelRemainderFourier W 1 (rgLocalQuadraticLabels ω)
        (rgOrderedKernelCoordinateSlice 1 axis t) =
      rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω)
          (rgOrderedKernelCoordinateSlice 1 axis t) -
        rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω)
          (fun _ => (0, 0)) -
        (t : ℂ) * deriv (fun s : ℝ =>
          rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω)
            (rgOrderedKernelCoordinateSlice 1 axis s)) 0 := by
  let J := rgOrderedKernelFermiJet W 1 (rgLocalQuadraticLabels ω)
  have hex : ∃ ν : Fin 2,
      rgLocalQuadraticLabels ω = rgLocalQuadraticLabels ν := ⟨ω, rfl⟩
  have hinj : Function.Injective rgLocalQuadraticLabels := by
    intro a b hab
    have hzero := congrFun hab 0
    fin_cases a <;> fin_cases b <;>
      simp_all [rgLocalQuadraticLabels]
  have hchoose : Classical.choose hex = ω := by
    apply hinj
    exact (Classical.choose_spec hex).symm
  have hlocal :
      rgOrderedKernelLocalizationFourier W 1 (rgLocalQuadraticLabels ω)
          (rgOrderedKernelCoordinateSlice 1 axis t) =
        J.value + (t : ℂ) * J.firstDerivative 1 axis := by
    fin_cases axis <;>
      simp [rgOrderedKernelLocalizationFourier, hex, hchoose,
        rgOrderedKernelQuadraticLocalJet, rgOrderedKernelFermiJet,
        rgOrderedKernelCoordinateSlice, J]
  rw [rgOrderedKernelRemainder_eq_one_sub_localization, hlocal]
  change rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω)
      (rgOrderedKernelCoordinateSlice 1 axis t) -
      ((rgOrderedKernelFermiJet W 1 (rgLocalQuadraticLabels ω)).value +
        (t : ℂ) * (rgOrderedKernelFermiJet W 1
          (rgLocalQuadraticLabels ω)).firstDerivative 1 axis) =
    rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω)
      (rgOrderedKernelCoordinateSlice 1 axis t) -
      (rgOrderedKernelFermiJet W 1 (rgLocalQuadraticLabels ω)).value -
      (t : ℂ) *
      deriv (fun s : ℝ => rgOrderedKernelFourier W 1
        (rgLocalQuadraticLabels ω) (rgOrderedKernelCoordinateSlice 1 axis s)) 0
  rw [rgOrderedKernelFermiJet_firstDerivative_eq_deriv]
  simp only [rgOrderedKernelFermiJet]
  ring

/-! ## Exact finite-polynomial coefficient coordinates -/

/-- The coefficient of one actual external Grassmann monomial in the
finite-shell polynomial. These are the finite-volume polynomial kernels
before their bulk anchoring or torus identification (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def concreteReferenceScalePolynomialCoordinate
    (M : ConcreteFiniteReferenceModel) (j order : ℕ)
    (s : Finset (Fin (2 * M.n))) : ℂ :=
  (monomialBasis M.n).coord s (concreteReferenceScaleKernel M j order)

/-- The finite polynomial is exactly the sum of its actual ordered
Grassmann monomial coordinates. This is the coefficient-level identification
for the concrete finite-shell recursion, with no infinite-volume limit
claimed. -/
theorem concreteReferenceScaleKernel_eq_sum_polynomialCoordinates
    (M : ConcreteFiniteReferenceModel) (j order : ℕ) :
    concreteReferenceScaleKernel M j order =
      ∑ s : Finset (Fin (2 * M.n)),
        concreteReferenceScalePolynomialCoordinate M j order s • monomialBasis M.n s := by
  exact ((monomialBasis M.n).sum_repr
    (concreteReferenceScaleKernel M j order)).symm

end TiltedIsing.Impl.RG

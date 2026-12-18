-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Finite antiperiodic reference carriers

The finite reference model of `ReferenceDensityTorusSetup.lean` depends on the torus shape only
through five data: the finite set of retained antiperiodic mode labels, the Fourier-generator
normalization (the torus area `|Λ|`), the density normalization `|Λ|⁻²`, the regularized chiral
propagator multiplier on the retained modes, and the phase of a periodic difference frequency at a
position. This file bundles these data as `ReferenceLatticeCarrierDatum` and defines every
finite-model object of the square file — covariances, the finite Fourier multiplication matrix, the
chiral determinant functional, the density Fourier modes and density field, sources, the
density–density interaction and the partition functional — as a function of the datum, by the same
formulas.

The square model (axis-parallel square tori), the general-lattice model on `ℝ² / Bℤ²`
(`ReferenceLatticeTorusSetup.lean`) and GMT20's model on the dimer torus
(`ReferenceLatticeGMT20Bridge.lean`) are three data. The transport lemma
`referenceLatticeCarrierDatum_ext` reduces an identification of two models to the identification of
their data.

Source: the finite cutoff model, for the reference
model of §5.4.1 [`sec:infrared-scales`] the proof of Lemma 5.55 [`lem:reference-density-gaussian`] (GMT20, §4, Eqs. (4.1)–(4.9)).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-- The data on which the finite reference model depends: retained antiperiodic mode labels, the
Fourier-generator normalization `|Λ|`, the density normalization `|Λ|⁻²`, the regularized chiral
propagator multiplier, and the phase `e^{-i⟨q_p,x⟩}` of a periodic difference frequency `p` at a
position `x`. -/
structure ReferenceLatticeCarrierDatum where
  /-- The retained antiperiodic mode labels. -/
  modes : Set (ℤ × ℤ)
  /-- Only finitely many modes are retained. -/
  modes_finite : modes.Finite
  /-- The Fourier-generator normalization, the area of the position torus. -/
  volume : ℂ
  /-- The density Fourier normalization. -/
  densityNorm : ℂ
  /-- The regularized chiral propagator multiplier on retained modes. -/
  multiplier : Bool → {k : ℤ × ℤ // k ∈ modes} → ℂ
  /-- The phase of a periodic difference frequency at a position. -/
  phase : ℝ × ℝ → ℤ × ℤ → ℂ
  volume_ne_zero : volume ≠ 0
  multiplier_ne_zero : ∀ ω k, multiplier ω k ≠ 0
  densityNorm_eq : densityNorm = (volume ^ 2)⁻¹

/-- Two carrier data are equal when their mode sets, normalizations, multipliers (mode by mode)
and phases agree. This is the transport principle for the finite reference model. -/
theorem referenceLatticeCarrierDatum_ext {D D' : ReferenceLatticeCarrierDatum}
    (hS : D.modes = D'.modes) (hc : D.volume = D'.volume) (hd : D.densityNorm = D'.densityNorm)
    (hG : ∀ ω (k : ℤ × ℤ) (h : k ∈ D.modes) (h' : k ∈ D'.modes),
      D.multiplier ω ⟨k, h⟩ = D'.multiplier ω ⟨k, h'⟩)
    (hφ : D.phase = D'.phase) : D = D' := by
  cases D with
  | mk S hS₀ c d G φ hc₀ hG₀ hd₀ =>
  cases D' with
  | mk S' hS₀' c' d' G' φ' hc₀' hG₀' hd₀' =>
  dsimp only at hS hc hd hG hφ
  subst hS hc hd hφ
  have hGG : G = G' := funext fun ω => funext fun k => hG ω k.1 k.2 k.2
  subst hGG
  rfl

/-- The finite type of retained modes of a carrier datum. -/
def ReferenceLatticeCarrierMode (D : ReferenceLatticeCarrierDatum) :=
  {k : ℤ × ℤ // k ∈ D.modes}

noncomputable instance referenceLatticeCarrierModeFinite (D : ReferenceLatticeCarrierDatum) :
    Finite (ReferenceLatticeCarrierMode D) :=
  D.modes_finite.to_subtype

noncomputable instance referenceLatticeCarrierModeFintype (D : ReferenceLatticeCarrierDatum) :
    Fintype (ReferenceLatticeCarrierMode D) := Fintype.ofFinite _

/-- The finite Grassmann algebra of the retained Fourier modes of one chirality. -/
abbrev referenceLatticeCarrierAlgebra (D : ReferenceLatticeCarrierDatum) :=
  Algebra (Fintype.card (ReferenceLatticeCarrierMode D))

/-- An enumeration of the retained Fourier modes by the finite algebra's coordinate type. -/
noncomputable def referenceLatticeCarrierEnumeration (D : ReferenceLatticeCarrierDatum) :
    Fin (Fintype.card (ReferenceLatticeCarrierMode D)) ≃ ReferenceLatticeCarrierMode D :=
  (Fintype.equivFin (ReferenceLatticeCarrierMode D)).symm

/-- A finite Fourier multiplier matrix from its entries in the retained-mode basis. -/
noncomputable def referenceLatticeCarrierFourierMatrix {D : ReferenceLatticeCarrierDatum}
    (a : ReferenceLatticeCarrierMode D → ReferenceLatticeCarrierMode D → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierMode D))) ℂ :=
  fun i j => a (referenceLatticeCarrierEnumeration D i) (referenceLatticeCarrierEnumeration D j)

/-- The finite cutoff covariance of the Fourier generators, `|Λ|` times the propagator multiplier
(GMT20 (4.7), with `L²` replaced by the torus area). -/
noncomputable def referenceLatticeCarrierCovarianceMatrix (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierMode D))) ℂ :=
  Matrix.diagonal (fun i => D.volume * D.multiplier ω (referenceLatticeCarrierEnumeration D i))

/-- The same covariance in the orthonormal mode basis `|Λ|^{-1/2} e^{i⟨q,x⟩}`. -/
noncomputable def referenceLatticeCarrierOrthonormalCovarianceMatrix
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierMode D))) ℂ :=
  Matrix.diagonal (fun i => D.multiplier ω (referenceLatticeCarrierEnumeration D i))

/-- The Fourier-generator covariance is `|Λ|` times the orthonormal-mode multiplier. -/
theorem referenceLatticeCarrierCovarianceMatrix_eq_scaled_orthonormal
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) :
    referenceLatticeCarrierCovarianceMatrix D ω =
      D.volume • referenceLatticeCarrierOrthonormalCovarianceMatrix D ω := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [referenceLatticeCarrierCovarianceMatrix,
      referenceLatticeCarrierOrthonormalCovarianceMatrix, Matrix.smul_apply]
  · simp [referenceLatticeCarrierCovarianceMatrix,
      referenceLatticeCarrierOrthonormalCovarianceMatrix, Matrix.smul_apply, hij]

/-- The finite Fourier matrix of multiplication by `A`, with the density normalization `|Λ|⁻²`
and the `k - k'` argument. -/
noncomputable def referenceLatticeCarrierMultiplicationMatrix (D : ReferenceLatticeCarrierDatum)
    (aHat : (ℤ × ℤ) → ℂ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierMode D))) ℂ :=
  fun i j => D.densityNorm * aHat
    ((referenceLatticeCarrierEnumeration D i).1 - (referenceLatticeCarrierEnumeration D j).1)

/-- The inverse free kernel has nonzero determinant. -/
theorem referenceLatticeCarrierKernelDet_ne_zero (D : ReferenceLatticeCarrierDatum) (ω : Bool) :
    (referenceLatticeCarrierCovarianceMatrix D ω)⁻¹.det ≠ 0 := by
  have hG : (referenceLatticeCarrierCovarianceMatrix D ω).det ≠ 0 := by
    rw [referenceLatticeCarrierCovarianceMatrix, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact mul_ne_zero D.volume_ne_zero (D.multiplier_ne_zero ω _)
  exact isUnit_iff_ne_zero.mp
    (Matrix.isUnit_nonsing_inv_det (A := referenceLatticeCarrierCovarianceMatrix D ω)
      (isUnit_iff_ne_zero.mpr hG))

/-- The normalized finite-volume chiral determinant functional `∫ P_N(dψ) e^{∫ Aρ}`. -/
noncomputable def referenceLatticeCarrierChiralPartition (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) : ℂ :=
  let G := referenceLatticeCarrierCovarianceMatrix D ω
  let A := referenceLatticeCarrierMultiplicationMatrix D aHat
  referenceDensityFiniteGaussianIntegral G⁻¹ A (referenceLatticeCarrierKernelDet_ne_zero D ω)

/-- The finite-mode Grassmann identity `∫ P_N e^{∫ Aρ} = det(1 - G_N A)` on a carrier. -/
theorem referenceLatticeCarrierChiralPartition_eq_det (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierChiralPartition D ω aHat =
      Matrix.det (1 - referenceLatticeCarrierCovarianceMatrix D ω *
        referenceLatticeCarrierMultiplicationMatrix D aHat) := by
  have hK := referenceLatticeCarrierKernelDet_ne_zero D ω
  have hGUnit : IsUnit (referenceLatticeCarrierCovarianceMatrix D ω).det :=
    (Matrix.isUnit_nonsing_inv_det_iff).mp (isUnit_iff_ne_zero.mpr hK)
  unfold referenceLatticeCarrierChiralPartition
  dsimp only
  rw [referenceDensityFiniteGaussianIntegral_eq_det,
    Matrix.nonsing_inv_nonsing_inv (A := referenceLatticeCarrierCovarianceMatrix D ω) hGUnit]

/-- A retained-mode index carrying its chirality. -/
abbrev ReferenceLatticeCarrierFieldMode (D : ReferenceLatticeCarrierDatum) :=
  Bool × ReferenceLatticeCarrierMode D

/-- The canonical finite coordinate map for both chiralities of all retained modes. -/
noncomputable def referenceLatticeCarrierFieldModeEquiv (D : ReferenceLatticeCarrierDatum) :
    ReferenceLatticeCarrierFieldMode D ≃
      Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)) := Fintype.equivFin _

/-- Decode a finite Grassmann coordinate as its chirality and retained momentum. -/
noncomputable def referenceLatticeCarrierDecode (D : ReferenceLatticeCarrierDatum)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
    ReferenceLatticeCarrierFieldMode D := (referenceLatticeCarrierFieldModeEquiv D).symm i

/-- The Fourier coefficient of a density insertion on the full retained carrier, with the density
normalization `|Λ|⁻²`. -/
noncomputable def referenceLatticeCarrierDensityMatrix (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (p : ℤ × ℤ) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  fun i j =>
    let a := referenceLatticeCarrierDecode D i
    let b := referenceLatticeCarrierDecode D j
    if a.1 = ω ∧ b.1 = ω ∧
        (a.2.1.1 - b.2.1.1, a.2.1.2 - b.2.1.2) = p then
      D.densityNorm else 0

/-- The finite Grassmann density Fourier mode `ρ_ω(p)` on the retained carrier. -/
noncomputable def referenceLatticeCarrierDensityFourier (D : ReferenceLatticeCarrierDatum)
    (ω : Bool) (p : ℤ × ℤ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  bilinearForm _ (referenceLatticeCarrierDensityMatrix D ω p)

/-- The finite-cutoff density field `ρ_ω(x) = ψ⁺_{x,ω} ψ⁻_{x,ω}` as a trigonometric polynomial in
the retained Grassmann modes. -/
noncomputable def referenceLatticeCarrierDensity (D : ReferenceLatticeCarrierDatum) (ω : Bool)
    (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ∑ p ∈ (Finset.univ : Finset (ReferenceLatticeCarrierMode D ×
      ReferenceLatticeCarrierMode D)).image
        (fun ij => (ij.1.1.1 - ij.2.1.1, ij.1.1.2 - ij.2.1.2)),
    (D.phase x p) • referenceLatticeCarrierDensityFourier D ω p

/-- The source insertion `Σ_ω ∫ J_ω ρ_ω` in the finite Grassmann algebra. -/
noncomputable def referenceLatticeCarrierSourceInsertion (D : ReferenceLatticeCarrierDatum)
    (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ∑ a ∈ J, a.coefficient • referenceLatticeCarrierDensityFourier D a.chirality a.momentum

/-- The finite set of periodic frequencies that occur as differences of retained modes. -/
noncomputable def referenceLatticeCarrierDifferenceSet (D : ReferenceLatticeCarrierDatum) :
    Finset (ℤ × ℤ) :=
  (Finset.univ : Finset (ReferenceLatticeCarrierMode D × ReferenceLatticeCarrierMode D)).image
    (fun ij => (ij.1.1.1 - ij.2.1.1, ij.1.1.2 - ij.2.1.2))

/-- The finite-cutoff density–density interaction `g |Λ| Σ_p v̂(p) ρ_+(p) ρ_-(-p)`. -/
noncomputable def referenceLatticeCarrierInteraction (D : ReferenceLatticeCarrierDatum) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  ∑ p ∈ referenceLatticeCarrierDifferenceSet D,
    (g * D.volume * vHat p) •
      (referenceLatticeCarrierDensityFourier D true p *
        referenceLatticeCarrierDensityFourier D false (-p))

/-- The finite Grassmann interaction and source combined. -/
noncomputable def referenceLatticeCarrierInsertion (D : ReferenceLatticeCarrierDatum) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D)) :=
  referenceLatticeCarrierInteraction D g vHat + referenceLatticeCarrierSourceInsertion D J

private theorem referenceLatticeCarrierDegree_mem_even_zeroScalar {n k : ℕ}
    (V : Algebra n) (hV : V ∈ ⋀[ℂ]^k (GeneratorSpace n))
    (hk : Even k) (hkpos : 0 < k) :
    GrassmannEven V ∧ grassmannScalarPart n V = 0 := by
  have hEven : GrassmannEven V := by
    intro s hs
    apply monomialBasis_repr_eq_zero_of_mem_exteriorPower V hV s
    intro hcard
    exact hs (hcard ▸ hk)
  have hScalar : grassmannScalarPart n V = 0 := by
    change (monomialBasis n).repr V ∅ = 0
    apply monomialBasis_repr_eq_zero_of_mem_exteriorPower V hV ∅
    simpa using Nat.ne_of_gt hkpos
  exact ⟨hEven, hScalar⟩

private theorem referenceLatticeCarrierGrassmannEven_smul {n : ℕ} {V : Algebra n}
    (c : ℂ) (hV : GrassmannEven V) : GrassmannEven (c • V) := by
  intro s hs
  rw [map_smul, Finsupp.smul_apply, hV s hs]
  simp

private theorem referenceLatticeCarrierGrassmannEven_sum {n : ℕ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → Algebra n)
    (h : ∀ a ∈ s, GrassmannEven (f a)) :
    GrassmannEven (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GrassmannEven]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact GrassmannEven.add (h a (Finset.mem_insert_self a s))
        (ih (by intro b hb; exact h b (Finset.mem_insert_of_mem hb)))

/-- The finite source insertion is an even, scalar-free Grassmann element. -/
theorem referenceLatticeCarrierSourceInsertion_even_zeroScalar
    (D : ReferenceLatticeCarrierDatum) (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceLatticeCarrierSourceInsertion D J) ∧
      grassmannScalarPart _ (referenceLatticeCarrierSourceInsertion D J) = 0 := by
  constructor
  · apply referenceLatticeCarrierGrassmannEven_sum
    intro a _
    exact referenceLatticeCarrierGrassmannEven_smul a.coefficient
      (bilinearForm_even (referenceLatticeCarrierDensityMatrix D a.chirality a.momentum))
  · rw [referenceLatticeCarrierSourceInsertion, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul, referenceLatticeCarrierDensityFourier,
      grassmannScalarPart_bilinearForm_eq_zero]
    simp

/-- The product of two retained density Fourier modes has pure exterior degree four. -/
private theorem referenceLatticeCarrierDensityProduct_degree_four
    (D : ReferenceLatticeCarrierDatum) (ω ω' : Bool) (p q : ℤ × ℤ) :
    referenceLatticeCarrierDensityFourier D ω p * referenceLatticeCarrierDensityFourier D ω' q ∈
      ⋀[ℂ]^4 (GeneratorSpace (Fintype.card (ReferenceLatticeCarrierFieldMode D))) := by
  have h := SetLike.mul_mem_graded
    (bilinearForm_mem_exteriorPower (referenceLatticeCarrierDensityMatrix D ω p))
    (bilinearForm_mem_exteriorPower (referenceLatticeCarrierDensityMatrix D ω' q))
  simpa [referenceLatticeCarrierDensityFourier, Nat.add_comm] using h

/-- The density–density interaction is an even, scalar-free Grassmann element. -/
theorem referenceLatticeCarrierInteraction_even_zeroScalar (D : ReferenceLatticeCarrierDatum)
    (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    GrassmannEven (referenceLatticeCarrierInteraction D g vHat) ∧
      grassmannScalarPart _ (referenceLatticeCarrierInteraction D g vHat) = 0 := by
  have hterm (p : ℤ × ℤ) :=
    referenceLatticeCarrierDegree_mem_even_zeroScalar _
      (Submodule.smul_mem _ (g * D.volume * vHat p)
        (referenceLatticeCarrierDensityProduct_degree_four D true false p (-p)))
      (by norm_num) (by norm_num)
  constructor
  · apply referenceLatticeCarrierGrassmannEven_sum
    intro p _
    exact (hterm p).1
  · rw [referenceLatticeCarrierInteraction, map_sum]
    exact Finset.sum_eq_zero (fun p _ => (hterm p).2)

/-- The complete finite insertion is an even, scalar-free Grassmann element. -/
theorem referenceLatticeCarrierInsertion_even_zeroScalar (D : ReferenceLatticeCarrierDatum)
    (g : ℂ) (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    GrassmannEven (referenceLatticeCarrierInsertion D g vHat J) ∧
      grassmannScalarPart _ (referenceLatticeCarrierInsertion D g vHat J) = 0 :=
  ⟨GrassmannEven.add (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).1
      (referenceLatticeCarrierSourceInsertion_even_zeroScalar D J).1,
    grassmannScalarPart_add_eq_zero
      (referenceLatticeCarrierInteraction_even_zeroScalar D g vHat).2
      (referenceLatticeCarrierSourceInsertion_even_zeroScalar D J).2⟩

/-- Fourier-generator covariance on the complete two-chirality retained-mode space. -/
noncomputable def referenceLatticeCarrierFullCovariance (D : ReferenceLatticeCarrierDatum) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  Matrix.diagonal (fun i =>
    D.volume * D.multiplier (referenceLatticeCarrierDecode D i).1
      (referenceLatticeCarrierDecode D i).2)

/-- The full finite cutoff kernel is the inverse covariance on both chiralities. -/
noncomputable def referenceLatticeCarrierFullKernel (D : ReferenceLatticeCarrierDatum) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  (referenceLatticeCarrierFullCovariance D)⁻¹

/-- The full covariance has nonzero determinant. -/
theorem referenceLatticeCarrierFullCovariance_det_ne_zero (D : ReferenceLatticeCarrierDatum) :
    (referenceLatticeCarrierFullCovariance D).det ≠ 0 := by
  rw [referenceLatticeCarrierFullCovariance, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact mul_ne_zero D.volume_ne_zero (D.multiplier_ne_zero _ _)

/-- The full finite kernel is invertible. -/
theorem referenceLatticeCarrierFullKernelDet_ne_zero (D : ReferenceLatticeCarrierDatum) :
    (referenceLatticeCarrierFullKernel D).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det
    (A := referenceLatticeCarrierFullCovariance D)
    (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullCovariance_det_ne_zero D)))

/-- The covariance read by Wick contraction is the full Fourier-generator covariance. -/
theorem referenceLatticeCarrierFullKernel_inv_transpose (D : ReferenceLatticeCarrierDatum) :
    ((referenceLatticeCarrierFullKernel D)⁻¹).transpose =
      referenceLatticeCarrierFullCovariance D := by
  rw [referenceLatticeCarrierFullKernel, Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (referenceLatticeCarrierFullCovariance_det_ne_zero D))]
  simp only [referenceLatticeCarrierFullCovariance, Matrix.diagonal_transpose]

/-- The finite-cutoff partition functional `Z(J; g)` on a carrier: the normalized Grassmann
Gaussian expectation of `exp(V + J)`. -/
noncomputable def referenceLatticeCarrierPartition (D : ReferenceLatticeCarrierDatum) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) : ℂ :=
  gaussianExpectation (referenceLatticeCarrierFullKernel D)
    (referenceLatticeCarrierFullKernelDet_ne_zero D)
    (grassmannExp (referenceLatticeCarrierInsertion D g vHat J)
      (referenceLatticeCarrierInsertion_even_zeroScalar D g vHat J).1
      (referenceLatticeCarrierInsertion_even_zeroScalar D g vHat J).2)

end TiltedIsing.Impl.RG

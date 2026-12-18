-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeCarrier
public import TiltedIsing.Impl.RG.ReferenceDensityGrassmannHS
public import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # The oriented auxiliary source on the finite Ward carrier -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The retained difference labels index the covariance coordinates. -/
abbrev ReferenceLatticeWardDifference (D : ReferenceLatticeCarrierDatum) :=
  {p // p ∈ referenceLatticeCarrierDifferenceSet D}

/-- Enumeration for the two Gaussian families in the finite Grassmann identity. -/
@[expose] noncomputable def referenceLatticeWardDifferenceEnumeration (D : ReferenceLatticeCarrierDatum) :
    Fin (Fintype.card (ReferenceLatticeWardDifference D)) ≃ ReferenceLatticeWardDifference D :=
  (Fintype.equivFin _).symm

/-- Scale of each real component in integral Fourier normalization. -/
@[expose] noncomputable def referenceLatticeWardAuxiliaryScale (V : ℝ)
    (s : (ℤ × ℤ) → ℝ) (p : ℤ × ℤ) : ℝ :=
  Real.sqrt (V * s p / 2)

/-- One independent real coordinate for each of the two components at each retained label. -/
abbrev ReferenceLatticeWardGaussianCoordinate (D : ReferenceLatticeCarrierDatum) :=
  Fin (Fintype.card (ReferenceLatticeWardDifference D)) ⊕
    Fin (Fintype.card (ReferenceLatticeWardDifference D))

/-- The Grassmann bilinear matrix coupled to one real Gaussian coordinate. -/
@[expose] noncomputable def referenceLatticeWardAuxiliaryMatrix (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (α : ℂ) (i : ReferenceLatticeWardGaussianCoordinate D) :
    Matrix (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
      (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) ℂ :=
  let matrix := fun j =>
    let p := (referenceLatticeWardDifferenceEnumeration D j).val
    (referenceLatticeCarrierDensityMatrix D true p,
      referenceLatticeCarrierDensityMatrix D false (-p))
  let scale := fun j => (referenceLatticeWardAuxiliaryScale V s
    (referenceLatticeWardDifferenceEnumeration D j).val : ℂ)
  i.elim (fun j => (α * scale j) • ((matrix j).1 + (matrix j).2))
    (fun j => (Complex.I * α * scale j) • ((matrix j).1 - (matrix j).2))

/-- The finite list of real and imaginary auxiliary coefficients, using the same
complex coupling parameter in both chiral sectors. The second sector uses the reflected
density label. -/
@[expose] noncomputable def referenceLatticeWardAuxiliarySource (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (α : ℂ) :
    List (Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :=
  let p := fun i => (referenceLatticeWardDifferenceEnumeration D i).val
  referenceDensityGrassmannAuxiliarySource α
    (fun i => referenceLatticeWardAuxiliaryScale V s (p i))
    (fun i => referenceLatticeCarrierDensityMatrix D true (p i))
    (fun i => referenceLatticeCarrierDensityMatrix D false (-p i))

/-- The finite Grassmann Gaussian moment equals the exponential of the actual oriented
density interaction. At every retained transfer the factor (2,mathrm{scale}^2) supplies
one power of the physical area. -/
theorem referenceLatticeWardAuxiliarySource_moment_eq_exp (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (hV : 0 ≤ V) (hDV : D.volume = (V : ℂ))
    (s : (ℤ × ℤ) → ℝ) (hs : ∀ p, 0 ≤ s p) (α : ℂ) :
    referenceDensityNilpotentGaussianExpectation
        (Fintype.card (ReferenceLatticeCarrierFieldMode D) + 1)
        (referenceLatticeWardAuxiliarySource D V s α) =
      IsNilpotent.exp (referenceLatticeCarrierInteraction D (α ^ 2) (fun p => (s p : ℂ))) := by
  rw [referenceLatticeWardAuxiliarySource, referenceDensityGrassmannHubbardStratonovich]
  congr 1
  unfold referenceLatticeCarrierInteraction
  let f := fun p => (α ^ 2 * D.volume * (s p : ℂ)) •
    (referenceLatticeCarrierDensityFourier D true p *
      referenceLatticeCarrierDensityFourier D false (-p))
  change _ = ∑ p ∈ referenceLatticeCarrierDifferenceSet D, f p
  refine Eq.trans ?_ (Finset.sum_subtype (p := (· ∈ referenceLatticeCarrierDifferenceSet D))
    (F := inferInstanceAs (Fintype (ReferenceLatticeWardDifference D)))
    (referenceLatticeCarrierDifferenceSet D) (fun _ => Iff.rfl) f).symm
  apply Fintype.sum_equiv (referenceLatticeWardDifferenceEnumeration D)
  intro i
  dsimp only [f]
  dsimp only [referenceLatticeCarrierDensityFourier]
  have hscale : (referenceLatticeWardAuxiliaryScale V s
      (referenceLatticeWardDifferenceEnumeration D i).val) ^ 2 =
      V * s (referenceLatticeWardDifferenceEnumeration D i).val / 2 :=
    Real.sq_sqrt (div_nonneg (mul_nonneg hV (hs _)) (by norm_num))
  rw [← Complex.ofReal_pow, hscale, hDV]
  push_cast
  congr 1
  ring

/-- The coefficientwise Gaussian expectation is the product over the real-coordinate index. -/
theorem referenceLatticeWardAuxiliarySource_moment_eq_prod (D : ReferenceLatticeCarrierDatum)
    (V : ℝ) (s : (ℤ × ℤ) → ℝ) (α : ℂ) (b : ℕ)
    (a : ReferenceLatticeWardGaussianCoordinate D →
      Algebra.even (Fintype.card (ReferenceLatticeCarrierFieldMode D)))
    (ha : ∀ i, (a i : Algebra _) = bilinearForm _
      (referenceLatticeWardAuxiliaryMatrix D V s α i)) :
    referenceDensityNilpotentGaussianExpectation b (referenceLatticeWardAuxiliarySource D V s α) =
      (↑(∏ i, ∑ k ∈ Finset.range b,
        referenceDensityGaussianMomentWeight k • a i ^ (2 * k)) : Algebra _) := by
  rw [Fintype.prod_sum_type]
  simp only [referenceDensityNilpotentGaussianExpectation, referenceLatticeWardAuxiliarySource,
    referenceDensityGrassmannAuxiliarySource, List.map_append, List.prod_append, List.map_ofFn]
  change _ = (Algebra.even _).val (_ * _)
  rw [map_mul]
  simp only [← List.prod_ofFn, ← List.prod_hom, List.map_ofFn, Function.comp_def,
    map_sum, map_pow, map_rat_smul]
  simp only [Subalgebra.coe_val, ha, referenceLatticeWardAuxiliaryMatrix, Sum.elim_inl,
    Sum.elim_inr, referenceDensityGrassmannAuxiliaryLinear, referenceDensityGrassmannAuxiliaryImaginary]
  rfl

end TiltedIsing.Impl.RG

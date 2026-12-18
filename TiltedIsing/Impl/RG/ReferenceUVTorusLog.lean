-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVGaussianPartitionSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import Mathlib.Tactic

/-! # Labeled logarithm for the normalized reference band

Polarize the bare density interaction and the source
insertions before taking their connected coefficient. The cutoff on
the test generator space is independent of the integrated band.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann MvPowerSeries

/-- Substitution of integrated plus retained fields preserves parity. -/
theorem referenceUV_externalSubstitution_parityMap {n d : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (x : Algebra n) :
    parityMap _ (referenceUV_externalSubstitution P x) =
      referenceUV_externalSubstitution P (parityMap _ x) := by
  let f := LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
    (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P
  change ((parityMap _).comp (ExteriorAlgebra.map f)) x =
    ((ExteriorAlgebra.map f).comp (parityMap _)) x
  congr 1
  simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
    LinearMap.id_comp, LinearMap.comp_id]

/-- A reference density Fourier mode is even. -/
theorem referenceUV_densityFourier_even (L : ℝ) (hL : 0 < L) (M : ℕ)
    (a : Bool × (ℤ × ℤ)) :
    GrassmannEven (referenceDensityTorusDensityFourier L hL M a.1 a.2) := by
  have h := (referenceDensityTorusSourceInsertion_even_zeroScalar L hL M
    {⟨a.1, a.2, 1⟩}).1
  simpa [referenceDensityTorusSourceInsertion] using h

/-- The unlogged partition series for the actual normalized band, with
the test generator space independent of the integrated cutoff. -/
@[expose] noncomputable def referenceUV_torusPartitionSeries (L : ℝ) (hL : 0 < L)
    (h N : ℤ) (M : ℕ) {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) : MvPowerSeries V (Algebra.even d) :=
  referenceUV_gaussianPartitionSeries (-referenceUV_bandCovariance L hL h N M)
    (fun i => referenceUV_externalSubstitution P (X i)) (fun i => by
      rw [referenceUV_externalSubstitution_parityMap, (grassmannEven_iff_parityMap _).mp (heven i)])

/-- The full labeled log coefficient with arbitrary surviving probes. -/
@[expose] noncomputable def referenceUV_torusLabeledLog (L : ℝ) (hL : 0 < L)
    (h N : ℤ) (M : ℕ) {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) : Algebra d :=
  ((coeff (referenceUV_labelIndex (Finset.univ : Finset V))
    (referenceUV_finiteLog (Fintype.card V)
      (referenceUV_torusPartitionSeries L hL h N M P X heven - 1)) : Algebra.even d) : Algebra d)

/-- For the actual band and substitution the labeled logarithm equals
the normalized Berezin cumulant. In particular the labels may consist
of copies of the bare interaction and the selected source directions. -/
theorem referenceUV_torusLabeledLog_eq_cumulant (L : ℝ) (hL : 0 < L)
    (h N : ℤ) (M : ℕ) {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    referenceUV_torusLabeledLog L hL h N M P X heven =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i => referenceUV_externalSubstitution P (X i)) :=
  referenceUV_gaussianPartitionSeries_log_coeff _ _ _

/-- Label the coupling insertions before the selected Fourier source
directions. Repeated directions remain separate labels. -/
@[expose] noncomputable def referenceUV_torusInsertionWord (L : ℝ) (hL : 0 < L) (M : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) :
    List (Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :=
  List.replicate r (referenceDensityTorusInteraction L hL M 1 vHat) ++
    directions.map (fun a => referenceDensityTorusDensityFourier L hL M a.1 a.2)

/-- Complete interaction and density insertions both have even parity. -/
theorem referenceUV_torusInsertionWord_even (L : ℝ) (hL : 0 < L) (M : ℕ)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ)))
    (i : Fin (referenceUV_torusInsertionWord L hL M vHat r directions).length) :
    GrassmannEven ((referenceUV_torusInsertionWord L hL M vHat r directions).get i) := by
  have hi := List.get_mem (referenceUV_torusInsertionWord L hL M vHat r directions) i
  generalize (referenceUV_torusInsertionWord L hL M vHat r directions).get i = x at hi ⊢
  rw [referenceUV_torusInsertionWord, List.mem_append] at hi
  rcases hi with hi | hi
  · have hx := (List.mem_replicate.mp hi).2
    rw [hx]
    exact (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 vHat).1
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact referenceUV_densityFourier_even L hL M a

/-- Before taking the log, polarization of the interaction and source
word gives exactly the existing finite-band partition coefficient. -/
theorem referenceUV_torusPartitionSeries_fullLabel_eq_moment
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) :
    let X := referenceUV_torusInsertionWord L hL M vHat r directions
    (r.factorial : ℂ)⁻¹ •
      ((coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin X.length)))
        (referenceUV_torusPartitionSeries L hL h N M P X.get
          (referenceUV_torusInsertionWord_even L hL M vHat r directions)) : Algebra.even d) :
        Algebra d) =
      referenceUV_torusMoment L hL h N M P vHat r directions := by
  dsimp only
  rw [referenceUV_torusPartitionSeries, referenceUV_gaussianPartitionSeries_squarefree]
  let X := referenceUV_torusInsertionWord L hL M vHat r directions
  let A := referenceUV_externalSubstitution P
  let C := -referenceUV_bandCovariance L hL h N M
  change (r.factorial : ℂ)⁻¹ •
      externalCovarianceFunctional C (((Finset.univ : Finset (Fin X.length)).sort (· ≤ ·)).map
        (A ∘ X.get)).prod = _
  rw [Fin.sort_univ, ← List.ofFn_id, List.map_ofFn]
  change (r.factorial : ℂ)⁻¹ • externalCovarianceFunctional C
      (List.ofFn (A ∘ X.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get, ← map_list_prod]
  unfold X referenceUV_torusInsertionWord
  rw [List.prod_append, List.prod_replicate]
  rfl

/-- Coefficient of the indicated coupling power in the connected
reference generating integral, after the listed source derivatives.
The coupling factorial removes the polarization of its identical labels. -/
@[expose] noncomputable def referenceUV_torusConnectedCoefficient
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (vHat : (ℤ × ℤ) → ℂ) (r : ℕ) (directions : List (Bool × (ℤ × ℤ))) : Algebra d :=
  (r.factorial : ℂ)⁻¹ • referenceUV_torusLabeledLog L hL h N M P
    (referenceUV_torusInsertionWord L hL M vHat r directions).get
    (referenceUV_torusInsertionWord_even L hL M vHat r directions)

end TiltedIsing.Impl.RG

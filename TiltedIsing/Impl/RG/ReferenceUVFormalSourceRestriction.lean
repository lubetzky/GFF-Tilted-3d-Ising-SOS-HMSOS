-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Tactic

/-! # Restriction to the occupied formal labels

A polarized incoming vertex only uses its own coupling and source
labels. Its coefficient in the whole common-carrier action is the
full-label coefficient of that smaller action.
-/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.RG

private theorem killCompl_constantCoeff {V U A : Type*} [CommRing A]
    (e : U ↪ V) (Z : MvPowerSeries V A) :
    (killCompl e Z).constantCoeff = Z.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
    coeff_zero_eq_constantCoeff_apply]

private theorem embDomain_degree {V U : Type*} (e : U ↪ V) (a : U →₀ ℕ) :
    (Finsupp.embDomain e a).degree = a.degree := by
  classical
  simp [Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map]

/-- Setting all omitted labels to zero commutes with the formal
logarithm. Each coefficient is proved in its finite Taylor polynomial. -/
theorem referenceUV_formalSourceLog_killCompl {V U A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (e : U ↪ V) (Z : MvPowerSeries V A) (hZ : Z.constantCoeff = 1) :
    killCompl e (referenceUV_formalSourceLog Z) =
      referenceUV_formalSourceLog (killCompl e Z) := by
  have hz : (killCompl e Z).constantCoeff = 1 := (killCompl_constantCoeff e Z).trans hZ
  apply MvPowerSeries.ext
  intro a
  rw [coeff_killCompl, referenceUV_formalSourceLog_coeff_eq_finiteLog _ hZ _ a.degree
    (embDomain_degree e a).le,
    referenceUV_formalSourceLog_coeff_eq_finiteLog _ hz _ a.degree le_rfl, ← coeff_killCompl]
  congr 1
  simp only [referenceUV_finiteLog, map_sum, AlgHom.map_smul_of_tower, map_pow, map_sub, map_one]

open Grassmann

/-- Restricting the Gaussian partition series to a subfamily literally
restricts its insertion family. The shared Grassmann carrier and
Gaussian functional are unchanged. -/
theorem referenceUV_gaussianPartitionSeries_killCompl {V U : Type*}
    [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U]
    {n d : ℕ} (e : U ↪o V) (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, parityMap _ (X i) = X i) :
    killCompl e.toEmbedding (referenceUV_gaussianPartitionSeries C X hX) =
      referenceUV_gaussianPartitionSeries C (X ∘ e) (fun i => hX (e i)) := by
  apply MvPowerSeries.ext
  intro a
  rw [coeff_killCompl]
  apply Subtype.ext
  simp only [coeff_apply, referenceUV_gaussianPartitionSeries, Finsupp.support_embDomain]
  have hs : (a.support.sort (· ≤ ·)).map e.toEmbedding =
      (a.support.map e.toEmbedding).sort (· ≤ ·) :=
    Finset.map_sort _ _ _ _ (fun _ _ _ _ => e.le_iff_le.symm)
  rw [← hs]
  simp only [List.map_map, Function.comp_def, Finsupp.embDomain_apply_self]
  rfl

/-- The common-carrier log restricted to the labels of any incoming
block is its ordinary log on that same carrier. This gives one
readout for all polarized blocks needed by a shell coefficient. -/
theorem referenceUV_torusFormalLog_killCompl {V U : Type*}
    [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U]
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} (e : U ↪o V)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    killCompl e.toEmbedding
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) =
      referenceUV_formalSourceLog
        (referenceUV_torusPartitionSeries L hL h N M P (X ∘ e) (fun i => heven (e i))) := by
  rw [referenceUV_formalSourceLog_killCompl _
    _ (referenceUV_torusPartitionSeries_constantCoeff L hL h N M P X heven)]
  congr 1
  exact referenceUV_gaussianPartitionSeries_killCompl _ _ _ _

/-- The square-free coefficient on any selected set of incoming
labels reads the Gaussian cumulant of exactly those insertions. -/
theorem referenceUV_torusFormalLog_coeff_labels_eq_cumulant {V : Type*}
    [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h N : ℤ) (M : ℕ)
    {d : ℕ} (S : Finset V)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (heven : ∀ i, GrassmannEven (X i)) :
    ((coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P X heven)) :
      Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h N M)
        (fun i : S => referenceUV_externalSubstitution P (X i)) := by
  classical
  let e : S ↪o V := OrderEmbedding.subtype _
  have he : Finsupp.embDomain e.toEmbedding
      (referenceUV_labelIndex (Finset.univ : Finset S)) = referenceUV_labelIndex S := by
    ext i
    by_cases hi : i ∈ S
    · let j : S := ⟨i, hi⟩
      change Finsupp.embDomain e.toEmbedding _ (e.toEmbedding j) = _
      rw [Finsupp.embDomain_apply_self]
      simp [hi]
    · have ho : i ∉ Set.range e.toEmbedding := by
        rintro ⟨j, rfl⟩
        exact hi j.property
      rw [Finsupp.embDomain_of_notMem_range _ _ _ ho]
      simp [hi]
  rw [← he, ← coeff_killCompl, referenceUV_torusFormalLog_killCompl L hL h N M e P X heven]
  exact referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant L hL h N M P (X ∘ e)
    (fun i => heven (e i))

end TiltedIsing.Impl.RG

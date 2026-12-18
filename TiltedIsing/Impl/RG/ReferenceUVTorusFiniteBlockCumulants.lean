-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalLinearExpRestriction
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingDegrees
import Mathlib.Tactic

/-! # Exact finite connected expansion on the common torus carrier -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem labelIndex_embDomain {V I : Type*}
    (e : I ↪ V) (S : Finset I) :
    Finsupp.embDomain e (referenceUV_labelIndex S) = referenceUV_labelIndex (S.map e) := by
  classical
  ext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [Finsupp.embDomain_apply_self]
    simp
  · rw [Finsupp.embDomain_of_notMem_range e _ i hi]
    have h : i ∉ S.map e := fun hh => hi (by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hh
      exact ⟨j, rfl⟩)
    simp [h]

private theorem formalSourceLog_coeff_congr_labels {V A : Type*}
    [Fintype V] [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (Z T : MvPowerSeries V A) (hZ : Z.constantCoeff = 1) (hT : T.constantCoeff = 1)
    (h : ∀ S : Finset V, coeff (referenceUV_labelIndex S) Z = coeff (referenceUV_labelIndex S) T)
    (S : Finset V) :
    coeff (referenceUV_labelIndex S) (referenceUV_formalSourceLog Z) =
      coeff (referenceUV_labelIndex S) (referenceUV_formalSourceLog T) := by
  classical
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have he : (Finset.univ : Finset S).map e = S := by
    ext i
    simp [e]
  let d := referenceUV_labelIndex (Finset.univ : Finset S)
  have hck (F : MvPowerSeries V A) :
      coeff d (killCompl e F) = coeff (referenceUV_labelIndex S) F := by
    dsimp only [d]
    rw [coeff_killCompl, labelIndex_embDomain, he]
  rw [← hck (referenceUV_formalSourceLog Z), ← hck (referenceUV_formalSourceLog T),
    referenceUV_formalSourceLog_killCompl e Z hZ,
    referenceUV_formalSourceLog_killCompl e T hT]
  have hc (F : MvPowerSeries V A) :
      (killCompl e F).constantCoeff = F.constantCoeff := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl,
      Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply]
  rw [referenceUV_formalSourceLog_coeff_eq_finiteLog _ ((hc Z).trans hZ) _ d.degree le_rfl,
    referenceUV_formalSourceLog_coeff_eq_finiteLog _ ((hc T).trans hT) _ d.degree le_rfl]
  apply referenceUV_finiteLog_congr_squarefree
  intro U
  rw [map_sub, map_sub, coeff_killCompl, coeff_killCompl, labelIndex_embDomain, h]

/-- The auxiliary shell coefficient with a square-free list of
incoming labels is their connected cumulant on the physical shell. -/
theorem referenceUV_torusShellStep_linear_coeff_eq_cumulant
    {I : Type*} [Fintype I] [LinearOrder I] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h k : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : I → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) (S : Finset I) :
    let E := referenceUV_evenTorusExpectation L hL h k M P
    let F : MvPowerSeries I _ := ∑ i, monomial (Finsupp.single i 1) (X i)
    ((coeff (referenceUV_labelIndex S) (referenceUV_formalSourceShellStep E.toAddMonoidHom F) :
      Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
        (fun i : S => referenceUV_externalSubstitution P (X i).val) := by
  classical
  intro E F
  let Z := referenceUV_multivariateSeriesMap E.toAddMonoidHom (referenceUV_formalSourceExp F)
  let T := referenceUV_torusPartitionSeries L hL h k M P (fun i => (X i).val) (fun i => (X i).property)
  have hT₀ : T.constantCoeff = 1 :=
    referenceUV_torusPartitionSeries_constantCoeff L hL h k M P _ _
  have hread (U : Finset I) : coeff (referenceUV_labelIndex U) Z = coeff (referenceUV_labelIndex U) T := by
    have hZ : coeff (referenceUV_labelIndex U) Z = E (∏ i ∈ U, X i) := by
      change E (coeff (referenceUV_labelIndex U) (referenceUV_formalSourceExp F)) = _
      rw [referenceUV_formalLinearExp_squarefree U X]
    rw [hZ]
    apply Subtype.ext
    unfold T referenceUV_torusPartitionSeries
    rw [referenceUV_gaussianPartitionSeries_squarefree]
    let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let A : Algebra.even n →ₐ[ℂ] GaussianExternalAlgebra n d :=
      (referenceUV_externalSubstitution P).comp (Algebra.even n).val
    let H := externalCovarianceFunctional (-referenceUV_bandCovariance L hL h k M) (d := d)
    change H (A (∏ i ∈ U, X i)) = H (((U.sort (· ≤ ·)).map (A ∘ X)).prod)
    rw [← List.map_map, ← map_list_prod, ← List.prod_toFinset X (U.sort_nodup (· ≤ ·)),
      Finset.sort_toFinset]
  have hzero : referenceUV_labelIndex (∅ : Finset I) = 0 := by
    ext i
    simp
  have hZ₀ := hread ∅
  rw [hzero, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hT₀] at hZ₀
  change (((coeff (referenceUV_labelIndex S) (referenceUV_formalSourceLog Z)) : Algebra.even d) :
    Algebra d) = _
  rw [formalSourceLog_coeff_congr_labels Z T hZ₀ hT₀ hread S]
  exact referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL h k M S P _ _

/-- The joint square-free shell coefficient is the finite sum of
connected shell cumulants of compatible incoming block labels. Each
block label can include its chosen exterior sector. -/
theorem referenceUV_torusShellStep_fullLabel_eq_finiteBlockCumulants
    {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (h k : ℤ) (M : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (a : I → V →₀ ℕ) (ha : ∀ i, a i ≠ 0)
    (X : I → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    let E := referenceUV_evenTorusExpectation L hL h k M P
    let U : MvPowerSeries V _ := ∑ i, monomial (a i) (X i)
    let b := referenceUV_labelIndex (Finset.univ : Finset V)
    ((coeff b (referenceUV_formalSourceShellStep E.toAddMonoidHom U) : Algebra.even d) : Algebra d) =
      ∑ S ∈ (Finset.univ : Finset I).powerset with b =
        referenceUV_blockIndex a (referenceUV_labelIndex S),
        gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
          (fun i : S => referenceUV_externalSubstitution P (X i).val) := by
  classical
  intro E U b
  have hE : E 1 = 1 := by
    apply Subtype.ext
    change externalCovarianceFunctional (-referenceUV_bandCovariance L hL h k M)
      (referenceUV_externalSubstitution P 1) = 1
    rw [map_one]
    have hu := gaussianOccurrenceLift_jointMoment (-referenceUV_bandCovariance L hL h k M)
      (fun _ : ℕ => (1 : GaussianExternalAlgebra _ d)) ∅
    rw [gaussianJointMoment_empty] at hu
    simpa using hu.symm
  have he := referenceUV_formalSourceShellStep_fullLabel_eq_auxiliarySum a ha X E.toAddMonoidHom hE
  dsimp only [U, b] at *
  rw [he, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr (by ext S; simp) fun S _ => ?_
  exact referenceUV_torusShellStep_linear_coeff_eq_cumulant L hL h k M P X S

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAlgebra
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockCumulants
import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import Mathlib.Tactic

/-! # Finite occupied-block expansion on the Appendix C.3 band -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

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

/-- The square-free coefficient of the normalized finite log is the
connected cumulant of the selected labels, for any finite covariance. -/
theorem nativeUVFormalLog_coeff_labels_eq_cumulant {I : Type*} [Fintype I] [LinearOrder I]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : I → Algebra.even n) (S : Finset I) :
    ((coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_exponentialPartition
        (nativeUVIntegration C P) X)) : Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant C
        (fun i : S => referenceUV_externalSubstitution P (X i).val) := by
  let e : S ↪o I := OrderEmbedding.subtype _
  let Z := referenceUV_exponentialPartition (nativeUVIntegration C P) X
  let T := referenceUV_exponentialPartition (nativeUVIntegration C P) (fun i : S => X i)
  have hZ := nativeUVExponentialPartition_constantCoeff C P X
  have hT := nativeUVExponentialPartition_constantCoeff C P (fun i : S => X i)
  have hkill : killCompl e.toEmbedding Z = T := by
    apply MvPowerSeries.ext
    intro a
    rw [coeff_killCompl]
    change nativeUVIntegration C P
      (∏ i, (((Finsupp.embDomain e.toEmbedding a) i).factorial : ℂ)⁻¹ •
        (X i) ^ ((Finsupp.embDomain e.toEmbedding a) i)) =
      nativeUVIntegration C P (∏ i : S, ((a i).factorial : ℂ)⁻¹ • (X i) ^ (a i))
    congr 1
    let F (i : I) := (((Finsupp.embDomain e.toEmbedding a) i).factorial : ℂ)⁻¹ •
      (X i) ^ ((Finsupp.embDomain e.toEmbedding a) i)
    change (∏ i, F i) = _
    calc
      _ = ∏ i ∈ S, F i := by
        symm
        apply Finset.prod_subset (Finset.subset_univ S)
        intro i _ hi
        unfold F
        rw [Finsupp.embDomain_of_notMem_range e.toEmbedding _ i
          (fun ⟨j, hj⟩ => hi (hj ▸ j.property))]
        simp
      _ = _ := by
        rw [← Finset.prod_coe_sort S]
        exact Finset.prod_congr rfl fun i _ => by
          exact congrArg (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (X i) ^ k)
            (Finsupp.embDomain_apply_self e.toEmbedding a i)
  have he : Finsupp.embDomain e.toEmbedding (referenceUV_labelIndex (Finset.univ : Finset S)) =
      referenceUV_labelIndex S := by
    rw [labelIndex_embDomain]
    congr 1
    ext i
    simp [e]
  change ((coeff (referenceUV_labelIndex S) (referenceUV_formalSourceLog Z) :
    Algebra.even d) : Algebra d) = _
  rw [← he, ← coeff_killCompl, referenceUV_formalSourceLog_killCompl _ _ hZ, hkill,
    referenceUV_formalSourceLog_coeff_eq_finiteLog _ hT _ (Fintype.card S)]
  · rw [nativeUVExponentialPartition_eq_gaussian]
    exact referenceUV_gaussianPartitionSeries_log_coeff _ _ _
  · rw [Finsupp.degree_eq_sum]
    simp [referenceUV_labelIndex_apply]

private theorem shellStep_linear_coeff_eq_cumulant
    {I : Type*} [Fintype I] [LinearOrder I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (X : I → Algebra.even n) (S : Finset I) :
    let E := nativeUVIntegration C P
    let F : MvPowerSeries I _ := ∑ i, monomial (Finsupp.single i 1) (X i)
    ((coeff (referenceUV_labelIndex S) (referenceUV_formalSourceShellStep E.toAddMonoidHom F) :
      Algebra.even d) : Algebra d) =
      gaussianCovarianceJointCumulant C
        (fun i : S => referenceUV_externalSubstitution P (X i).val) := by
  intro E F
  let Z := referenceUV_multivariateSeriesMap E.toAddMonoidHom (referenceUV_formalSourceExp F)
  let T := referenceUV_exponentialPartition E X
  have hT : T.constantCoeff = 1 := nativeUVExponentialPartition_constantCoeff C P X
  have hread (U : Finset I) :
      coeff (referenceUV_labelIndex U) Z = coeff (referenceUV_labelIndex U) T := by
    have hZ : coeff (referenceUV_labelIndex U) Z = E (∏ i ∈ U, X i) := by
      change E (coeff (referenceUV_labelIndex U) (referenceUV_formalSourceExp F)) = _
      rw [referenceUV_formalLinearExp_squarefree U X]
    rw [hZ]
    change E (∏ i ∈ U, X i) = E (∏ i, (((referenceUV_labelIndex U) i).factorial : ℂ)⁻¹ •
      (X i) ^ ((referenceUV_labelIndex U) i))
    congr 1
    calc
      _ = ∏ i ∈ U, (((referenceUV_labelIndex U) i).factorial : ℂ)⁻¹ •
          (X i) ^ ((referenceUV_labelIndex U) i) :=
        Finset.prod_congr rfl (fun i hi => by simp [referenceUV_labelIndex_apply, hi])
      _ = _ := Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => by
        simp [referenceUV_labelIndex_apply, hi])
  have hZ := hread ∅
  rw [show referenceUV_labelIndex (∅ : Finset I) = 0 from by ext i; simp,
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hT] at hZ
  change ((coeff (referenceUV_labelIndex S) (referenceUV_formalSourceLog Z) :
    Algebra.even d) : Algebra d) = _
  rw [formalSourceLog_coeff_congr_labels Z T hZ hT hread S]
  exact nativeUVFormalLog_coeff_labels_eq_cumulant C P X S

/-- On the common carrier, the direct lower-band coefficient equals
the finite sum of connected upper-block contractions. The degree cap
can be supplied independently of the Fourier carrier. -/
theorem nativeUVC3FormalLog_fullLabel_eq_incomingBlockCumulants_of_degree_bound
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (h k N : ℤ) (M : ℕ) {d : ℕ}
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) (D : ℕ) :
    let C a b := -nativeUVC3BandCovariance L hL a b M
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (C k N) LinearMap.id) X)
    let A := fun (i : ReferenceUVIncomingBlock V D) =>
      referenceUV_evenExteriorDegree (coeff (referenceUV_incomingBlockIndex i) W) i.2.val
    let b := referenceUV_labelIndex (Finset.univ : Finset V)
    letI : LinearOrder (ReferenceUVIncomingBlock V D) :=
      LinearOrder.lift' (Fintype.equivFin (ReferenceUVIncomingBlock V D))
        (Fintype.equivFin (ReferenceUVIncomingBlock V D)).injective
    (∀ S : Finset V, S.Nonempty → ∀ f, 2 * D < f →
      referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0) →
    ((coeff b (referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (C h N) P) X)) :
      Algebra.even d) : Algebra d) =
      ∑ S ∈ (Finset.univ : Finset (ReferenceUVIncomingBlock V D)).powerset with b =
        referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S),
        gaussianCovarianceJointCumulant (C h k)
          (fun i : S => referenceUV_externalSubstitution P (A i).val) := by
  classical
  intro C W A b hD
  let I := ReferenceUVIncomingBlock V D
  let _ : LinearOrder I :=
    LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let E := nativeUVIntegration (C h k) P
  let U := referenceUV_labeledIncrement (fun S =>
    ∑ f ∈ Finset.range (2*D+1), referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f)
  have hU : U = ∑ i : I, monomial (referenceUV_incomingBlockIndex i) (A i) := by
    unfold U referenceUV_labeledIncrement
    calc
      _ = ∑ S ∈ referenceUV_occupiedLabelSets V,
          monomial (referenceUV_labelIndex S)
            (∑ f ∈ Finset.range (2*D+1),
              referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f) :=
        Finset.sum_congr (by ext S; simp [referenceUV_occupiedLabelSets]) fun _ _ => rfl
      _ = _ := by
        rw [Fintype.sum_prod_type, ← Finset.sum_attach (referenceUV_occupiedLabelSets V)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        exact (Fin.sum_univ_eq_sum_range (fun f =>
          monomial (referenceUV_labelIndex i.val)
            (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex i.val) W) f))
          (2*D+1)).symm
  have hempty : referenceUV_labelIndex (∅ : Finset V) = 0 := by ext i; simp
  have hU₀ : U.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hempty]
    simp [U, referenceUV_labeledIncrement_coeff]
  have hW₀ : W.constantCoeff = 0 := by
    apply PowerSeries.constantCoeff_subst_eq_zero _ _ PowerSeries.constantCoeff_log
    rw [map_sub, map_one, nativeUVExponentialPartition_constantCoeff, sub_self]
  have hE := nativeUVIntegration_one (C h k) P
  have hread : coeff b (referenceUV_formalSourceShellStep E.toAddMonoidHom U) =
      coeff b (referenceUV_formalSourceShellStep E.toAddMonoidHom W) := by
    apply referenceUV_formalSourceShellStep_coeff_congr E hE U W hU₀ hW₀
    intro a ha
    rw [← referenceUV_labelIndex_support_of_le a ha]
    by_cases hs : a.support = ∅
    · rw [hs, hempty, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hU₀, hW₀]
    · rw [show coeff (referenceUV_labelIndex a.support) U =
        ∑ i ∈ Finset.range (2*D+1), referenceUV_evenExteriorDegree
          (coeff (referenceUV_labelIndex a.support) W) i by
          simp [U, referenceUV_labeledIncrement_coeff, hs]]
      exact referenceUV_sum_evenExteriorDegree_of_vanishing _ _ (hD _ (Finset.nonempty_iff_ne_empty.mpr hs))
  have hstep : referenceUV_formalSourceShellStep E.toAddMonoidHom W =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (C h N) P) X) :=
    nativeUVC3FormalLog_shellStep L hL h k N M P X
  rw [← hstep, ← hread, hU]
  have hI (i : I) : referenceUV_incomingBlockIndex i ≠ 0 := by
    intro hz
    have hp := i.1.property
    have hne : i.1.val ≠ ∅ := by simpa [referenceUV_occupiedLabelSets] using hp
    apply hne
    simpa [referenceUV_incomingBlockIndex] using congrArg Finsupp.support hz
  have H := referenceUV_formalSourceShellStep_fullLabel_eq_auxiliarySum
    referenceUV_incomingBlockIndex hI A E.toAddMonoidHom hE
  dsimp only at H
  rw [H, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr (by ext S; simp [b]) fun S _ => ?_
  exact shellStep_linear_coeff_eq_cumulant (C h k) P A S

end TiltedIsing.Impl.Reference

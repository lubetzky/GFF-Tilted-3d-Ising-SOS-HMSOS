-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockSlots
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.RG.ReferenceUVFormalVacuumCancellation
import Mathlib.Tactic

/-! # Omission of inactive blocks in the nonvacuum shell identity -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem evenExteriorDegree_eq_zero_of_not_even {m f : ℕ}
    (Z : Algebra.even m) (hf : ¬ Even f) :
    referenceUV_evenExteriorDegree Z f = 0 := by
  classical
  apply Subtype.ext
  have h : (Finset.univ : Finset (Finset (Fin (2*m)))).filter
      (fun u => Even u.card ∧ u.card = f) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨he, hcard⟩ := (Finset.mem_filter.mp hu).2
    exact hf (hcard ▸ he)
  simp only [referenceUV_evenExteriorDegree, h, Finset.sum_empty, Subalgebra.coe_zero]

private theorem evenExteriorDegree_zero_val {m : ℕ} (Z : Algebra.even m) :
    (referenceUV_evenExteriorDegree Z 0).val = (monomialBasis m).coord ∅ Z.val • 1 := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin (2*m)))).filter
      (fun u => Even u.card ∧ u.card = 0) = {∅} := by
    ext u
    simp [Finset.card_eq_zero]
    rintro rfl
    simp
  simp only [referenceUV_evenExteriorDegree, h, Finset.sum_singleton, monomialBasis_empty]

/-- At a nonvacuum output, a family with an odd fermion degree or with an
incoming vacuum block has zero tested cumulant. A lone scalar incoming
block has neither surviving sources nor a nonzero fermion coordinate. -/
theorem referenceUV_torusIncomingBlockCumulant_coord_eq_zero_of_inactive
    {r q B m d : ℕ}
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) [LinearOrder S]
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (hout : 0 < u.card + q)
    (C : Matrix (Fin m) (Fin m) ℂ) (P : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (Z : S → Algebra.even m)
    (h : ¬ ∀ i : S, 0 < i.val.2.val + layout.sourceOrder i ∧ Even i.val.2.val) :
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (fun i : S => referenceUV_externalSubstitution P
        (referenceUV_evenExteriorDegree (Z i) i.val.2.val).val)) = 0 := by
  classical
  let A (i : S) := referenceUV_evenExteriorDegree (Z i) i.val.2.val
  let X (i : S) := referenceUV_externalSubstitution P (A i).val
  have hX (i : S) : parityMap _ (X i) = X i := by
    unfold X
    rw [referenceUV_externalSubstitution_parityMap,
      (grassmannEven_iff_parityMap _).mp (A i).property]
  obtain ⟨i, hi⟩ := not_forall.mp h
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C X) = 0
  by_cases he : Even i.val.2.val
  · have hpos : ¬ 0 < i.val.2.val + layout.sourceOrder i := fun hp => hi ⟨hp, he⟩
    have hz : i.val.2.val = 0 ∧ layout.sourceOrder i = 0 := by omega
    let a := (monomialBasis m).coord ∅ (Z i).val
    have hXi : X i = a • 1 := by
      unfold X A
      rw [hz.1, evenExteriorDegree_zero_val, map_smul, map_one]
    by_cases hn : ∃ j : S, i ≠ j
    · obtain ⟨j,hj⟩ := hn
      rw [referenceUV_gaussianCovarianceJointCumulant_eq_zero_of_scalar C X hX i j hj a hXi,
        map_zero]
    · have hsingle (j : S) : j = i := by
        by_contra hj
        exact hn ⟨j, Ne.symm hj⟩
      have hq : q = 0 := by
        by_contra hq
        let l : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
        have hl : 0 < layout.sourceOrder (layout.sourceSlots l).1 :=
          Nat.zero_lt_of_lt (layout.sourceSlots l).2.isLt
        rw [hsingle (layout.sourceSlots l).1, hz.2] at hl
        omega
      have hu : u ≠ ∅ := by
        intro hu
        simp [hu, hq] at hout
      letI : Unique S := ⟨⟨i⟩, hsingle⟩
      let e : Fin 1 ≃ S := Equiv.ofUnique _ _
      have hcomm (i j : S) : Commute (X i) (X j) :=
        ((A i).property.commute (A j).val).map (referenceUV_externalSubstitution P)
      rw [← referenceUV_gaussianCovarianceJointCumulant_equiv C X hcomm e]
      have hX' : X ∘ e = fun _ => a • 1 := by
        funext j
        change X (e j) = _
        rw [hsingle (e j), hXi]
      rw [hX', gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton]
      simp [← monomialBasis_empty d, Module.Basis.coord_apply, hu, Ne.symm hu,
        externalGaussianExpectation_one]
  · have hXi : X i = 0 := by
      unfold X A
      rw [evenExteriorDegree_eq_zero_of_not_even _ he, Subalgebra.coe_zero, map_zero]
    rw [← firstSourceCumulantMultilinear_gaussian,
      MultilinearMap.map_coord_zero _ i hXi, map_zero]

end TiltedIsing.Impl.RG

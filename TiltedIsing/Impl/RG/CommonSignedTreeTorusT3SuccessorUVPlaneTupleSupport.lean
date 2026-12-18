-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSupportChart
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import Mathlib.Tactic

/-! # Original window labels for a nonzero plane child of arbitrary degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- A nonzero original exterior coordinate forces the history output
support to equal the queried support. This determines a unique
permutation for that history, even when some
positions coincide across different colours. -/
theorem uvPlaneTuple_uniqueHistoryOrder_of_coord_ne_zero
    {n d : ℕ} (query output : Fin n → Fin (2*d))
    (h : (monomialBasis d).coord (Finset.univ.image query)
      (ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.single (output i) 1)) ≠ 0) :
    ∃! σ : Equiv.Perm (Fin n), output = query ∘ σ := by
  have hsupport : Finset.univ.image query = Finset.univ.image output := by
    by_contra hne
    apply h
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have hn := firstTreeExternalBasisWord_coord_norm output (Finset.univ.image query)
    have hf : (fun i => Pi.single (output i) (1 : ℂ)) =
        (Pi.basisFun ℂ (Fin (2*d))) ∘ output := by
      funext i
      simp only [Function.comp_apply, Pi.basisFun_apply]
    rw [hf]
    simpa only [ite_eq_right hne] using hn
  have ho : Function.Injective output := by
    by_contra hno
    have hz : ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.single (output i) 1) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _ (fun hf =>
        hno (Function.Injective.of_comp (f := fun j => Pi.single j (1 : ℂ)) hf))
    exact h (by rw [hz, map_zero])
  let U := Finset.univ.image query
  have hcard : U.card = n := by
    change (Finset.univ.image query).card = n
    rw [hsupport, Finset.card_image_of_injective _ ho, Finset.card_univ, Fintype.card_fin]
  have hq : Function.Injective query := by
    apply Set.injOn_univ.mp
    have hc : (Finset.univ.image query).card = (Finset.univ : Finset (Fin n)).card := by
      rw [show (Finset.univ.image query).card = n from hcard, Finset.card_univ, Fintype.card_fin]
    simpa only [Finset.coe_univ] using Finset.card_image_iff.mp hc
  let q : Fin n ≃ ↥U := Equiv.ofBijective
    (fun i => ⟨query i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ he => hq (congrArg Subtype.val he), by
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  let o : Fin n ≃ ↥U := Equiv.ofBijective
    (fun i => ⟨output i, by
      change output i ∈ Finset.univ.image query
      rw [hsupport]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ he => ho (congrArg Subtype.val he), by
      intro x
      have hx : x.val ∈ Finset.univ.image output := by
        rw [← hsupport]
        exact x.property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩⟩
  let σ := o.trans q.symm
  have hσ : output = query ∘ σ := by
    funext i
    exact (congrArg Subtype.val (q.apply_symm_apply (o i))).symm
  refine ⟨σ, hσ, ?_⟩
  intro τ hτ
  apply Equiv.ext
  intro i
  exact hq ((congrFun hτ i).symm.trans (congrFun hσ i))

/-- The original exterior coordinate determines the unique window
assignment of the queried word. The chart lookup forgets Fermi
flavour but retains black and white as distinct occurrence labels. -/
theorem uvPlaneTuple_queryAssignment_of_coord_ne_zero
    {n d : ℕ} (sites : ℕ ≃ HexCoord)
    (a : Fin n → Fin 4) (x : Fin n → Pt) (output : Fin n → Fin (2*d))
    (U : Finset (Fin (2*d)))
    (hU : U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) =
      Finset.univ.image (initialEndpoint_originalTuple a (fun i => -x i)))
    (hcoord : (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ n (fun i => Pi.single (output i) 1)) ≠ 0) :
    ∃! query : Fin n → Fin (2*d),
      (∀ i, (firstTreeWindowOutput sites d (query i)).1 = initialEndpoint_originalColor (a i) ∧
        torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (query i)).2 = x i) ∧
      (∃! σ : Equiv.Perm (Fin n), output = query ∘ σ) := by
  let v := initialEndpoint_originalTuple a (fun i => -x i)
  let lookup := firstTreeWindowOutput (uvPlaneSupportSites sites) d
  have hlookup : Function.Injective lookup := firstTreeWindowOutput_injective _ _
  have hex (i : Fin n) : ∃ j ∈ U, lookup j = v i := by
    apply Finset.mem_image.mp
    rw [hU]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let query (i : Fin n) := (hex i).choose
  have hpoint (i : Fin n) : query i ∈ U ∧ lookup (query i) = v i := (hex i).choose_spec
  have hq : lookup ∘ query = v := funext fun i => (hpoint i).2
  have hI : Finset.univ.image query = U := by
    apply Finset.image_injective hlookup
    rw [Finset.image_image, hq, hU]
  have horder : ∃! σ : Equiv.Perm (Fin n), output = query ∘ σ :=
    uvPlaneTuple_uniqueHistoryOrder_of_coord_ne_zero query output (hI.symm ▸ hcoord)
  refine ⟨query, ⟨(uvPlaneSupportSites_assignment_iff sites a x query).mp hq, horder⟩, ?_⟩
  intro other hother
  have hOther := (uvPlaneSupportSites_assignment_iff sites a x other).mpr hother.1
  exact funext fun i => hlookup ((congrFun hOther i).trans (congrFun hq i).symm)

end TiltedIsing.Impl.RG.Packet3

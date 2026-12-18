-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusOrderedBlockEncoding
import Mathlib.Tactic

/-! # Arity components of the actual pinned shell coefficient -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- The finite incoming family carrier at fixed coupling and source order. -/
@[expose] noncomputable def referenceUV_incomingFamilies {r q : ℕ} :
    Finset (Finset (ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q)))) := by
  classical
  let I := ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))
  exact (Finset.univ : Finset I).powerset.filter (fun S =>
    referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))

/-- Membership in the finite carrier ensures full coverage of the labels. -/
theorem referenceUV_incomingFamily_full {r q : ℕ}
    (S : referenceUV_incomingFamilies (r := r) (q := q)) : referenceUV_fullIncomingFamily S.val := by
  classical
  have h := S.property
  unfold referenceUV_incomingFamilies at h
  exact (Finset.mem_filter.mp h).2

private theorem incomingFamily_card_le {r q : ℕ}
    (S : (referenceUV_incomingFamilies (r := r) (q := q))) : S.val.card ≤ r+q := by
  classical
  have hS := referenceUV_incomingFamily_full S
  let z : ReferenceUVOrderedIncomingFamilies (Fin (r+q)) (2*(r+q)) (Fintype.card S.val) :=
    ⟨⟨S.val,hS⟩,(Fintype.equivFin S.val).symm⟩
  have h := Fintype.card_le_of_surjective (referenceUV_orderedIncomingOwner z)
    (referenceUV_orderedIncomingOwner_surjective z)
  simpa only [Fintype.card_fin, Fintype.card_coe] using h

/-- The spatial contribution of exactly one arity to the normalized
lower-scale coefficient. Both the signed pinning and its area factor
are the ones in the compiled shell identity. -/
@[expose] noncomputable def referenceUV_torusShellArityCoefficient
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n b : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let A := referenceUV_incomingFamilies (r := r) (q := q)
  exact ∑ S ∈ A.attach.filter (fun S => S.val.card = b),
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (referenceUV_torusShellBlockContraction L hL M h s n v S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        χ u α)

/-- Splitting by the number of nonempty incoming blocks is an exact
reindexing of the spatial shell identity at every joint order. -/
theorem referenceUV_torusCoefficient_eq_sum_shellArity
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (hM : h + (s : ℤ) + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h (s+n) j =
      ∑ b ∈ Finset.range (r+q+1), referenceUV_torusShellArityCoefficient (r := r)
        L hL M h s n b v χ u α j := by
  classical
  rw [referenceUV_torusCoefficient_eq_pinnedShellContraction L hL M h s n hM v hv χ u j α]
  let A := referenceUV_incomingFamilies (r := r) (q := q)
  let F (S : A) := ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_torusShellBlockContraction L hL M h s n v S.val
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α)
  have hA (S : A) (_ : S ∈ A.attach) : S.val.card ∈ Finset.range (r+q+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (incomingFamily_card_le S))
  calc
    _ = ∑ S ∈ A.attach, F S := by
      unfold referenceUV_torusConnectedShellContraction
      simp only [map_sum, Finset.smul_sum]
      unfold A referenceUV_incomingFamilies F
      rfl
    _ = ∑ b ∈ Finset.range (r+q+1), ∑ S ∈ A.attach.filter (fun S => S.val.card = b), F S :=
      (Finset.sum_fiberwise_of_maps_to hA F).symm
    _ = _ := rfl

/-- The weighted variation estimate restricts to every fixed arity. -/
theorem referenceUV_torusShellArity_steinerVariation_le
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (hh : 0 ≤ h) (hM : h ≤ M) (n b : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, referenceUV_torusShellEdgeMass L hL M h ω δ z ∂volume) ≤ η) :
    let A := referenceUV_incomingFamilies (r := r) (q := q)
    (∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(referenceUV_torusShellArityCoefficient (r := r)
      L hL M (h-1) 1 n b v χ u α j).variation) ≤
      ∑ S ∈ A.attach.filter (fun S => S.val.card = b),
        referenceUV_torusShellBlockBudget L hL M h n v S.val
          (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
          χ u α δ η := by
  classical
  intro A
  unfold referenceUV_torusShellArityCoefficient
  refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
  refine Finset.sum_le_sum fun S _ => ?_
  have hs := referenceUV_incomingFamily_full S
  obtain ⟨l⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hcard := referenceUV_incomingBlocks_filter_card_eq_one S.val hs l
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hcard
  have hne : S.val.Nonempty := ⟨T, Finset.filter_subset _ _ (by rw [hT]; exact Finset.mem_singleton_self _)⟩
  exact referenceUV_torusShellBlockContraction_steinerVariation_le L hL hL₁ M h hh
    hM n v hv S.val hne (referenceUV_incomingBlockEnumeration S.val hs) χ u α j δ hδ η hη

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareReanchor
import Mathlib.Tactic

/-! # Matching the external BBF order to the placed output -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The external block of the balanced occurrence enumeration orders exactly
the same slots as the actual retained placement. The equivalent order is
used on the test and its pin, without reordering the exterior word. -/
theorem referencePlanar_placedHistory_externalOrder
    {b t : ℕ} {f : Fin b → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (κ : ∀ i, Fin (f i) → Option (Fin t))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i)) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let pick := (firstTreeBalancedRoleEnum role hc).trans (jetKernelOneStepInputEnum f).symm
    ∃ p : Fin n ≃ Fin t, ∀ i : Fin n,
      pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩ := by
  classical
  intro role m n pick
  let en := jetKernelOneStepInputEnum f
  let X := {j : Fin (Fintype.card (JetKernelOneStepInputSlots f)) // role j = .external}
  let Y := Σ i, ↥(referenceUV_placedSlots κ i)
  have hslot (z : JetKernelOneStepInputSlots f) :
      role (en z) = .external ↔ z.2 ∈ referenceUV_placedSlots κ z.1 := by
    unfold role referenceUV_torusPlacedRole referenceUV_placedSlots
    rw [en.symm_apply_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hk : κ z.1 z.2 <;> cases hβ : (β z.1 z.2).2 <;> simp [hk, hβ]
  let R : X ≃ Y := {
    toFun j := ⟨(en.symm j.val).1, ⟨(en.symm j.val).2,
      (hslot (en.symm j.val)).mp (by rw [en.apply_symm_apply]; exact j.property)⟩⟩
    invFun z := ⟨en ⟨z.1,z.2.val⟩, (hslot ⟨z.1,z.2.val⟩).mpr z.2.property⟩
    left_inv j := by
      apply Subtype.ext
      exact en.apply_symm_apply j.val
    right_inv z := by
      rcases z with ⟨i, j⟩
      have hinj : Function.Injective (fun z : Y => (⟨z.1,z.2.val⟩ : JetKernelOneStepInputSlots f)) := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have he : i₁ = i₂ := congrArg Sigma.fst h
        subst i₂
        have hj : j₁.val = j₂.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        rw [Subtype.ext hj]
      apply hinj
      exact en.symm_apply_apply ⟨i,j.val⟩ }
  let p : Fin n ≃ Fin t := (firstTreeRoleFibreEnum role .external rfl).trans (R.trans e.symm)
  refine ⟨p, fun i => ?_⟩
  have h (i : Fin n) : firstTreeBalancedRoleEnum role hc (Fin.natAdd (m+m) i) =
      (firstTreeRoleFibreEnum role .external rfl i).val := by
    simp [firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv, Equiv.sigmaFiberEquiv, m]
  change en.symm (firstTreeBalancedRoleEnum role hc (Fin.natAdd (m+m) i)) = _
  rw [h]
  have hp : e (p i) = R (firstTreeRoleFibreEnum role .external rfl i) := by
    exact e.apply_symm_apply _
  rw [hp]
  rfl

/-- Evenness of all incoming words and balance of the contracted pair
counts imply that the retained word in BBF order is even. -/
theorem referencePlanar_placedHistory_external_even
    {b t : ℕ} {f : Fin b → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (κ : ∀ i, Fin (f i) → Option (Fin t))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (hf : ∀ i, Even (f i)) :
    Even (firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .external) := by
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum (referenceUV_torusPlacedRole β κ) hc)
  simp only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma] at h
  obtain ⟨k, hk⟩ := even_iff_two_dvd.mpr
    (Finset.dvd_sum (s := Finset.univ) (fun i _ => (hf i).two_dvd))
  refine even_iff_two_dvd.mpr ⟨k - firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack, ?_⟩
  omega

/-- Output reordering moves the wrapping pin and the test together.
The sign is a product over all fermion slots, so it survives this
relabeling without a permutation sign. -/
theorem referencePlanar_wrapTest_congr_fermions {n t q : ℕ}
    (L : ℝ) [Fact (0 < L)] (p : Fin n ≃ Fin t) (j : Fin t ⊕ Fin q)
    (v : (Fin t ⊕ Fin q) → ℝ × ℝ) (F : ((Fin t ⊕ Fin q) → ℝ × ℝ) → ℂ) :
    let e := p.sumCongr (Equiv.refl (Fin q))
    let j' := e.symm j
    let v' := v ∘ e
    let F' := fun x => F (x ∘ e.symm)
    referenceUV_liftSign (referenceUV_wrapImages L j' v') * F' (referenceUV_wrapReanchor L j' v') =
      referenceUV_liftSign (referenceUV_wrapImages L j v) * F (referenceUV_wrapReanchor L j v) := by
  intro e j' v' F'
  have ha : v' j' = v j := congrArg v (e.apply_symm_apply j)
  have hw (i : Fin n ⊕ Fin q) : referenceUV_wrapReanchor L j' v' i = referenceUV_wrapReanchor L j v (e i) := by
    simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_relativeTorusPositions, ha]
    rfl
  have him (i : Fin n ⊕ Fin q) : referenceUV_wrapImages L j' v' i =
      referenceUV_wrapImages L j v (e i) := by
    simp only [referenceUV_wrapImages, ha, hw]
    rfl
  have hs : referenceUV_liftSign (referenceUV_wrapImages L j' v') =
      referenceUV_liftSign (referenceUV_wrapImages L j v) := by
    unfold referenceUV_liftSign
    apply Fintype.prod_equiv p
    intro i
    rw [him]
    rfl
  have hF : F' (referenceUV_wrapReanchor L j' v') = F (referenceUV_wrapReanchor L j v) := by
    apply congrArg F
    funext i
    change referenceUV_wrapReanchor L j' v' (e.symm i) = _
    rw [hw, e.apply_symm_apply]
  rw [hs, hF]

end TiltedIsing.Impl.RG

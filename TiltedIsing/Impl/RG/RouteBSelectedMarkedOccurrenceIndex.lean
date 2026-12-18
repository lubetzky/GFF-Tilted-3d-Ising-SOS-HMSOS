-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOccurrenceWords
import all TiltedIsing.Impl.RG.RouteBReferenceConnectedOccurrenceFibre

/-! # Grouped cuts and ordered occurrences with fixed source allocations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference.Packet7R1

/-- A positive cut together with the vertex of each ordered source slot. -/
abbrev RouteBAllocatedCut (m : ℕ) :=
  Σ r : ℕ, (Fin m → Fin (r + 1)) × FiniteWindowGroupedCutIndex r

private noncomputable def forgetOccurrenceSources {m : ℕ} (x : RestrictedOccurrence m (fun _ => True)) :
    RestrictedOccurrence 0 (fun _ => True) :=
  let d := x.2.2.val
  ⟨x.1,x.2.1,⟨
    { r := d.r
      fields := d.fields
      fields_even := d.fields_even
      fields_positive := d.fields_positive
      sources := finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin (d.r + 1))
      legs := d.legs
      q := d.q
      pick := d.pick
      sourceSlots := finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (d.r + 1))
      sourceSlots_ordered := finiteWindowAllocationSlots_strictMono _
      black := d.black
      white := d.white
      black_ordered := d.black_ordered
      white_ordered := d.white_ordered
      output := d.output },trivial⟩⟩

private theorem allocatedCutOccurrence_injective (m : ℕ) :
    Function.Injective (fun x : Σ q : RestrictedCut m (fun _ => True),
      Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree) =>
      restrictedCutOccurrence x.1 x.2) := by
  classical
  rintro ⟨⟨⟨r,hr⟩,alloc,p,cut⟩,π⟩ ⟨⟨⟨r',hr'⟩,alloc',p',cut'⟩,π'⟩ h
  let I := Σ q : (Σ r, FiniteWindowGroupedCutIndex r),
    Equiv.Perm (Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree)
  have hOrd : (⟨⟨r,p,cut⟩,π⟩ : I) = ⟨⟨r',p',cut'⟩,π'⟩ := by
    apply packet9RouteB_ordinaryCutOccurrenceEquiv.injective
    rw [packet9RouteB_ordinaryCutOccurrenceEquiv_apply, packet9RouteB_ordinaryCutOccurrenceEquiv_apply]
    exact congrArg forgetOccurrenceSources h
  have hCut := congrArg (fun x : I => x.1) hOrd
  have hrEq := congrArg (fun x : Σ r, FiniteWindowGroupedCutIndex r => x.1) hCut
  dsimp only at hrEq
  subst r'
  have hp : (⟨p,cut⟩ : FiniteWindowGroupedCutIndex r) = ⟨p',cut'⟩ :=
    eq_of_heq (Sigma.mk.inj_iff.mp hCut).2
  have hWords := congrArg Sigma.fst hp
  dsimp only at hWords
  subst p'
  have hc : cut = cut' := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  subst cut'
  have hπ : π = π' := eq_of_heq (Sigma.mk.inj_iff.mp hOrd).2
  subst π'
  have hAlloc : alloc = alloc' := by
    funext l
    apply Fin.ext
    exact congrArg (fun x : RestrictedOccurrence m (fun _ => True) =>
      ((x.2.2.val.sourceSlots l).1).val) h
  subst alloc'
  rfl

/-- Every allocated cut with an ordered exterior permutation occurs once
in the positive-field occurrence series. The allocation is recovered from
the vertex of each source slot, even when two slots share a vertex. -/
noncomputable def routeB_allocatedCutOccurrenceEquiv (m : ℕ) :
    (Σ q : RouteBAllocatedCut m,
      Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree)) ≃
    Packet9RouteBPositiveOccurrence m := by
  let lift : (Σ q : RouteBAllocatedCut m,
      Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree)) ≃
      (Σ q : RestrictedCut m (fun _ => True),
        Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree)) :=
    { toFun := fun ⟨⟨r,a,p,K⟩,π⟩ => ⟨⟨⟨r,trivial⟩,a,p,K⟩,π⟩
      invFun := fun ⟨⟨⟨r,_⟩,a,p,K⟩,π⟩ => ⟨⟨r,a,p,K⟩,π⟩
      left_inv := fun ⟨⟨_,_,_,_⟩,_⟩ => rfl
      right_inv := fun ⟨⟨⟨_,_⟩,_,_,_⟩,_⟩ => rfl }
  let sorted := Equiv.ofBijective _ ⟨allocatedCutOccurrence_injective m,
    restrictedCutOccurrence_surjective m (fun _ => True)⟩
  let forgetTrue : RestrictedOccurrence m (fun _ => True) ≃ Packet9RouteBPositiveOccurrence m :=
    { toFun := fun ⟨f,β,⟨d,_⟩⟩ => ⟨f,β,d⟩
      invFun := fun ⟨f,β,d⟩ => ⟨f,β,⟨d,trivial⟩⟩
      left_inv := fun ⟨_,_,⟨_,_⟩⟩ => rfl
      right_inv := fun ⟨_,_,_⟩ => rfl }
  exact lift.trans (sorted.trans forgetTrue)

/-- The occurrence equivalence uses the sorted fast legs, the specified
retained permutation, and the original ordered source allocation. -/
theorem routeB_allocatedCutOccurrenceEquiv_apply {m : ℕ}
    (q : RouteBAllocatedCut m)
    (π : Equiv.Perm (Fin (finiteWindowGroupedCut q.2.2.1 q.2.2.2).degree)) :
    let K := finiteWindowGroupedCut q.2.2.1 q.2.2.2
    let p := q.2.2.1
    routeB_allocatedCutOccurrenceEquiv m ⟨q,π⟩ =
      ⟨⟨K.degree,K.degree_pos⟩, _, finiteWindowRetainedShape
        (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
        (finiteWindowAllocationSlots q.2.1) (finiteWindowAllocationSlots_strictMono q.2.1) π⟩ := by
  rcases q with ⟨r,a,p,K⟩
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # Contraction-tree line lifts pinned at an input -/

public section

open scoped Classical

namespace TiltedIsing.Impl.Transfer

open RG

/-- At vacuum degree the tree-line images determine all relative input lifts.
Fixing one input lift removes the simultaneous period translation. The
orientation of every line is the original black-to-white orientation supplied
by the two endpoint maps (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepVacuum_treeLiftEquiv
    {G : Type*} [AddCommGroup G] {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (root : Fin (r + 1)) (z₀ : G) :
    ∃ E : {Z : Fin (r + 1) → G // Z root = z₀} ≃ (Fin S.toList.length → G),
      ∀ Z l, E Z l = Z.val (src l) - Z.val (dst l) := by
  let E₀ := torusFirstStep_treeLineLiftEquiv (G := G) (t := 0) S hS src
    (fun _ => root) (fun _ => true)
  let f (Z : Fin (r + 1) → G) (l : Fin S.toList.length) := Z (src l) - Z (dst l)
  have hE (Z : Fin (r + 1) → G) (δ : Fin 0 → G) :
      E₀ (Z, δ) = (f Z, fun _ => Z root) := by
    dsimp only [E₀]
    rw [torusFirstStep_treeLineLiftEquiv_apply S hS src dst hends]
    apply Prod.ext
    · rfl
    · funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simp
  have hbij : Function.Bijective (fun Z : {Z : Fin (r + 1) → G // Z root = z₀} => f Z.val) := by
    constructor
    · intro Z W h
      change f Z.val = f W.val at h
      have hZW : E₀ (Z.val, Fin.elim0) = E₀ (W.val, Fin.elim0) := by
        rw [hE, hE, h, Z.property, W.property]
      exact Subtype.ext (congrArg Prod.fst (E₀.injective hZW))
    · intro γ
      obtain ⟨⟨Z, δ⟩, he⟩ := E₀.surjective (γ, fun _ => z₀)
      rw [hE] at he
      exact ⟨⟨Z, congrFun (congrArg Prod.snd he) 0⟩, congrArg Prod.fst he⟩
  exact ⟨Equiv.ofBijective _ hbij, fun _ _ => rfl⟩

/-- The input selected to carry the vacuum root has a unique absolute
period lift when its cells embed. The remaining freedom is precisely
the set of relative images along the contraction tree. This implements
rooting at a physical cell before summing the vacuum images (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepVacuum_treeLiftEquiv_of_rootCell
    {G : Type*} [AddCommGroup G] (Γ : AddSubgroup G) {r : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (src dst : Fin S.toList.length → Fin (r + 1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (root : Fin (r + 1)) (cells : Finset G) (x : G)
    (hi : Set.InjOn (QuotientAddGroup.mk' Γ) (cells : Set G))
    (hx : QuotientAddGroup.mk' Γ x ∈ cells.image (QuotientAddGroup.mk' Γ)) :
    ∃ E : {Z : Fin (r + 1) → Γ // x ∈ cells.image (fun y => y + (Z root).val)} ≃
        (Fin S.toList.length → Γ),
      ∀ Z l, E Z l = Z.val (src l) - Z.val (dst l) := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
  let z₀ : Γ := ⟨x - y, QuotientAddGroup.eq_iff_sub_mem.mp hyx.symm⟩
  have hroot (z : Γ) : x ∈ cells.image (fun y => y + z.val) ↔ z = z₀ := by
    constructor
    · intro h
      obtain ⟨y', hy', he⟩ := Finset.mem_image.mp h
      have hz : QuotientAddGroup.mk' Γ z.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr z.property
      have hy'q : QuotientAddGroup.mk' Γ y' = QuotientAddGroup.mk' Γ x := by
        rw [← he, map_add, hz, add_zero]
      have hyy := hi hy' hy (hy'q.trans hyx.symm)
      apply Subtype.ext
      change z.val = x - y
      rw [← he, hyy]
      abel
    · rintro rfl
      refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
      change y + (x - y) = x
      abel
  obtain ⟨E, hE⟩ := witnessFirstStepVacuum_treeLiftEquiv S hS src dst hends root z₀
  let e : {Z : Fin (r + 1) → Γ // x ∈ cells.image (fun y => y + (Z root).val)} ≃
      {Z : Fin (r + 1) → Γ // Z root = z₀} := Equiv.subtypeEquivRight fun Z => hroot (Z root)
  refine ⟨e.trans E, ?_⟩
  intro Z l
  rw [Equiv.trans_apply, hE]
  rfl

end TiltedIsing.Impl.Transfer

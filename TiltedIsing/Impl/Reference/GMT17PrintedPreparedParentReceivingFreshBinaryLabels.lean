-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryWick
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryRetained
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPacket
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalForest
import Mathlib.Tactic

/-! # Charge and derivative labels on the actual fresh binary Wick rows -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem freshBinary_wordSlot (d : ℕ) (S : PrintedPreparedFreshBinarySector d)
    (i : Fin 2) (k : Fin 4) :
    let A := S.val
    let h (i : Fin 2) : 4 = (A.family.words i).length := by
      rw [A.length, congrFun S.property.1 i]
      rfl
    printedPreparedBareBranchSlots S ⟨i, k⟩ = (A.family.words i).get (Fin.cast (h i) k) := rfl

private theorem freshBinary_matchingMask (d : ℕ) (S : PrintedPreparedFreshBinarySector d)
    (a : PrintedFreshBinarySlot → JetLeg) :
    let A := S.val
    let E : PrintedFreshBinarySlot ≃ Fin (A.pairs + A.pairs + A.external) :=
      printedPreparedBareBranchSlots S
    (∀ i, A.mask i (fun k => a (E.symm ((A.family.words i).get k)))) ↔
      S.originalBlack = (fun b => (a b).1.val % 2 == 0) := by
  intro A E
  let len := 2 * (BareEndpoint.plaquette.degree + 1)
  have h (i : Fin 2) : len = (A.family.words i).length := by
    rw [A.length, congrFun S.property.1 i]
    rfl
  have hslot (i : Fin 2) (k : Fin (A.family.words i).length) :
      E.symm ((A.family.words i).get k) = ⟨i, Fin.cast (h i).symm k⟩ := by
    apply E.symm_apply_eq.mpr
    have hk := freshBinary_wordSlot d S i (Fin.cast (h i).symm k)
    exact (congrArg (A.family.words i).get (Fin.ext rfl)).symm.trans hk.symm
  have hcolor (i : Fin 2) (k : Fin (A.family.words i).length) :
      S.originalBlack ⟨i, Fin.cast (h i).symm k⟩ = A.color i (Fin.cast (A.length i) k) := by
    let e : len = A.degree i + 2 := (h i).trans (A.length i)
    change A.color i (Fin.cast e (Fin.cast (h i).symm k)) = A.color i (Fin.cast (A.length i) k)
    exact congrArg (A.color i) (Fin.ext rfl)
  constructor
  · intro hm
    funext b
    rcases b with ⟨i,l⟩
    let k := Fin.cast (h i) l
    have hh := hm i k
    change ((a (E.symm ((A.family.words i).get k))).1.val % 2 = 0 ↔
      A.color i (Fin.cast (A.length i) k) = true) at hh
    rw [hslot, ← hcolor] at hh
    have he : (⟨i, Fin.cast (h i).symm k⟩ : PrintedFreshBinarySlot) = ⟨i,l⟩ :=
      congrArg (fun l : Fin len => (⟨i,l⟩ : PrintedFreshBinarySlot)) (Fin.ext rfl)
    rw [he] at hh
    exact Bool.eq_iff_iff.mpr (hh.symm.trans beq_iff_eq.symm)
  · intro hm i k
    change ((a (E.symm ((A.family.words i).get k))).1.val % 2 = 0 ↔
      A.color i (Fin.cast (A.length i) k) = true)
    rw [hslot, ← hcolor, hm]
    exact beq_iff_eq.symm

/-- Only exact permutations of the four zero-jet charge labels at
each fresh vertex contribute. The cell positions use those same
permutations, preserving the complete-word signs. -/
theorem printedPreparedFreshBinary_wickRow_tsum_eq_labelPermutations
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : Fin 2 → ℂ)
    (d : ℕ) (S : PrintedPreparedFreshBinarySector d)
    {B : ℝ} (φ : JetLowFamily B S.val.external)
    (π : Equiv.Perm (Fin S.val.external)) (σ : Equiv.Perm (Fin S.val.pairs)) :
    let A := S.val
    let E : PrintedFreshBinarySlot ≃ Fin (A.pairs + A.pairs + A.external) :=
      printedPreparedBareBranchSlots S
    let row := printedPreparedFreshBinaryWickRow D j h w A φ π σ
    let v (ρ : Fin 2 → Equiv.Perm (Fin 4)) (x : Fin 2 → Fin 4 → Position)
        (k : Fin (A.pairs + A.pairs + A.external)) :=
      let b := E.symm k
      (jetQuarticWord (ρ b.1 b.2), x b.1 (ρ b.1 b.2))
    Summable row → (∑' u, row u) = ∑ ρ : Fin 2 → Equiv.Perm (Fin 4), ∑' x, row (v ρ x) := by
  classical
  intro A E row v hs
  let I := Fin 2 → Equiv.Perm (Fin 4)
  let X := Fin 2 → Fin 4 → Position
  let U := Fin (A.pairs + A.pairs + A.external) → JetLeg × Position
  let f (a : I × X) := v a.1 a.2
  have hlabel : Function.Injective jetQuarticWord := fun _ _ hh => congrArg Prod.fst hh
  have hf : Function.Injective f := by
    rintro ⟨ρ, x⟩ ⟨τ, y⟩ hv
    have hpair (i : Fin 2) (k : Fin 4) :
        (jetQuarticWord (ρ i k), x i (ρ i k)) = (jetQuarticWord (τ i k), y i (τ i k)) := by
      have hh := congrFun hv (E ⟨i,k⟩)
      simpa only [f, v, Equiv.symm_apply_apply] using hh
    have hp : ρ = τ := by
      funext i
      refine Equiv.ext fun k => hlabel (congrArg Prod.fst (hpair i k))
    subst τ
    refine Prod.ext rfl (funext fun i => funext fun k => ?_)
    simpa only [Equiv.apply_symm_apply] using congrArg Prod.snd (hpair i ((ρ i).symm k))
  have hzero (u : U) (hu : u ∉ Set.range f) : row u = 0 := by
    let a (i : Fin 2) (k : Fin 4) := (u (E ⟨i, k⟩)).1
    have hn : ∃ i, ∀ ρ : Equiv.Perm (Fin 4), a i ∘ ρ ≠ jetQuarticWord := by
      by_contra! hh
      choose ρ hr using hh
      let r (i : Fin 2) := (ρ i).symm
      let x (i : Fin 2) (k : Fin 4) := (u (E ⟨i, ρ i k⟩)).2
      apply hu
      refine ⟨(r, x), ?_⟩
      funext k
      let b := E.symm k
      have hb : E b = k := E.apply_symm_apply k
      have ha : a b.1 b.2 = jetQuarticWord (r b.1 b.2) := by
        have he := congrFun (hr b.1) (r b.1 b.2)
        change a b.1 (ρ b.1 ((ρ b.1).symm b.2)) =
          jetQuarticWord ((ρ b.1).symm b.2) at he
        exact (congrArg (a b.1) ((ρ b.1).apply_symm_apply b.2)).symm.trans he
      change (jetQuarticWord (r b.1 b.2), x b.1 (r b.1 b.2)) = u k
      have hslot : (⟨b.1, b.2⟩ : PrintedFreshBinarySlot) = b := by cases b; rfl
      have hx : x b.1 (r b.1 b.2) = (u k).2 := by
        change (u (E ⟨b.1, ρ b.1 ((ρ b.1).symm b.2)⟩)).2 = _
        exact congrArg (fun l => (u (E ⟨b.1,l⟩)).2) ((ρ b.1).apply_symm_apply b.2) |>.trans
          (congrArg (fun l => (u l).2) ((congrArg E hslot).trans hb))
      exact Prod.ext (ha.symm.trans (congrArg (fun l => (u l).1)
        ((congrArg E hslot).trans hb))) hx
    obtain ⟨i, hi⟩ := hn
    let K i := preparedParentPrintedQuarticKernel D j (w i)
    have hK : jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) u = 0 := by
      unfold jetKernelOneStepInputProduct
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      unfold jetKernelOneStepMaskedInput
      split
      · have he : 4 = (A.family.words i).length := by
          rw [A.length, congrFun S.property.1 i]
          rfl
        rw [canonicalForest_value_cast _ he]
        have hv (k : Fin 4) : (A.family.words i).get (Fin.cast he k) = E ⟨i,k⟩ :=
          (freshBinary_wordSlot d S i k).symm
        have hword := freshQuartic_value_eq_zero_of_no_perm D j (w i) (a i)
          (fun k => (u (E ⟨i,k⟩)).2) hi
        exact (congrArg₂ ((K i).value 4)
          (funext fun k => congrArg (fun l => (u l).1) (hv k))
          (funext fun k => congrArg (fun l => (u l).2) (hv k))).trans hword
      · rfl
    change (jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) u *
      _) * _ = 0
    rw [hK, zero_mul, zero_mul]
  have hF := hs.comp_injective hf
  calc
    _ = ∑' a : I × X, row (f a) := (hf.hasSum_iff hzero).mp hF.hasSum |>.tsum_eq
    _ = _ := by
      change (∑' a : I × X, (row ∘ f) a) = _
      rw [hF.tsum_prod' hF.prod_factor, tsum_fintype]
      rfl

end TiltedIsing.Impl.Reference.GMT17Printed

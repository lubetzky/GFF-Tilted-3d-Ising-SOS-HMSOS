-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
public import TiltedIsing.Impl.RG.JetKernelSymbol
public import TiltedIsing.Impl.RG.FirstTreesFieldRoles
import Mathlib.Tactic

/-!
# Canonical occurrence data from complete input degrees

 Original slots are distinct even when their
physical labels repeat. The three role fibers are enumerated once;
complete words keep their original local ordering.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Original input occurrences before a retained/contracted selection. -/
abbrev JetKernelOneStepInputSlots {r : ℕ} (f : Fin r → ℕ) := Σ i, Fin (f i)

/-- A fixed enumeration of the original slots, independent of their
labels, positions, and retained/contracted selection. -/
@[expose] noncomputable def jetKernelOneStepInputEnum {r : ℕ} (f : Fin r → ℕ) :
    JetKernelOneStepInputSlots f ≃ Fin (Fintype.card (JetKernelOneStepInputSlots f)) :=
  Fintype.equivFin _

/-- The original complete words, in the local input occurrence order. -/
@[expose] noncomputable def jetKernelOneStepInputWords {r : ℕ} (f : Fin r → ℕ)
    (i : Fin r) : List (Fin (Fintype.card (JetKernelOneStepInputSlots f))) :=
  List.ofFn (fun j : Fin (f i) => jetKernelOneStepInputEnum f ⟨i, j⟩)

/-- Complete words partition the original occurrence carrier. -/
theorem jetKernelOneStepInputWords_partition {r : ℕ} (f : Fin r → ℕ) :
    (((Finset.univ.sort (· ≤ ·)).map (jetKernelOneStepInputWords f)).flatten).Perm
      (List.finRange (Fintype.card (JetKernelOneStepInputSlots f))) := by
  have hw (i : Fin r) : (jetKernelOneStepInputWords f i).Nodup := by
    apply List.nodup_ofFn.mpr
    intro j k hjk
    have hh := (jetKernelOneStepInputEnum f).injective hjk
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hd (i j : Fin r) (hij : i ≠ j) :
      List.Disjoint (jetKernelOneStepInputWords f i) (jetKernelOneStepInputWords f j) := by
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨l, hl⟩ := List.mem_ofFn.mp hy
    have hh := (jetKernelOneStepInputEnum f).injective hl
    exact hij (congrArg Sigma.fst hh).symm
  have hn : (((Finset.univ.sort (· ≤ ·)).map (jetKernelOneStepInputWords f)).flatten).Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro w hw'
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw'
      exact hw i
    · apply List.pairwise_map.mpr
      exact (Finset.sort_nodup (Finset.univ : Finset (Fin r)) (· ≤ ·)).imp (fun hij => hd _ _ hij)
  apply (List.perm_ext_iff_of_nodup hn (List.nodup_finRange _)).mpr
  intro x
  simp only [List.mem_flatten, List.mem_map, Finset.mem_sort, Finset.mem_univ,
    true_and, List.mem_finRange, iff_true]
  let z := (jetKernelOneStepInputEnum f).symm x
  refine ⟨jetKernelOneStepInputWords f z.1, ⟨z.1, rfl⟩, ?_⟩
  apply List.mem_ofFn.mpr
  exact ⟨z.2, (jetKernelOneStepInputEnum f).apply_symm_apply x⟩

/-- The complete input family used before the color split. -/
@[expose] noncomputable def jetKernelOneStepInputFamily {r : ℕ} (f : Fin r → ℕ) :
    GaussianOccurrenceFamily (Fin r) (Fintype.card (JetKernelOneStepInputSlots f)) where
  words := jetKernelOneStepInputWords f
  owner x := ((jetKernelOneStepInputEnum f).symm x).1
  support i x hx := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    simp
  partition := jetKernelOneStepInputWords_partition f

/-- The retained selection and actual color prescribe every slot role. -/
@[expose] noncomputable def jetKernelOneStepInputRole {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg)
    (x : Fin (Fintype.card (JetKernelOneStepInputSlots f))) : FirstTreeFieldRole :=
  let z := (jetKernelOneStepInputEnum f).symm x
  if z.2 ∈ (S z.1).val then .external
  else if (a z.1 z.2).1.val % 2 = 0 then .fastBlack else .fastWhite

/-- The final role block contains exactly the retained degrees, with
no additional ordering or color multiplicity. -/
theorem jetKernelOneStepInputRole_external_count {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg) :
    firstTreeRoleCount (jetKernelOneStepInputRole S a) .external = ∑ i, e i := by
  have hext (z : JetKernelOneStepInputSlots f) :
      jetKernelOneStepInputRole S a (jetKernelOneStepInputEnum f z) = .external ↔
        z.2 ∈ (S z.1).val := by
    unfold jetKernelOneStepInputRole
    rw [(jetKernelOneStepInputEnum f).symm_apply_apply z]
    dsimp only
    split_ifs <;> simp_all
  have hinj : Function.Injective (fun z : Σ i, {j : Fin (f i) // j ∈ (S i).val} =>
      (⟨z.1, z.2.val⟩ : JetKernelOneStepInputSlots f)) := by
    rintro ⟨i, j, hj⟩ ⟨i', j', hj'⟩ hh
    obtain rfl : i = i' := congrArg Sigma.fst hh
    have hju : j = j' := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    subst j'
    rfl
  let E : {x : Fin (Fintype.card (JetKernelOneStepInputSlots f)) //
      jetKernelOneStepInputRole S a x = .external} ≃
      Σ i, {j : Fin (f i) // j ∈ (S i).val} :=
    { toFun := fun x =>
        ⟨((jetKernelOneStepInputEnum f).symm x.val).1,
          ⟨((jetKernelOneStepInputEnum f).symm x.val).2,
            (hext _).mp (by simpa only [Equiv.apply_symm_apply] using x.property)⟩⟩
      invFun := fun z => ⟨jetKernelOneStepInputEnum f ⟨z.1, z.2.val⟩,
        (hext _).mpr z.2.property⟩
      left_inv := fun x => Subtype.ext ((jetKernelOneStepInputEnum f).apply_symm_apply x.val)
      right_inv := by
        rintro ⟨i, j, hj⟩
        apply hinj
        exact (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i, j⟩ }
  unfold firstTreeRoleCount
  rw [Fintype.card_congr E, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fintype.card_coe (S i).val).trans (S i).property

/-- The canonical balanced black/white/external occurrence family.
Balance is a finite role count, not a hypothesis about the output norm. -/
@[expose] noncomputable def jetKernelOneStepColorFamily {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg)
    (h : firstTreeRoleCount (jetKernelOneStepInputRole S a) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole S a) .fastBlack) :=
  firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
    (firstTreeBalancedRoleEnum (jetKernelOneStepInputRole S a) h)

/-- Each input word keeps exactly its original complete degree. -/
theorem jetKernelOneStepColorFamily_length {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg)
    (h : firstTreeRoleCount (jetKernelOneStepInputRole S a) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole S a) .fastBlack) (i : Fin r) :
    ((jetKernelOneStepColorFamily S a h).words i).length = f i := by
  simp [jetKernelOneStepColorFamily, firstTreeOccurrenceRelabel,
    jetKernelOneStepInputFamily, jetKernelOneStepInputWords]

end TiltedIsing.Impl.RG

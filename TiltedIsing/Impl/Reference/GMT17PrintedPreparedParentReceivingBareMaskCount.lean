-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Fast colour masks of a unary contour at fixed retained selection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical TiltedIsing.Impl.RG

private theorem unaryRoleCount_fast {f n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (a : Fin 1 → Fin (f + 2) → Bool) (b : Bool) :
    firstTreeRoleCount (jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (a i j)))
        (if b then .fastBlack else .fastWhite) =
      ((Finset.univ \ (S 0).val).filter fun k => a 0 k = b).card := by
  let e : Fin (f + 2) ≃ JetKernelOneStepInputSlots (fun _ : Fin 1 => f + 2) :=
    Equiv.ofBijective (fun k => ⟨0, k⟩) ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, by
      rintro ⟨i, k⟩
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact ⟨k, rfl⟩⟩
  let E := jetKernelOneStepInputEnum (fun _ : Fin 1 => f + 2)
  let t := e.trans E
  have ht (k : Fin (f + 2)) : E.symm (t k) = ⟨0, k⟩ := E.symm_apply_apply _
  rw [firstTreeRoleCount, ← Fintype.card_congr t.subtypeEquivOfSubtype, Fintype.card_subtype]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  unfold jetKernelOneStepInputRole
  change (let s := E.symm (t k); (if s.2 ∈ (S s.1).val then FirstTreeFieldRole.external
    else if (jetKernelOneStepColorRepresentative (a s.1 s.2)).1.val % 2 = 0
      then .fastBlack else .fastWhite) = (if b then .fastBlack else .fastWhite)) ↔ _
  rw [ht]
  by_cases hk : k ∈ (S 0).val <;> cases h : a 0 k <;> cases b <;>
    simp [hk, h, jetKernelOneStepColorRepresentative]

private theorem unaryFastComplement_card {f m n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (hf : f + 2 = m + m + n) :
    (Finset.univ \ (S 0).val).card = m + m := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    (S 0).property]
  change f + 2 - n = m + m
  omega

private theorem unaryColorFiber_mem_iff {f m n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (hf : f + 2 = m + m + n) (hn : 2 ≤ n) (he : Even (f + 2))
    (a : Fin 1 → Fin (f + 2) → Bool) :
    (∃ b : JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => n) S, b.val = a) ↔
      ((Finset.univ \ (S 0).val).filter fun k => a 0 k = true).card = m := by
  let role := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (a i j))
  have hw : firstTreeRoleCount role .fastWhite =
      ((Finset.univ \ (S 0).val).filter fun k => a 0 k = false).card :=
    unaryRoleCount_fast S a false
  have hb : firstTreeRoleCount role .fastBlack =
      ((Finset.univ \ (S 0).val).filter fun k => a 0 k = true).card :=
    unaryRoleCount_fast S a true
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ \ (S 0).val) (fun k => a 0 k = true)
  simp only [Bool.not_eq_true, unaryFastComplement_card S hf] at hpart
  have hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack ↔
      ((Finset.univ \ (S 0).val).filter fun k => a 0 k = true).card = m := by
    rw [hw, hb]
    omega
  constructor
  · rintro ⟨b, rfl⟩
    exact hbal.mp b.property.1
  · intro h
    have hn' : 2 ≤ firstTreeRoleCount role .external := by
      change 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole S _) .external
      simpa only [jetKernelOneStepInputRole_external_count, Fin.sum_univ_one] using hn
    exact ⟨⟨a, hbal.mpr h, hn', fun _ => he⟩, rfl⟩

/-- With the retained colours fixed, the canonical masks at a unary
contour with `m` fast pairs are counted by choosing the `m` black slots
from the `2 * m` fast occurrences. -/
theorem printedPreparedBare_fixedRetainedMask_card {f m n : ℕ}
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => n))
    (hf : f + 2 = m + m + n) (hn : 2 ≤ n) (he : Even (f + 2))
    (c : Fin (f + 2) → Bool) :
    Fintype.card {b : JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => n) S //
      ∀ k ∈ (S 0).val, b.val 0 k = c k} = (m + m).choose m := by
  let t := (S 0).val
  let u := Finset.univ \ t
  let F := JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => n) S
  let T := {b : F // ∀ k ∈ t, b.val 0 k = c k}
  let J := {w // w ∈ u.powersetCard m}
  let black (a : Fin 1 → Fin (f + 2) → Bool) := u.filter (fun k => a 0 k = true)
  have hBlack (b : T) : black b.val.val ∈ u.powersetCard m :=
    Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
      (unaryColorFiber_mem_iff S hf hn he b.val.val).mp ⟨b.val, rfl⟩⟩
  let get (b : T) : J := ⟨black b.val.val, hBlack b⟩
  have hg : Function.Bijective get := by
    constructor
    · intro a b h
      have h' : black a.val.val = black b.val.val := congrArg (fun j : J => j.val) h
      apply Subtype.ext
      apply Subtype.ext
      funext i k
      rw [Fin.eq_zero i]
      change a.val.val 0 k = b.val.val 0 k
      by_cases hk : k ∈ t
      · rw [a.property k hk, b.property k hk]
      · have hu : k ∈ u := by simp [u, hk]
        have hmem : k ∈ black a.val.val ↔ k ∈ black b.val.val := by rw [h']
        simp only [black, Finset.mem_filter, hu, true_and] at hmem
        cases ha : a.val.val 0 k <;> cases hb : b.val.val 0 k <;> simp_all
    · intro w
      let a (_ : Fin 1) (k : Fin (f + 2)) := if k ∈ t then c k else decide (k ∈ w.val)
      have hw := Finset.mem_powersetCard.mp w.property
      have hEq : black a = w.val := by
        ext k
        simp only [black, Finset.mem_filter, a]
        constructor
        · rintro ⟨hk, ha⟩
          have hkt : k ∉ t := (Finset.mem_sdiff.mp hk).2
          simpa only [ite_eq_right hkt, decide_eq_true_eq] using ha
        · intro hk
          have hku := hw.1 hk
          have hkt : k ∉ t := (Finset.mem_sdiff.mp hku).2
          exact ⟨hku, by simp [hkt, hk]⟩
      have ha : (black a).card = m := hEq ▸ hw.2
      obtain ⟨b, hb⟩ := (unaryColorFiber_mem_iff S hf hn he a).mpr ha
      refine ⟨⟨b, fun k hk => by rw [hb]; simp [a, hk]⟩, Subtype.ext ?_⟩
      change black b.val = w.val
      rw [hb, hEq]
  calc
    Fintype.card T = Fintype.card J := Fintype.card_congr (Equiv.ofBijective get hg)
    _ = (m + m).choose m := by
      rw [Fintype.card_coe, Finset.card_powersetCard, unaryFastComplement_card S hf]

end TiltedIsing.Impl.Reference.GMT17Printed

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullLabels
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Recovering the literal native colour datum from the original slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem colorDatum_eq_of_fields {r : ℕ} (d D : JetKernelOneStepColorDatum r)
    (hdegree : d.degree = D.degree)
    (hselection : HEq (fun i => (d.selection i).val) (fun i => (D.selection i).val))
    (hcolor : HEq d.color D.color) : d = D := by
  cases d with
  | mk hp degree retained selection color hb he even =>
    cases D with
    | mk hp' degree' retained' selection' color' hb' he' even' =>
      dsimp only at hdegree hselection hcolor
      subst degree'
      have hs := eq_of_heq hselection
      have hr : retained = retained' := by
        funext i
        exact (selection i).property.symm.trans
          ((congrArg Finset.card (congrFun hs i)).trans (selection' i).property)
      subst retained'
      have heq : selection = selection' := funext fun i => Subtype.ext (congrFun hs i)
      subst selection'
      have hc := eq_of_heq hcolor
      subst color'
      rfl

/-- On a supported native address, the original retained slots and the
actual colours recover the original canonical datum used by the cut.
This holds even when different native slots have the same coordinate. -/
theorem physicalT3_quarticCorrectionDatum_eq_of_slotReadback
    {r q : ℕ} (d : JetKernelOneStepColorDatum r)
    (order : (Σ i : Fin r, Fin (d.degree i+2)) ≃ Fin (q+q+4))
    (leg : Fin (q+q+4) → JetLeg)
    (hB : ∀ j, j.val < q → (leg j).1.val % 2 = 0)
    (hW : ∀ j, q ≤ j.val → j.val < q+q → (leg j).1.val % 2 ≠ 0)
    (e : Fin (d.pairs+d.pairs+d.external) ≃ Fin (q+q+4))
    (he : ∀ j, d.pairs+d.pairs ≤ j.val ↔ q+q ≤ (e j).val)
    (hword : ∀ i j, e ((d.family.words i).get j) = order ⟨i, Fin.cast (d.length i) j⟩)
    (hm : ∀ i, d.mask i (fun j => leg (e ((d.family.words i).get j)))) :
    (physicalT3QuarticCorrectionDatum d.arity_pos d.degree d.even order leg hB hW).val = d := by
  let f (i : Fin r) := d.degree i+2
  let E := jetKernelOneStepInputEnum f
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let A := firstTreeBalancedRoleEnum role d.balanced
  let D := (physicalT3QuarticCorrectionDatum d.arity_pos d.degree d.even order leg hB hW).val
  have hrole (j : Fin (d.pairs+d.pairs+d.external)) :
      role (A j) = .external ↔ d.pairs+d.pairs ≤ j.val := by
    refine Fin.addCases (m := d.pairs+d.pairs) (n := d.external) ?_ ?_ j
    · intro k
      refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ k
      · intro i
        have hb : role (A (Fin.castAdd d.external (Fin.castAdd d.pairs i))) = .fastBlack :=
          firstTreeBalancedRoleEnum_black role d.balanced i
        constructor
        · intro h
          cases hb.symm.trans h
        · intro h
          change d.pairs+d.pairs ≤ i.val at h
          have hi := i.isLt
          omega
      · intro i
        have hw : role (A (Fin.castAdd d.external (Fin.natAdd d.pairs i))) = .fastWhite :=
          firstTreeBalancedRoleEnum_white role d.balanced i
        constructor
        · intro h
          cases hw.symm.trans h
        · intro h
          change d.pairs+d.pairs ≤ d.pairs+i.val at h
          have hi := i.isLt
          omega
    · intro i
      have he' : role (A (Fin.natAdd (d.pairs+d.pairs) i)) = .external :=
        firstTreeBalancedRoleEnum_external role d.balanced i
      exact ⟨fun _ => by change d.pairs + d.pairs ≤ d.pairs + d.pairs + i.val; omega, fun _ => he'⟩
  have hlabel (i : Fin r) (j : Fin (d.family.words i).length) :
      A ((d.family.words i).get j) = E ⟨i,Fin.cast (d.length i) j⟩ := by
    let label (k : Fin (f i)) := A.symm (E ⟨i,k⟩)
    have hw : d.family.words i = List.ofFn label :=
      List.map_ofFn (f := fun k : Fin (f i) => E ⟨i,k⟩) (g := A.symm)
    have hget {a b : List (Fin (d.pairs+d.pairs+d.external))} (h : a = b) (j : Fin a.length) :
        a.get j = b.get (Fin.cast (congrArg List.length h) j) := by
      subst b
      rfl
    exact (congrArg A ((hget hw j).trans (List.get_ofFn label _))).trans (A.apply_symm_apply _)
  apply colorDatum_eq_of_fields D d rfl
  · apply heq_of_eq
    change (fun i => Finset.univ.filter (fun t : Fin (d.degree i+2) => q+q ≤ (order ⟨i,t⟩).val)) =
      (fun i => (d.selection i).val)
    funext i
    ext k
    have hcast : Fin.cast (d.length i) (Fin.cast (d.length i).symm k) = k := Fin.ext rfl
    let j := Fin.cast (d.length i).symm k
    have hj : A ((d.family.words i).get j) = E ⟨i,k⟩ := by
      simpa only [j, hcast] using hlabel i j
    have hword' : e ((d.family.words i).get j) = order ⟨i,k⟩ := by
      simpa only [j, hcast] using hword i j
    change k ∈ Finset.univ.filter (fun t => q+q ≤ (order ⟨i,t⟩).val) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      q+q ≤ (order ⟨i,k⟩).val ↔ q+q ≤ (e ((d.family.words i).get j)).val :=
        Iff.of_eq (congrArg (fun a : Fin (q+q+4) => q+q ≤ a.val) hword'.symm)
      _ ↔ d.pairs+d.pairs ≤ ((d.family.words i).get j).val := (he _).symm
      _ ↔ role (A ((d.family.words i).get j)) = .external := (hrole _).symm
      _ ↔ role (E ⟨i,k⟩) = .external := Iff.of_eq (congrArg (fun z => role z = .external) hj)
      _ ↔ k ∈ (d.selection i).val := d.original_external_iff ⟨i,k⟩
  · apply heq_of_eq
    funext i k
    let j := Fin.cast (d.length i).symm k
    have hcast : Fin.cast (d.length i) j = k := Fin.ext rfl
    have hs := hm i j
    change (leg (e ((d.family.words i).get j))).1.val % 2 = 0 ↔
      d.color i (Fin.cast (d.length i) j) = true at hs
    rw [hword, hcast] at hs
    change decide ((leg (order ⟨i,k⟩)).1.val % 2 = 0) = d.color i k
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hs)

end TiltedIsing.Impl.RG.Packet3

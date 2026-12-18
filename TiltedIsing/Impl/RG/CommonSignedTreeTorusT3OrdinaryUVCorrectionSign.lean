-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrdering
import Mathlib.Tactic

/-! # The fermionic sign on a binary quartic correction address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

private theorem binaryAddress_sign {q n : ℕ} (hq : q = 1) (hn : n = 4)
    {a : GaussianOccurrenceFamily (Fin 2) (q + q + n)}
    {S : Finset (Fin (q + q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (full : Fin 6 → JetLeg × Pt) (hf : Function.Injective full)
    (r : Equiv.Perm (Fin 6))
    (hz : ∀ i, v.2.2.1.val i = full ⟨i.val, by have := i.isLt; omega⟩)
    (ext : Fin n → JetLeg × Pt)
    (hext : ∀ i, ext i = full ⟨2 + i.val, by have := i.isLt; omega⟩)
    (hword : List.ofFn (full ∘ r) = (List.ofFn
        (physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 0)) ++
      List.ofFn (physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v 1)) :
    (v.2.1.sign : ℂ) * a.wickSign = (r.sign : ℂ) := by
  subst q n
  let π := v.2.1
  let out : Equiv.Perm (Fin 6) :=
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin 2)) π)
  let W := gaussianOccurrencePermutation _ a.partition
  let Y := physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
  have hY : Y = full ∘ out := by
    funext j
    refine Fin.addCases (m := 2) (n := 4) ?_ ?_ j
    · intro k
      have ho : out (Fin.castAdd 4 k) = Fin.castAdd 4 k := by
        change out ((@finSumFinEquiv 2 4) (Sum.inl k)) = _
        simp [out, Equiv.permCongr_apply] <;> rfl
      change Fin.append v.2.2.1.val (ext ∘ π) (Fin.castAdd 4 k) = full (out (Fin.castAdd 4 k))
      rw [Fin.append_left, ho]
      exact hz k
    · intro k
      have ho : out (Fin.natAdd 2 k) = Fin.natAdd 2 (π k) := by
        change out ((@finSumFinEquiv 2 4) (Sum.inr k)) = _
        simp [out, Equiv.permCongr_apply] <;> rfl
      change Fin.append v.2.2.1.val (ext ∘ π) (Fin.natAdd 2 k) = full (out (Fin.natAdd 2 k))
      rw [Fin.append_right, ho]
      exact hext (π k)
  have hw : List.ofFn W = a.words 0 ++ a.words 1 := by
    rw [gaussianOccurrencePermutation_ofFn,
      show (Finset.univ : Finset (Fin 2)).sort (· ≤ ·) = [0, 1] by rw [Fin.sort_univ]; rfl]
    simp
  have hlist : List.ofFn (Y ∘ W) = List.ofFn (full ∘ r) := by
    rw [← List.map_ofFn, hw, List.map_append, hword]
    simp only [physicalT3PlaneChildWord, ← List.map_ofFn, List.ofFn_get, Y]
  have heq : out * W = r := by
    apply Equiv.ext
    intro j
    apply hf
    have hfun : (fun k => full (out (W k))) = full ∘ r :=
      List.ofFn_injective (by simpa only [hY, Function.comp_def] using hlist)
    exact congrFun hfun j
  rw [← heq, GaussianOccurrenceFamily.wickSign]
  simp [out, W, π, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    pairNormalization, Units.val_mul, Int.cast_mul]

/-- The canonical Wick sign and the receiving permutation together give the
sign of the original six labels in child order. This uses the actual
ordered native address, so the Wick sign alone is allowed to change when
the canonical datum assigns new retained labels. -/
theorem physicalT3_binaryQuarticCorrectionAddress_sign_of_order
    (degree : Fin 2 → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin 2, Fin (degree i + 2)) ≃ Fin 6)
    (full : Fin 6 → JetLeg × Pt) (hf : Function.Injective full)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (hjoin : (order.symm 0).1 ≠ (order.symm 1).1)
    (r : Equiv.Perm (Fin 6))
    (hr : List.ofFn r = (List.ofFn (fun j : Fin (degree 0 + 2) => order ⟨0,j⟩)) ++
      List.ofFn (fun j : Fin (degree 1 + 2) => order ⟨1,j⟩)) :
    let D := physicalT3BinaryQuarticCorrectionDatum degree even order (Prod.fst ∘ full) hB hW
    let d := D.val
    let z (j : Fin (d.pairs + d.pairs)) :=
      full ⟨j.val, by have h : d.pairs = 1 := D.property.1; have := j.isLt; omega⟩
    let ext (j : Fin d.external) :=
      full ⟨2 + j.val, by have h : d.external = 4 := D.property.2; have := j.isLt; omega⟩
    ∀ (F : PhysicalT3PlaneShellCutoff), z ∈ F.internal d.pairs →
      ∃ v : PhysicalT3ProductionVertex d.family [] (F.internal d.pairs),
        v.2.2.1.val = z ∧
        (∀ i (j : Fin (d.family.words i).length),
          physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
            full (order ⟨i, Fin.cast (d.length i) j⟩)) ∧
        (v.2.1.sign : ℂ) * d.family.wickSign = (r.sign : ℂ) := by
  intro D d z ext F hz
  obtain ⟨v, hv, hword⟩ :=
    physicalT3_binaryQuarticCorrectionAddress_of_order degree even order full hB hW hjoin F hz
  refine ⟨v, hv, hword, binaryAddress_sign D.property.1 D.property.2 v full hf r
    (fun i => congrFun hv i) ext (fun _ => rfl) ?_⟩
  have hchild (i : Fin 2) :
      List.ofFn (physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i) =
        List.ofFn (fun j : Fin (degree i + 2) => full (order ⟨i,j⟩)) := by
    rw [show physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i =
      (fun j : Fin (degree i + 2) => full (order ⟨i,j⟩)) ∘ Fin.cast (d.length i)
      from funext (hword i)]
    exact (List.ofFn_congr (d.length i).symm
      (fun j : Fin (degree i + 2) => full (order ⟨i,j⟩))).symm
  refine Eq.trans ?_ (congrArg₂ List.append (hchild 0).symm (hchild 1).symm)
  rw [← List.map_ofFn, hr, List.map_append]
  simp only [List.map_ofFn]
  rfl

end TiltedIsing.Impl.RG.Packet3

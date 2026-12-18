-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainChildOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainReferenceSign
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainBlockSign
import Mathlib.Tactic

/-! # Sign of the arbitrary-order labelled chain orbit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem ofFn_permutation {N : ℕ} (e : Equiv.Perm (Fin N)) :
    (List.ofFn e).Perm (List.finRange N) := by
  simpa only [Function.id_comp, Function.comp_id, List.ofFn_id] using
    e.ofFn_comp_perm (id : Fin N → Fin N)

private theorem sign_of_word_ofFn {N : ℕ} (f : Equiv.Perm (Fin N))
    (w : List (Fin N)) (h : w.Perm (List.finRange N)) (hw : w = List.ofFn f) :
    (gaussianOccurrencePermutation w h).sign = f.sign := by
  congr 1
  apply Equiv.ext
  exact congrFun (List.ofFn_injective ((gaussianOccurrencePermutation_ofFn _ h).trans hw))

/-- The concatenated word of an arbitrary labelled placement carries
one minus per selected chain edge and the original within-child signs.
The connected and child factorials are independent of these signs. -/
theorem physicalT3_chainChildOrder_concat_sign {n : ℕ}
    (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n) :
    let word (i : Fin (n+1)) := List.ofFn (fun j : Fin (physicalT3ChainChildDegree orb.1 i+2) =>
      physicalT3ChainChildOrder black edge orb ⟨i,j⟩)
    let all := (List.ofFn word).flatten
    ∀ h : all.Perm (List.finRange (n+n+4)),
      ((gaussianOccurrencePermutation all h).sign : ℂ) * Grassmann.pairNormalization n =
        (-1 : ℂ)^(∑ l, length l) * ((orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ)) := by
  intro word all h
  classical
  let Step := Σ l : Fin 4, Fin (length l)
  let Slots (v : Option Step) := Fin (v.elim 2 (fun _ => 0) + 2)
  let G := (physicalT3ChainGroupedSlots black edge).symm
  let slot (v : Option Step) (j : Slots v) := G (physicalT3ChainOwnerSlots length ⟨v,j⟩)
  let raw (v : Option Step) := List.ofFn (slot v)
  let p (v : Option Step) : Equiv.Perm (Slots v) := physicalT3ChainRolePerm orb v
  let lift (v : Option Step) : Equiv.Perm (Fin (raw v).length) :=
    (finCongr (List.length_ofFn (f := slot v))).permCongr.symm (p v)
  let children := List.ofFn orb.1.symm
  let reference := none :: List.ofFn (some ∘ edge.symm)
  let B := children.map (fun v => (⟨raw v, lift v⟩ :
    Σ w : List (Fin (n+n+4)), Equiv.Perm (Fin w.length)))
  let base := physicalT3ChainReferenceConcat length black edge
  have hchildren : children.Perm reference := by
    have h1 : children.Nodup := List.nodup_ofFn.mpr orb.1.symm.injective
    have h2 : reference.Nodup := by
      dsimp only [reference]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_ofFn.mpr ((Option.some_injective _).comp edge.symm.injective)⟩
      simp
    apply (List.perm_ext_iff_of_nodup h1 h2).mpr
    intro x
    have h1 : x ∈ children := List.mem_ofFn.mpr ⟨orb.1 x, orb.1.symm_apply_apply x⟩
    have h2 : x ∈ reference := by
      cases x with
      | none => simp [reference]
      | some s =>
        exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨edge s, congrArg some (edge.symm_apply_apply s)⟩)
    exact ⟨fun _ => h2, fun _ => h1⟩
  have hbase : (reference.map raw).flatten = List.ofFn base := by
    change _ = List.ofFn (physicalT3ChainReferenceConcat length black edge)
    rw [physicalT3_chainReferenceConcat_ofFn]
    change (raw none :: (List.ofFn (some ∘ edge.symm)).map raw).flatten = _
    simp only [List.flatten_cons, List.map_ofFn]
    congr 1
  have href : (reference.map raw).flatten.Perm (List.finRange (n+n+4)) := by
    rw [hbase]
    exact ofFn_permutation base
  have hraw : (B.map Sigma.fst).flatten = (children.map raw).flatten := by
    simp only [B, List.map_map, Function.comp_def]
  have hrawPerm : (B.map Sigma.fst).flatten.Perm (List.finRange (n+n+4)) := by
    rw [hraw]
    exact (hchildren.map raw).flatten.trans href
  have hrawEven : ∀ l ∈ B.map Sigma.fst, Even l.length := by
    rw [show B.map Sigma.fst = children.map raw by simp [B, List.map_map, Function.comp_def]]
    intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    cases v with
    | none => simpa [raw, Slots] using (show Even (4 : ℕ) by decide)
    | some s => simp [raw, Slots]
  have hpermWord (v : Option Step) :
      List.ofFn ((raw v).get ∘ lift v) = List.ofFn (slot v ∘ p v) := by
    rw [List.ofFn_congr (List.length_ofFn (f := slot v))]
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply, lift, Equiv.permCongr_symm_apply, List.get_ofFn,
      finCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self]
    exact List.get_ofFn _ _
  have hfull : (B.map (fun k => List.ofFn (k.1.get ∘ k.2))).flatten = all := by
    simp only [B, children, List.map_map, List.map_ofFn, Function.comp_def]
    change (List.ofFn (fun i => List.ofFn ((raw (orb.1.symm i)).get ∘ lift (orb.1.symm i)))).flatten = all
    simp only [hpermWord]
    dsimp only [all, word]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    change slot (orb.1.symm i) (p (orb.1.symm i) j) =
      (physicalT3ChainGroupedSlots black edge).symm (physicalT3ChainChildSlots orb ⟨i,j⟩)
    exact (congrArg G (physicalT3_chainChildSlots_apply orb i j)).symm
  have hfullPerm : (B.map (fun k => List.ofFn (k.1.get ∘ k.2))).flatten.Perm
      (List.finRange (n+n+4)) := by
    rw [hfull]
    exact h
  have hN : n+n+4 = 2*(n+2) := by omega
  have hsign₁ := physicalT3_correctionConcatSign_of_slotPerms hN B hrawPerm hfullPerm
  have hsign₂ := physicalT3_correctionConcatSign_eq_of_evenBlocks hN
    (show (B.map Sigma.fst).Perm (reference.map raw) from by
      simpa only [B, List.map_map, Function.comp_def] using hchildren.map raw)
    hrawEven hrawPerm href
  have hprod : (B.map (fun k => (k.2.sign : ℂ))).prod =
      (orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ) := by
    simp only [B, children, List.map_map, List.map_ofFn, Function.comp_def, lift,
      Equiv.permCongr_symm, Equiv.Perm.sign_permCongr, List.prod_ofFn]
    calc
      _ = ∏ v : Option Step, ((p v).sign : ℂ) := Equiv.prod_comp orb.1.symm _
      _ = _ := by rw [Fintype.prod_option]; rfl
  have hbaseSign := congrArg (fun z : ℤˣ => (z : ℂ)) (sign_of_word_ofFn base _ href hbase)
  have ha : ((gaussianOccurrencePermutation all h).sign : ℂ) =
      (orb.2.1.sign : ℂ) * (∏ s, ((orb.2.2 s).sign : ℂ)) * (base.sign : ℂ) := by
    simpa only [hfull, hprod, hsign₂, hbaseSign] using hsign₁
  rw [ha, mul_assoc, physicalT3_chainReferenceConcat_sign]
  ring

/-- The canonical native words read the sign of the chain placement
through the original occurrence equivalence, before applying the
physical coefficient of any child. -/
theorem physicalT3_chainNativeConcat_sign_of_childOrder {n : ℕ}
    (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (e : Equiv.Perm (Fin (n+n+4)))
    (hlen : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
    (hword : ∀ i j, e ((a.words i).get j) =
      physicalT3ChainChildOrder black edge orb ⟨i, Fin.cast (hlen i) j⟩) :
    ((e * gaussianOccurrencePermutation _ a.partition).sign : ℂ) *
        Grassmann.pairNormalization n =
      (-1 : ℂ)^(∑ l, length l) * ((orb.2.1.sign : ℂ) * ∏ s, ((orb.2.2 s).sign : ℂ)) := by
  let word (i : Fin (n+1)) := List.ofFn (fun j : Fin (physicalT3ChainChildDegree orb.1 i+2) =>
    physicalT3ChainChildOrder black edge orb ⟨i,j⟩)
  let E := e * gaussianOccurrencePermutation _ a.partition
  have hw (i : Fin (n+1)) : word i = (a.words i).map e := by
    rw [← List.ofFn_get (a.words i), List.map_ofFn, List.ofFn_congr (hlen i)]
    apply congrArg List.ofFn
    funext j
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using
      (hword i (Fin.cast (hlen i).symm j)).symm
  have hlist : List.ofFn word =
      (Finset.univ.sort (fun i j : Fin (n+1) => i ≤ j)).map word := by
    rw [Fin.sort_univ, ← List.ofFn_id, List.map_ofFn, Function.comp_id]
  have hE : (List.ofFn word).flatten = List.ofFn E := by
    rw [hlist, show List.ofFn E = List.ofFn (e ∘ gaussianOccurrencePermutation _ a.partition) from rfl,
      ← List.map_ofFn, gaussianOccurrencePermutation_ofFn, List.map_flatten, List.map_map]
    congr 1
    exact List.map_congr_left (fun i _ => hw i)
  have h : ((List.ofFn word).flatten).Perm (List.finRange (n+n+4)) := by
    rw [hE]
    exact ofFn_permutation E
  have hs := physicalT3_chainChildOrder_concat_sign length black edge orb h
  exact (congrArg (fun σ : ℤˣ => (σ : ℂ) * Grassmann.pairNormalization n)
    (sign_of_word_ofFn E _ h hE)).symm.trans hs

end TiltedIsing.Impl.RG.Packet3

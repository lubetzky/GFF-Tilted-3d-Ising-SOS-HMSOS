-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchProbe

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffCover

/-! # Coverage of original untouched branching occurrences -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel
open Item5PrimitivePrefix (fieldRowsIx)

private theorem branchRoot_heq {r n n' : ℕ} {e e' : SourceWord}
    (d : JetKernelOneStepColorDatum (r + 2)) (h : d.external = n) (h' : d.external = n')
    (v : Item5CenteredUnmarkedAddress d.family e) (v' : Item5CenteredUnmarkedAddress d.family e')
    (he : e = e') (hv : HEq v v') :
    HEq (⟨.inr ⟨r, ⟨d, h⟩⟩, v⟩ : Item5UnmarkedFieldAddress n e)
      (⟨.inr ⟨r, ⟨d, h'⟩⟩, v'⟩ : Item5UnmarkedFieldAddress n' e') := by
  subst n n' e'
  cases eq_of_heq hv
  rfl

private theorem castSigma_fst_heq {P : Type} {A : P → Type} {B : (p : P) → A p → Type}
    {p q : P} (h : p = q) (v : Sigma (B p)) :
    HEq (Equiv.cast (congrArg (fun p => Sigma (B p)) h) v).1 v.1 := by
  subst q
  rfl

private theorem repackSigma {A : Type} {B : A → Type} (v : Sigma B) {a : A} (h : v.1 = a) :
    (⟨a, cast (congrArg B h) v.2⟩ : Sigma B) = v := by
  subst a
  cases v
  rfl

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem of_cast_perm_heq {n n' : ℕ} (h : n = n') (π : Equiv.Perm (Fin n)) :
    HEq ((finCongr h).permCongr π) π := by
  subst n'
  rfl

private theorem column_pack_eq
    (X : Item5PrimitivePrefix D) (j m : ℕ)
    (a b : Item5RelativeSourceSlot m) (h : a = b)
    (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) (π' : Equiv.Perm (Fin (b.atAnchor 0).degree))
    (hπ : HEq π π') (q : Item5RemainderSlot)
    (ha : ((a.atAnchor 0).exteriorProbe D π).slot = q)
    (hb : ((b.atAnchor 0).exteriorProbe D π').slot = q)
    (i : fieldRowsIx X j (X.addressRemainder j) ((b.atAnchor 0).exteriorProbe D π').slot) :
    let A := X.unchangedWickAddresses j false
    let I := fieldRowsIx X j (X.addressRemainder j)
    let v := Equiv.cast (congrArg I hb) i
    (⟨a, ⟨π, Equiv.cast (congrArg I ha.symm) v⟩⟩ : Σ p : Item5RelativeSourceSlot m,
      (A (p.atAnchor 0)).Ix) = ⟨b, ⟨π', i⟩⟩ := by
  subst b
  cases eq_of_heq hπ
  subst q
  rfl

/-- Every original cutoff occurrence with branching color is the image of
a complete placed column. The parent permutation and all child indices
are recovered even if some sources or field coordinates coincide. -/
theorem untouchedBranch_exists_column_of_selected
    (X : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (a : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) :
    let A := X.unchangedWickAddresses j false
    let p := ((a.atAnchor 0).exteriorProbe D π).slot
    ∀ v : fieldRowsIx X j (X.addressRemainder j) p,
      v.1 ∈ untouchedBranchWindow D j p F →
      ∃ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
        (col : Item5UntouchedBranchLabel d.family m 0) (i : (col.children X j d).Ix),
        col.originalColumn X j d i = (⟨a, ⟨π, v⟩⟩ : Σ p : Item5RelativeSourceSlot m,
          (A (p.atAnchor 0)).Ix) := by
  intro A p v hsel
  rcases v with ⟨⟨c, b⟩, i⟩
  cases c with
  | inl c =>
    have h := (Finset.mem_filter.mp hsel).2
    change true = false at h
    cases h
  | inr data =>
    obtain ⟨r, d, hd⟩ := data
    let q := a.atAnchor 0
    let e := a.2.1.2
    have hp := a.exteriorProbe_atAnchor_zero_slot D π
    have hdeg : d.external = a.1 + 2 := hd.trans (congrArg Item5RemainderSlot.degree hp)
    have hword : p.word = List.ofFn e.val := by
      refine (congrArg Item5RemainderSlot.word hp).trans ?_
      change List.ofFn (item5TranslatePinnedSources m 0 0 e).val = List.ofFn e.val
      apply congrArg List.ofFn
      funext k
      change item5SourceAt (anchor (e.val k) + (0 - 0)) (e.val k).2 = _
      rw [sub_self, add_zero, item5SourceAt_reconstruct]
    let E (w : SourceWord) := Item5CenteredUnmarkedAddress d.family w
    let b₀ : E (List.ofFn e.val) := cast (congrArg E hword) b
    let ρ := (finCongr hdeg).permCongr.symm π
    let col₀ : Item5BranchExteriorLabel d.family m 0 :=
      ⟨((a.2.1.1 ∘ Fin.cast hdeg, e), a.2.2 ∘ Fin.cast hdeg), ρ, ⟨b₀.1, b₀.2.1, b₀.2.2.1, b₀.2.2.2, .inl 0⟩⟩
    let col := Item5UntouchedBranchLabel.ofGeometry (ofExterior col₀)
    let g := col.geometry
    have hg : g = ofExterior col₀ := Item5UntouchedBranchLabel.geometry_ofGeometry _ rfl
    have hrev : g.toExterior = col₀ := (congrArg toExterior hg).trans (toExterior_ofExterior col₀)
    have hn : d.external - 2 = a.1 := by omega
    have hparent : parent d g = a := by
      unfold parent
      rw [hrev]
      apply Sigma.ext hn
      have hf (k : Fin (d.external - 2 + 2)) :
          Fin.cast hdeg (Fin.cast (Nat.sub_add_cancel d.nonconstant) k) =
            Fin.cast (congrArg (· + 2) hn) k := Fin.cast_cast ..
      have hx : (a.2.1.1 ∘ Fin.cast hdeg) ∘ Fin.cast (Nat.sub_add_cancel d.nonconstant) =
          a.2.1.1 ∘ Fin.cast (congrArg (· + 2) hn) := funext fun k => congrArg a.2.1.1 (hf k)
      have hl : (a.2.2 ∘ Fin.cast hdeg) ∘ Fin.cast (Nat.sub_add_cancel d.nonconstant) =
          a.2.2 ∘ Fin.cast (congrArg (· + 2) hn) := funext fun k => congrArg a.2.2 (hf k)
      change HEq (((a.2.1.1 ∘ Fin.cast hdeg) ∘ Fin.cast _, e),
        (a.2.2 ∘ Fin.cast hdeg) ∘ Fin.cast _) a.2
      rw [hx, hl]
      exact slot_data_heq hn a.2.1 a.2.2
    have hπ₀ : HEq ρ π := of_cast_perm_heq hdeg.symm π
    have hπ₁ : HEq (parentPermutation d g) ρ :=
      of_cast_perm_heq (Nat.sub_add_cancel d.nonconstant).symm ρ
    have hπ := hπ₁.trans hπ₀
    have hslot : p = g.probeSlot := by
      have sameProbe (a b : Item5RelativeSourceSlot m) (h : a = b)
          (α : Equiv.Perm (Fin (a.atAnchor 0).degree)) (β : Equiv.Perm (Fin (b.atAnchor 0).degree))
          (hp : HEq α β) : ((a.atAnchor 0).exteriorProbe D α).slot =
            ((b.atAnchor 0).exteriorProbe D β).slot := by
        subst b
        rw [eq_of_heq hp]
      exact (sameProbe _ _ hparent _ _ hπ).symm.trans (parentProbe_eq d g)
    let root : Item5UnmarkedFieldAddress p.degree p.word := ⟨.inr ⟨r, ⟨d, hd⟩⟩, b⟩
    let C (s : Item5RemainderSlot) (label : Item5UnmarkedFieldAddress s.degree s.word) :=
      (X.untouchedChildren j s label).Ix
    let I (s : Item5RemainderSlot) := Sigma (C s)
    let v₀ : I p := ⟨root, i⟩
    let v' := Equiv.cast (congrArg I hslot) v₀
    let erase (v : Item5BranchExteriorLabel d.family m 0) :
        Σ e : SourceWord, Item5CenteredUnmarkedAddress d.family e :=
      ⟨List.ofFn v.1.1.2.val, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1⟩
    have hc₀ : HEq (col.fieldAddress d).2 (erase g.toExterior).2 := HEq.rfl
    have hc₁ : HEq (erase g.toExterior).2 b₀ :=
      (Sigma.mk.inj_iff.mp (congrArg erase hrev)).2
    have hc₂ : HEq b₀ b := cast_heq _ _
    have hc : HEq (col.fieldAddress d).2 b := hc₀.trans (hc₁.trans hc₂)
    have hroot : HEq (col.fieldAddress d) root := by
      exact @branchRoot_heq r g.probeSlot.degree p.degree g.probeSlot.word p.word d rfl hd
        (col.fieldAddress d).2 b (congrArg Item5RemainderSlot.word hslot).symm hc
    have hfst : HEq v'.1 root :=
      @castSigma_fst_heq Item5RemainderSlot (fun p => Item5UnmarkedFieldAddress p.degree p.word)
        C p g.probeSlot hslot v₀
    have hv : v'.1 = col.fieldAddress d := eq_of_heq (hfst.trans hroot.symm)
    let B := C g.probeSlot
    let root' := col.fieldAddress d
    let i' : B root' := cast (congrArg B hv) v'.2
    let pack (v : Sigma B) : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix :=
      ⟨parent d g, ⟨parentPermutation d g,
        Equiv.cast (congrArg I (parentProbe_eq (D := D) d g).symm) v⟩⟩
    have he := @repackSigma (Item5UnmarkedFieldAddress g.probeSlot.degree g.probeSlot.word) B
      v' root' hv
    have hpack := X.column_pack_eq j m _ _ hparent _ _ hπ g.probeSlot
      (parentProbe_eq d g) hslot v₀
    have hcol : col.originalColumn X j d i' = pack ⟨root', i'⟩ := by
      unfold Item5UntouchedBranchLabel.originalColumn pack
      rfl
    refine ⟨r, d, col, i', ?_⟩
    with_reducible exact hcol.trans ((congrArg pack he).trans hpack)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3

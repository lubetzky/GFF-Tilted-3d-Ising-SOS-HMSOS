-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffColumns

/-! # Coverage of the positive branch cutoff by complete rooted columns -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5PrimitivePrefix (fieldMarksIx)
open Item5BranchPlacementLabel

private theorem slot_data_heq {m n k : ℕ} (h : n = k)
    (p : Item5SourcePlacement (k + 2) m 0) (l : Fin (k + 2) → JetLeg) :
    HEq ((p.1 ∘ Fin.cast (congrArg (· + 2) h), p.2), l ∘ Fin.cast (congrArg (· + 2) h)) (p, l) := by
  subst k
  rfl

private theorem branchRoot_heq {r n n' : ℕ} {e e' : SourceWord}
    (d : JetKernelOneStepColorDatum (r + 2)) (h : d.external = n) (h' : d.external = n')
    (v : Item5CenteredAddress d.family e) (v' : Item5CenteredAddress d.family e')
    (he : e = e') (hv : HEq v v') :
    HEq (⟨.inr ⟨r, ⟨d, h⟩⟩, v⟩ : Item5FieldRootAddress n e)
      (⟨.inr ⟨r, ⟨d, h'⟩⟩, v'⟩ : Item5FieldRootAddress n' e') := by
  subst n n' e'
  cases eq_of_heq hv
  rfl

private theorem center_heq_of_exterior_eq {r q n m : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    {v v' : Item5BranchExteriorLabel a m 0} (h : v = v') : HEq v.2.2 v'.2.2 := by
  subst v'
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
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (a b : Item5RelativeSourceSlot m) (h : a = b)
    (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) (π' : Equiv.Perm (Fin (b.atAnchor 0).degree))
    (hπ : HEq π π') (q : Item5RemainderSlot)
    (ha : ((a.atAnchor 0).exteriorProbe D π).slot = q)
    (hb : ((b.atAnchor 0).exteriorProbe D π').slot = q)
    (i : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) ((b.atAnchor 0).exteriorProbe D π').slot) :
    let A := X.sourceWickAddresses Y j false
    let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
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
theorem sourceWickBranch_exists_column_of_selected
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (a : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) :
    let A := X.sourceWickAddresses Y j false
    let p := ((a.atAnchor 0).exteriorProbe D π).slot
    ∀ v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) p,
      v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
          (fun c => decide (c.1.siblings = 0) = false) →
      ∃ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
        (col : Item5BranchPlacementLabel d.family m 0) (i : (childFamily X Y j d col).Ix),
        originalColumn X Y j d col i = (⟨a, ⟨π, v⟩⟩ : Σ p : Item5RelativeSourceSlot m,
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
    let E (w : SourceWord) := Item5CenteredAddress d.family w
    let b₀ : E (List.ofFn e.val) := cast (congrArg E hword) b
    let ρ := (finCongr hdeg).permCongr.symm π
    let col₀ : Item5BranchExteriorLabel d.family m 0 :=
      ⟨((a.2.1.1 ∘ Fin.cast hdeg, e), a.2.2 ∘ Fin.cast hdeg), ρ, b₀⟩
    let col := ofExterior col₀
    have hrev : col.toExterior = col₀ := toExterior_ofExterior col₀
    have hn : d.external - 2 = a.1 := by omega
    have hparent : parent d col = a := by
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
    have hπ₁ : HEq (parentPermutation d col) ρ :=
      of_cast_perm_heq (Nat.sub_add_cancel d.nonconstant).symm ρ
    have hπ := hπ₁.trans hπ₀
    have hslot : p = col.probeSlot := by
      have sameProbe (a b : Item5RelativeSourceSlot m) (h : a = b)
          (α : Equiv.Perm (Fin (a.atAnchor 0).degree)) (β : Equiv.Perm (Fin (b.atAnchor 0).degree))
          (hp : HEq α β) : ((a.atAnchor 0).exteriorProbe D α).slot =
            ((b.atAnchor 0).exteriorProbe D β).slot := by
        subst b
        rw [eq_of_heq hp]
      exact (sameProbe _ _ hparent _ _ hπ).symm.trans (parentProbe_eq d col)
    let root : Item5FieldRootAddress p.degree p.word := ⟨.inr ⟨r, ⟨d, hd⟩⟩, b⟩
    let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let v₀ : I p := ⟨root, i⟩
    let v' := Equiv.cast (congrArg I hslot) v₀
    have hc₀ : HEq (fieldAddress d col).2 col.toExterior.2.2 := HEq.rfl
    have hc₁ : HEq col.toExterior.2.2 b₀ := center_heq_of_exterior_eq hrev
    have hc₂ : HEq b₀ b := cast_heq _ _
    have hc : HEq (fieldAddress d col).2 b := hc₀.trans (hc₁.trans hc₂)
    have hroot : HEq (fieldAddress d col) root := by
      exact @branchRoot_heq r col.probeSlot.degree p.degree col.probeSlot.word p.word d rfl hd
        (fieldAddress d col).2 b (congrArg Item5RemainderSlot.word hslot).symm hc
    let C (s : Item5RemainderSlot) (label : Item5FieldRootAddress s.degree s.word) :=
      (fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) s label).Ix
    have hfst : HEq v'.1 root :=
      @castSigma_fst_heq Item5RemainderSlot (fun p => Item5FieldRootAddress p.degree p.word)
        C p col.probeSlot hslot v₀
    have hv : v'.1 = fieldAddress d col := eq_of_heq (hfst.trans hroot.symm)
    let B := C col.probeSlot
    let i' : B (fieldAddress d col) := cast (congrArg B hv) v'.2
    refine ⟨r, d, col, i', ?_⟩
    have he : (⟨fieldAddress d col, i'⟩ : I col.probeSlot) = v' := @repackSigma _ B v' _ hv
    have he' := congrArg (fun (v : I col.probeSlot) =>
      (⟨parent d col, ⟨parentPermutation d col, Equiv.cast
        (congrArg I (parentProbe_eq (D := D) d col).symm) v⟩⟩ : Σ p : Item5RelativeSourceSlot m,
          (A (p.atAnchor 0)).Ix)) he
    exact he'.trans (X.column_pack_eq Y j m _ _ hparent _ _ hπ col.probeSlot
      (parentProbe_eq d col) hslot v₀)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3

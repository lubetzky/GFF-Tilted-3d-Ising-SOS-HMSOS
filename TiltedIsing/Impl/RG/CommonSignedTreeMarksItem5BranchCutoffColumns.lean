-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffReindex
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot

/-! # Exterior columns of the original positive-source branch -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

variable {D : KernelChart} {r m : ℕ}

/-- The unpermuted parent of the relative column. The lower degree index
comes from the canonical nonconstant output guard. -/
noncomputable def parent (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5BranchPlacementLabel d.family m 0) : Item5RelativeSourceSlot m :=
  let b := v.toExterior.1
  let hn : d.external - 2 + 2 = d.external := Nat.sub_add_cancel d.nonconstant
  ⟨d.external - 2, (b.1.1 ∘ Fin.cast hn, b.1.2), b.2 ∘ Fin.cast hn⟩

/-- Move the recorded exterior permutation to the original output index. -/
noncomputable def parentPermutation (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5BranchPlacementLabel d.family m 0) :
    Equiv.Perm (Fin ((parent d v).atAnchor 0).degree) :=
  (finCongr (Nat.sub_add_cancel d.nonconstant)).permCongr.symm v.1

private theorem slot_eq_of_fields {n n' : ℕ} (h : n' = n) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (⟨e, n', l ∘ Fin.cast h, x ∘ Fin.cast h⟩ : Item5RemainderSlot) = ⟨e, n, l, x⟩ := by
  subst n'
  rfl

/-- Rooted columns restore exactly the original exterior probe slot.
The source word is preserved in its original order. -/
theorem parentProbe_eq (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5BranchPlacementLabel d.family m 0) :
    (((parent d v).atAnchor 0).exteriorProbe D (parentPermutation d v)).slot = v.probeSlot := by
  rw [(parent d v).exteriorProbe_atAnchor_zero_slot D (parentPermutation d v)]
  let p := v.2.2.2.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let hn : d.external - 2 + 2 = d.external := Nat.sub_add_cancel d.nonconstant
  let f := parentPermutation d v
  have hf (i : Fin (d.external - 2 + 2)) :
      Fin.cast hn (f i) = v.1 (Fin.cast hn i) := by
    change Fin.cast hn (Fin.cast hn.symm (v.1 (Fin.cast hn i))) = _
    exact Fin.cast_cast ..
  have hw : ((parent d v).atAnchor 0).word = List.ofFn p.2.val := by
    change List.ofFn (item5TranslatePinnedSources m 0 0 p.2).val = _
    apply congrArg List.ofFn
    funext k
    change item5SourceAt (anchor (p.2.val k) + (0 - 0)) (p.2.val k).2 = _
    rw [sub_self, add_zero, item5SourceAt_reconstruct]
  have hl : (parent d v).2.2 ∘ f = l ∘ Fin.cast hn := by
    funext i
    change l (v.1.symm (Fin.cast hn (f i))) = l (Fin.cast hn i)
    exact (congrArg (l ∘ v.1.symm) (hf i)).trans
      (congrArg l (v.1.symm_apply_apply (Fin.cast hn i)))
  have hx : (parent d v).2.1.1 ∘ f = x ∘ Fin.cast hn := by
    funext i
    change x (v.1.symm (Fin.cast hn (f i))) = x (Fin.cast hn i)
    exact (congrArg (x ∘ v.1.symm) (hf i)).trans
      (congrArg x (v.1.symm_apply_apply (Fin.cast hn i)))
  let S (word : SourceWord) (legs : Fin (d.external - 2 + 2) → JetLeg)
      (positions : Fin (d.external - 2 + 2) → Pt) : Item5RemainderSlot :=
    ⟨word, d.external - 2 + 2, legs, positions⟩
  have hS := congrArg (fun w => S w ((parent d v).2.2 ∘ f) ((parent d v).2.1.1 ∘ f)) hw
  have hfields := congrArg₂ (S (List.ofFn p.2.val)) hl hx
  exact hS.trans (hfields.trans (slot_eq_of_fields hn _ l x))

/-- A complete rooted column points to an original relative occurrence,
including the original exterior permutation and the recursive address
tuple. This map is defined before the anchor and the common cutoff. -/
noncomputable def originalColumn (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5BranchPlacementLabel d.family m 0)
    (i : (childFamily X Y j d v).Ix) :
    Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (p.atAnchor 0)).Ix :=
  let I := Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)
  let label : I v.probeSlot := ⟨fieldAddress d v, i⟩
  ⟨parent d v, ⟨parentPermutation d v,
    Equiv.cast (congrArg I (parentProbe_eq (D := D) d v).symm) label⟩⟩

private theorem branch_probe_cast (X Y : Item5PrimitivePrefix D) (j : ℕ) (u : Pt)
    {p q : Item5RemainderSlot} (he : p = q)
    (v : Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) q)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let I := Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    X.sourceWickProbeMass Y F j false (p.translateSources u)
      (Item5PrimitivePrefix.translateFieldMarksFiber X Y j u p ho hn hm
        (Equiv.cast (congrArg I he.symm) v)) w W =
    X.sourceWickProbeMass Y F j false (q.translateSources u)
      (Item5PrimitivePrefix.translateFieldMarksFiber X Y j u q ho hn hm v) w W := by
  subst q
  rfl

/-- The column's original cutoff row has precisely the restored Wick
probe mass and the single exterior averaging factorial. -/
theorem originalColumn_row_eq (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5BranchPlacementLabel d.family m 0)
    (i : (childFamily X Y j d v).Ix) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j false
    let a := parent d v
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
      F w κ b s t u (originalColumn X Y j d v i) =
    (d.external.factorial : ENNReal)⁻¹ * X.sourceWickProbeMass Y F j false
      (v.probeSlot.translateSources u)
      (Item5PrimitivePrefix.translateFieldMarksFiber X Y j u v.probeSlot ho hn hm
        ⟨fieldAddress d v, i⟩) w (a.weight κ b s t u) := by
  intro A a ho hn hm
  let I := Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)
  let a₀ : I v.probeSlot := ⟨fieldAddress d v, i⟩
  let he := parentProbe_eq (D := D) d v
  let i₀ := Equiv.cast (congrArg I he.symm) a₀
  have hr := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m false a u F w κ b s t
    (parentPermutation d v) i₀
  have hm' := branch_probe_cast X Y j u he a₀ F w (a.weight κ b s t u)
  have hd : ((a.atAnchor 0).translateSources u).degree = d.external :=
    Nat.sub_add_cancel d.nonconstant
  have hfactor := congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) hd
  have join {g h x y z : ENNReal} (hr : z = g * x) (hm' : x = y) (hf : g = h) :
      z = h * y := by rw [hr, hm', hf]
  change item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
    F w κ b s t u ⟨a, ⟨parentPermutation d v, i₀⟩⟩ = _
  with_reducible exact join hr hm' hfactor

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

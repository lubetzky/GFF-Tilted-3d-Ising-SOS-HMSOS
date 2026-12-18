-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryPlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateRequests

/-! # Invert the ordered unary Wick placement at a positive word -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

/-- The selected unary child carries the whole positive word. Once the
center is known, an inherited address in the window has no other free
allocation, channel or component choices. -/
theorem eq_sourceUnaryAt_of_inherited
    {q n j : ℕ} {D : KernelChart} {e : SourceWord}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (v : Item5CenteredAddress a e) (he : e ≠ [])
    (h : ChannelIx a) (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (hv : v ∈ window Z (Item5CenteredState.selection D j))
    (hm : v.2.2.2.2 = .inl 0) :
    v = sourceUnaryAt h e v.2.2.1 := by
  have ho : v.1 = fun _ => 0 := by
    funext i
    exact Fin.ext (by omega)
  have hw : subword e v.1 (0 : Fin 1) = e := by
    rw [ho]
    simp [subword]
  have hc := ((mem_window Z _ v).mp hv).2 0
  have hregular : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular := by
    rw [hw] at hc
    simpa [Item5CenteredState.selection, he] using hc
  have hs : v.2.1 = h := (unaryChannel_subsingleton a).allEq _ _
  rcases v with ⟨owner, ch, center, c, mark⟩
  dsimp only at hs
  subst ch
  have hcomp : c = fun _ _ => .regular := by
    funext i _
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact hregular
  change owner = (fun _ => 0) at ho
  change mark = .inl 0 at hm
  subst owner
  subst mark
  rw [hcomp]
  rfl

/-- Moving the complete unary address leaves the allocation and
distinguished child fixed, while shifting every contracted field. -/
theorem translateWord_sourceUnaryAt
    {q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (h : ChannelIx a) (e : SourceWord) (z : Fin (q + q) → JetLeg × Pt) (t : Pt) :
    translateWord t (sourceUnaryAt h e z) =
      sourceUnaryAt h (e.map (item5TranslateSource t)) (item5TranslateCenters (q + q) t z) :=
  rfl

end Item5CenteredAddress

/-- Pulling the complete unary fields from their one child recovers
the original Wick word, including the positions of all contracted fields. -/
theorem item5PositiveUnaryComplete_childSlot
    (d : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (v : Item5CenteredAddress d.datum.family e)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt) :
    let s := v.childSlot l x 0
    let cast := Fin.cast (d.datum.length 0).symm
    item5PositiveUnaryComplete d (s.legs ∘ cast) (s.positions ∘ cast) =
      jetKernelOneStepOccurrences v.2.2.1 l x := by
  intro s cast
  funext k
  let o := (item5UnarySlots d.datum.family).symm k
  have h : (d.datum.family.words 0).get o = k :=
    (item5UnarySlots d.datum.family).apply_symm_apply k
  change (s.legs (cast (Fin.cast (d.datum.length 0) o)),
    s.positions (cast (Fin.cast (d.datum.length 0) o))) = _
  have hcast : cast (Fin.cast (d.datum.length 0) o) = o := Fin.ext rfl
  rw [hcast]
  change jetKernelOneStepOccurrences v.2.2.1 l x ((d.datum.family.words 0).get o) = _
  rw [h]

/-- The reconstruction reads exactly the retained labels in the original
exterior order, after undoing the canonical child ordering. -/
theorem item5PositiveUnaryRetained_childSlot
    (d : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (v : Item5CenteredAddress d.datum.family e)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt) :
    let s := v.childSlot l x 0
    let cast := Fin.cast (d.datum.length 0).symm
    item5PositiveUnaryRetained d (s.legs ∘ cast) (s.positions ∘ cast) = fun i => (l i, x i) := by
  intro s cast
  unfold item5PositiveUnaryRetained
  rw [item5PositiveUnaryComplete_childSlot d v l x]
  funext i
  change Fin.append v.2.2.1 (fun k => (l k, x k)) (Fin.natAdd _ i) = _
  exact Fin.append_right _ _ _

/-- Inverting the child ordering recovers the exact inherited address,
with the same channel and ordered source word. -/
theorem item5PositiveUnaryAddress_childSlot_inverse
    (d : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (h : ChannelIx d.datum.family)
    (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt) :
    let v := Item5CenteredAddress.sourceUnaryAt h e z
    let s := v.childSlot l x 0
    let cast := Fin.cast (d.datum.length 0).symm
    item5PositiveUnaryAddress d h e (s.legs ∘ cast) (s.positions ∘ cast) = v := by
  intro v s cast
  unfold item5PositiveUnaryAddress
  rw [item5PositiveUnaryComplete_childSlot d v l x]
  congr 1
  funext i
  change Fin.append z (fun k => (l k, x k)) (Fin.castAdd _ i) = _
  exact Fin.append_left _ _ _

/-- Reconstruction commutes with the common translation of the complete
field configuration. This acts on labels only. -/
theorem item5PositiveUnaryComplete_translate
    (d : JetKernelOneStepCanonicalSelfIndex)
    (l : Fin (d.1 + 2) → JetLeg) (x : Fin (d.1 + 2) → Pt) (t : Pt) :
    item5PositiveUnaryComplete d l (fun i => x i + t) =
      fun k => ((item5PositiveUnaryComplete d l x k).1,
        (item5PositiveUnaryComplete d l x k).2 + t) := rfl

end TiltedIsing.Impl.RG.Packet3

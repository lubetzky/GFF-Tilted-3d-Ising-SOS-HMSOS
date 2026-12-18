-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinatesRoundTrip

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindow
import Mathlib.Tactic

/-! # Recover the selected unary Wick label from the relative child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredAddress

/-- A selected inherited unary label on a positive word is uniquely
specified by its original center. The source allocation is the constant
map to its sole child, on either chart. -/
theorem eq_sourceUnaryAt_of_mem_window {D : KernelChart} {j q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)} {e : SourceWord}
    (he : e ≠ []) (Z : Finset (Fin (q + q) → JetLeg × Pt))
    (v : Item5CenteredAddress a e)
    (hv : v ∈ window Z (Item5CenteredState.selection D j))
    (hm : v.2.2.2.2 = .inl 0) (h : ChannelIx a) :
    v = sourceUnaryAt h e v.2.2.1 := by
  have hregular (i : Fin 1) :
      v.2.2.2.1 i (Finset.mem_univ i) = .regular := by
    have hc := ((mem_window Z _ v).mp hv).2 i
    rw [subword_fin_one] at hc
    simpa only [Item5CenteredState.selection, he, and_false, ite_false, Finset.mem_singleton] using hc
  have hchannel : v.2.1 = h := (unaryChannel_subsingleton a).allEq _ _
  rcases v with ⟨owner, ch, center, c, mark⟩
  dsimp only at hchannel
  subst ch
  have hcomp : c = fun _ _ => .regular := by
    funext i hi
    have hp : hi = Finset.mem_univ i := Subsingleton.elim _ _
    exact hp.symm ▸ hregular i
  have ho : owner = fun _ => (0 : Fin 1) := funext fun i =>
    Fin.ext (Nat.lt_one_iff.mp (owner i).isLt)
  change mark = .inl 0 at hm
  subst mark
  simp only [sourceUnaryAt, ho, hcomp]

end Item5CenteredAddress

namespace Item5RelativeSourceSlot

/-- The forward unary column reconstructs the complete selected
label and its exterior data at the restored absolute anchor.
The original source word and the center translation are included. -/
theorem unaryInput_recovers_label {m : ℕ} (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (u : Pt)
    (h : ChannelIx d.datum.family) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt) :
    let p := r.atAnchor u
    let v := (r.unaryInput d hd π z).atAnchor u
    item5PositiveUnaryAddress d h v.word v.legs v.positions =
      Item5CenteredAddress.sourceUnaryAt h p.word (item5TranslateCenters _ u z) ∧
    item5PositiveUnaryRetained d v.legs v.positions =
      fun i => (p.legs (π (Fin.cast hd i)), p.positions (π (Fin.cast hd i))) := by
  intro p v
  let l := fun i : Fin d.datum.external => p.legs (π (Fin.cast hd i))
  let x := fun i : Fin d.datum.external => p.positions (π (Fin.cast hd i))
  let y := item5TranslateCenters _ u z
  have hfull : item5PositiveUnaryComplete d v.legs v.positions =
      jetKernelOneStepOccurrences y l x := by
    have hx : x = fun i => r.2.1.1 (π (Fin.cast hd i)) + u := by
      funext i
      change r.2.1.1 (π (Fin.cast hd i)) + (u - 0) = _
      rw [sub_zero]
    rw [hx]
    exact r.unaryInput_complete_atAnchor d hd π u z
  constructor
  · change Item5CenteredAddress.sourceUnaryAt h p.word
        (item5PositiveUnaryComplete d v.legs v.positions ∘ Fin.castAdd d.datum.external) =
      Item5CenteredAddress.sourceUnaryAt h p.word y
    apply congrArg (Item5CenteredAddress.sourceUnaryAt h p.word)
    calc
      _ = jetKernelOneStepOccurrences y l x ∘ Fin.castAdd d.datum.external :=
        congrArg (fun f => f ∘ Fin.castAdd d.datum.external) hfull
      _ = y := funext fun i => Fin.append_left y (fun k => (l k, x k)) i
  · let read (f : Fin (d.datum.pairs + d.datum.pairs + d.datum.external) → JetLeg × Pt) :=
      f ∘ Fin.natAdd (d.datum.pairs + d.datum.pairs)
    exact (congrArg read hfull).trans (funext fun i =>
      Fin.append_right y (fun k => (l k, x k)) i)

end Item5RelativeSourceSlot

end TiltedIsing.Impl.RG.Packet3

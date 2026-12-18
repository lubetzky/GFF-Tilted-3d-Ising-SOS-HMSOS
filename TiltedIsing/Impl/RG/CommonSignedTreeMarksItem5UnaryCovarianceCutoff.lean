-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickProbe
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBranchOccurrenceArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeForward

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickEnvelopeRows
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickChildMass
import Mathlib.Tactic

/-! # Original unary covariance occurrences in canonical coordinates -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The complete canonical cofactor label at one exterior probe, with
a single regular child and both selected residual-entry indices. -/
structure Item5UnaryCofactorLabel (p : Item5RemainderSlot) where
  color : JetKernelOneStepCanonicalSelfIndex
  degree_eq : color.datum.external = p.degree
  channel : ChannelIx color.datum.family
  centers : Fin (color.datum.pairs + color.datum.pairs) → JetLeg × Pt
  cofactor : Fin (color.datum.pairs - channel.1.val.toList.length) ×
    Fin (color.datum.pairs - channel.1.val.toList.length)

namespace Item5UnaryCofactorLabel

/-- Restore the original address with both residual-entry indices. -/
noncomputable def address {p : Item5RemainderSlot} (k : Item5UnaryCofactorLabel p) :
    Item5FieldRootAddress p.degree p.word :=
  ⟨.inl ⟨k.color, k.degree_eq⟩,
    ⟨fun _ => 0, k.channel, k.centers, fun _ _ => .regular, .inr (.inr k.cofactor)⟩⟩

/-- The selected positive word fixes the component, and arity one
forces every selected covariance mark to be a cofactor. -/
theorem exists_of_selected {D : KernelChart} {j : ℕ} {p : Item5RemainderSlot}
    (hp : p.word ≠ []) (F : LatticeWindow) (a : Item5FieldRootAddress p.degree p.word)
    (ha : a ∈ (Item5FieldRootAddress.window D j F p.positions).filter
      (fun i => decide (i.1.siblings = 0) = true))
    (hm : Item5PrimitivePrefix.WickMarkKind.ofSum a.2.2.2.2.2 ≠ .child) :
    ∃ k : Item5UnaryCofactorLabel p, k.address = a := by
  obtain ⟨hwindow, hself⟩ := Finset.mem_filter.mp ha
  rcases a with ⟨c, v⟩
  cases c with
  | inr d =>
    have hs : (Item5FieldColor.siblings (.inr d : Item5FieldColor p.degree)) = 0 :=
      of_decide_eq_true hself
    exact (Nat.succ_ne_zero d.1 hs).elim
  | inl d =>
    obtain ⟨d, hd⟩ := d
    change Item5CenteredAddress d.datum.family p.word at v
    let Z := F.internalAt (fun i : Fin d.datum.external => p.positions (Fin.cast hd i))
      d.datum.pairs
    have hv : v ∈ Item5CenteredAddress.window Z (Item5CenteredState.selection D j) :=
      (Finset.mem_sigma.mp hwindow).2
    have hregular (i : Fin 1) : v.2.2.2.1 i (Finset.mem_univ i) = .regular := by
      have hc := ((Item5CenteredAddress.mem_window Z _ v).mp hv).2 i
      rw [subword_fin_one] at hc
      simpa only [Item5CenteredState.selection, hp, and_false, ite_false, Finset.mem_singleton] using hc
    rcases v with ⟨owner, h, centers, comp, mark⟩
    have ho : owner = fun _ => (0 : Fin 1) :=
      funext fun i => @Subsingleton.elim (Fin 1) inferInstance (owner i) 0
    have hc : comp = fun _ _ => .regular := by
      funext i hi
      exact (Subsingleton.elim (Finset.mem_univ i) hi) ▸ hregular i
    cases mark with
    | inl i => exact (hm rfl).elim
    | inr k =>
      cases k with
      | inl i =>
        have hlen : h.1.val.toList.length = 0 :=
          (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
        have hi := i.isLt
        exact (Nat.not_lt_zero _ (hi.trans_le hlen.le)).elim
      | inr k =>
        refine ⟨⟨d, hd, h, centers, k⟩, ?_⟩
        simp only [address, ho, hc]
        rfl

end Item5UnaryCofactorLabel

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- A cofactor column stores the original child occurrence at the
relative, exterior-permuted probe, before reindexing its child request. -/
abbrev UnaryCofactorCutoffColumn (X Y : Item5PrimitivePrefix D) (j m : ℕ) :=
  Σ r : Item5RelativeSourceSlot m, Σ π : Equiv.Perm (Fin (r.atAnchor 0).degree),
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    Σ k : Item5UnaryCofactorLabel p,
      fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) p k.address

/-- Project a complete cofactor column to its original relative
occurrence, keeping the exterior permutation and the recursive index. -/
noncomputable def UnaryCofactorCutoffColumn.original
    {X Y : Item5PrimitivePrefix D} {j m : ℕ} (v : UnaryCofactorCutoffColumn X Y j m) :
    Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (r.atAnchor 0)).Ix :=
  ⟨v.1, ⟨v.2.1, ⟨v.2.2.1.address, v.2.2.2⟩⟩⟩

/-- Each original, possibly nonzero covariance row is read at its
canonical cofactor column. Coverage uses the original complete-label
gate, so discarded labels contribute zero at every restored anchor. -/
theorem sourceWickUnary_covariance_row_le_cutoff_fibre
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j true
    let row := item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j true m)
      F w κ b s t
    ∀ (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      (if X.sourceWickMarkKind Y j true (a.1.atAnchor 0) a.2 ≠ .child then row u a else 0) ≤
        ∑' v : {v : UnaryCofactorCutoffColumn X Y j m // v.original = a}, row u v.val.original := by
  intro A row u a
  rcases a with ⟨r, π, v⟩
  let p := ((r.atAnchor 0).exteriorProbe D π).slot
  let a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix := ⟨r, ⟨π, v⟩⟩
  let C := {v : UnaryCofactorCutoffColumn X Y j m // v.original = a}
  change (if Item5PrimitivePrefix.WickMarkKind.ofSum v.1.2.2.2.2.2 ≠ .child
    then row u a else 0) ≤ ∑' v : C, row u v.val.original
  split_ifs with hm
  · by_cases hv : v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
        (fun i => decide (i.1.siblings = 0) = true)
    · have hp : p.word ≠ [] := by
        have he := congrArg Item5RemainderSlot.word (r.exteriorProbe_atAnchor_zero_slot D π)
        change p.word = (r.atAnchor 0).word at he
        rw [he, r.atAnchor_zero]
        exact List.cons_ne_nil _ _
      obtain ⟨k, hk⟩ := Item5UnaryCofactorLabel.exists_of_selected hp (F.1.lattice j) v.1 hv hm
      let I := fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) p
      let i : I k.address := cast (congrArg I hk.symm) v.2
      let c : UnaryCofactorCutoffColumn X Y j m := ⟨r, π, k, i⟩
      have pack {B : Type} {J : B → Type} (v : Sigma J) (b : B) (h : b = v.1) :
          (⟨b, cast (congrArg J h.symm) v.2⟩ : Sigma J) = v := by
        subst b
        cases v
        rfl
      let atProbe (v : Sigma I) : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix :=
        ⟨r, ⟨π, v⟩⟩
      have hc : c.original = a := congrArg atProbe (pack v k.address hk)
      have hsum := ENNReal.le_tsum (f := fun v : C => row u v.val.original) ⟨c, hc⟩
      change row u c.original ≤ _ at hsum
      exact (congrArg (row u) hc).symm.trans_le hsum
    · have hr := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m true r u F w κ b s t π v
      have hz := X.sourceWickProbeMass_translate_eq_zero_of_not_mem Y F j true u p v hv w
        (r.weight κ b s t u)
      have hzero {a b c : ENNReal} (h : a = b * c) (hz : c = 0) : a = 0 := by
        rw [h, hz, mul_zero]
      have hzr : row u a = 0 := by with_reducible exact hzero hr hz
      exact hzr.trans_le zero_le
  · exact zero_le

/-- A uniform envelope on the original cofactor columns descends to the
whole fresh unary covariance subfamily on the common cutoff. -/
theorem sourceWickUnary_covariance_env_of_cutoff
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (C : ENNReal) :
    let A := X.sourceWickAddresses Y j true
    let row := item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j true m)
      F w κ b s t
    Env (fun u (v : UnaryCofactorCutoffColumn X Y j m) => row u v.original) C →
    Env (fun u (a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
      if X.sourceWickMarkKind Y j true (a.1.atAnchor 0) a.2 ≠ .child then row u a else 0) C := by
  intro A row h
  exact h.fiber UnaryCofactorCutoffColumn.original
    (X.sourceWickUnary_covariance_row_le_cutoff_fibre Y j m F w κ b s t)

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3

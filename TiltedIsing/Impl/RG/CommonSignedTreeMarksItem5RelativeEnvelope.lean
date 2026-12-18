-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Translation-uniform positive envelopes for the item 5 induction -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A single summable majorant on relative addresses, valid at every
absolute anchor. Activity zero is included through the same inequality. -/
def Env {P I : Type*} (row : P → I → ENNReal) (cap : ENNReal) : Prop :=
  ∃ B : I → ENNReal, (∀ u i, row u i ≤ B i) ∧ (∑' i, B i) ≤ cap

namespace Env

theorem of_le {P I : Type*} {row row' : P → I → ENNReal} {cap cap' : ENNReal}
    (h : Env row' cap') (hrow : ∀ u i, row u i ≤ row' u i) (hcap : cap' ≤ cap) :
    Env row cap := by
  obtain ⟨B, hB, hsum⟩ := h
  exact ⟨B, fun u i => (hrow u i).trans (hB u i), hsum.trans hcap⟩

theorem tsum_le {P I : Type*} {row : P → I → ENNReal} {cap : ENNReal}
    (h : Env row cap) (u : P) : (∑' i, row u i) ≤ cap := by
  obtain ⟨B, hB, hsum⟩ := h
  exact (ENNReal.tsum_le_tsum (hB u)).trans hsum

theorem eq_zero {P I : Type*} {row : P → I → ENNReal} (h : Env row 0) (u : P) (i : I) :
    row u i = 0 :=
  le_antisymm ((ENNReal.le_tsum i).trans (h.tsum_le u)) zero_le

/-- Transport by the absolute column weights. Each relative column may use
its own input anchor, which can also depend on the output anchor. -/
theorem transport {P I J : Type*} {row : P → I → ENNReal} {out : P → J → ENNReal}
    {cap K : ENNReal} (h : Env row cap) (w : I → J → ENNReal) (move : P → J → I → P)
    (hcol : ∀ i, (∑' j, w i j) ≤ K)
    (hout : ∀ u j, out u j ≤ ∑' i, w i j * row (move u j i) i) :
    Env out (K * cap) := by
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun j => ∑' i, w i j * B i, fun u j => (hout u j).trans ?_, ?_⟩
  · exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (hB _ _) _
  · rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    exact (ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hcol i) (B i)).trans
      (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hsum K))

/-- Sum an independently translated pair of child envelopes. The relative
placement of the line and both child addresses remain separate indices. -/
theorem split {P I J R : Type*} {left : P → I → ENNReal} {right : P → J → ENNReal}
    {out : P → R × I × J → ENNReal} {L H C : ENNReal}
    (hl : Env left L) (hr : Env right H) (line : R → ENNReal)
    (leftAnchor rightAnchor : P → R → I → J → P)
    (hline : (∑' r, line r) ≤ C)
    (hout : ∀ u r i j, out u (r, i, j) ≤
      line r * (left (leftAnchor u r i j) i * right (rightAnchor u r i j) j)) :
    Env out (C * (L * H)) := by
  obtain ⟨A, hA, hL⟩ := hl
  obtain ⟨B, hB, hH⟩ := hr
  refine ⟨fun p => line p.1 * (A p.2.1 * B p.2.2), ?_, ?_⟩
  · rintro u ⟨r, i, j⟩
    exact (hout u r i j).trans (mul_le_mul_right (mul_le_mul' (hA _ _) (hB _ _)) _)
  · calc
      _ = ∑' r, ∑' p : I × J, line r * (A p.1 * B p.2) :=
        ENNReal.tsum_prod (f := fun r (p : I × J) => line r * (A p.1 * B p.2))
      _ = (∑' r, line r) * ((∑' i, A i) * (∑' j, B j)) := by
        have hp : (∑' p : I × J, A p.1 * B p.2) = (∑' i, A i) * (∑' j, B j) := by
          rw [ENNReal.tsum_prod (f := fun i j => A i * B j)]
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        simp_rw [ENNReal.tsum_mul_left, hp, ENNReal.tsum_mul_right]
      _ ≤ _ := mul_le_mul' hline (mul_le_mul' hL hH)

theorem add {P I : Type*} {a b : P → I → ENNReal} {A B : ENNReal}
    (ha : Env a A) (hb : Env b B) : Env (fun u i => a u i + b u i) (A + B) := by
  obtain ⟨a', ham, has⟩ := ha
  obtain ⟨b', hbm, hbs⟩ := hb
  exact ⟨fun i => a' i + b' i, fun u i => add_le_add (ham u i) (hbm u i),
    ENNReal.tsum_add.trans_le (add_le_add has hbs)⟩

/-- A tag on either child draws its factor from that child. The
unchanged tagged sibling need only supply its own tagged activity. -/
theorem taggedSplit {P I J R : Type*}
    {left leftTag : P → I → ENNReal} {right rightTag : P → J → ENNReal}
    {out : P → R × I × J → ENNReal} {E Etag U Utag C q : ENNReal}
    (hl : Env left E) (hlt : Env leftTag (q * Etag))
    (hr : Env right U) (hrt : Env rightTag (q * Utag))
    (line : R → ENNReal) (leftAnchor rightAnchor : P → R → I → J → P)
    (hline : (∑' r, line r) ≤ C)
    (hout : ∀ u r i j, out u (r, i, j) ≤ line r *
      (leftTag (leftAnchor u r i j) i * right (rightAnchor u r i j) j +
        left (leftAnchor u r i j) i * rightTag (rightAnchor u r i j) j)) :
    Env out (q * (C * (Etag * U + E * Utag))) := by
  have hleft : Env (fun u (p : R × I × J) => line p.1 *
      (leftTag (leftAnchor u p.1 p.2.1 p.2.2) p.2.1 *
        right (rightAnchor u p.1 p.2.1 p.2.2) p.2.2)) (C * ((q * Etag) * U)) :=
    hlt.split hr line leftAnchor rightAnchor hline (fun _ _ _ _ => le_rfl)
  have hright : Env (fun u (p : R × I × J) => line p.1 *
      (left (leftAnchor u p.1 p.2.1 p.2.2) p.2.1 *
        rightTag (rightAnchor u p.1 p.2.1 p.2.2) p.2.2)) (C * (E * (q * Utag))) :=
    hl.split hrt line leftAnchor rightAnchor hline (fun _ _ _ _ => le_rfl)
  refine (hleft.add hright).of_le (fun u ⟨r, i, j⟩ => (hout u r i j).trans_eq (mul_add ..)) ?_
  have h₁ : C * ((q * Etag) * U) = q * (C * (Etag * U)) := by ac_rfl
  have h₂ : C * (E * (q * Utag)) = q * (C * (E * Utag)) := by ac_rfl
  rw [h₁, h₂, ← mul_add, ← mul_add]

/-- Forget part of a relative request by summing its fibre. -/
theorem fiber {P I J : Type*} {row : P → I → ENNReal} {out : P → J → ENNReal}
    {cap : ENNReal} (h : Env row cap) (f : I → J)
    (hout : ∀ u j, out u j ≤ ∑' i : { i // f i = j }, row u i.val) :
    Env out cap := by
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun j => ∑' i : { i // f i = j }, B i.val, fun u j =>
    (hout u j).trans (ENNReal.tsum_le_tsum fun i => hB u i.val), ?_⟩
  calc
    _ = ∑' p : Σ j, { i // f i = j }, B p.2.val := (ENNReal.tsum_sigma' _).symm
    _ = ∑' i, B i := (Equiv.sigmaFiberEquiv f).tsum_eq B
    _ ≤ _ := hsum

end Env

end TiltedIsing.Impl.RG.Packet3

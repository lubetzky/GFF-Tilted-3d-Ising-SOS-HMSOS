-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Spatial shell sums with multiple fixed source positions -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- At every nonpinned vertex, take an edge toward a nearest pin. Distance
to the set of pins decreases along every selected edge. -/
private theorem exists_parent_toward_pins {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (pins : Finset V) (hpins : pins.Nonempty) :
    ∃ rank : V → ℕ, ∀ u ∉ pins, ∃ v, G.Adj u v ∧ rank v < rank u := by
  classical
  let distances (u : V) := pins.image (G.dist u)
  have hne (u : V) : (distances u).Nonempty := hpins.image _
  let rank (u : V) := (distances u).min' (hne u)
  refine ⟨rank, ?_⟩
  intro u hu
  obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp ((distances u).min'_mem (hne u))
  obtain ⟨v, huv, hv⟩ := renormalizedAnchor_exists_parent G hc p u (ne_of_mem_of_not_mem hp hu).symm
  refine ⟨v, huv, lt_of_le_of_lt ?_ (hv.trans_eq hmin)⟩
  exact (distances v).min'_le _ (Finset.mem_image_of_mem _ hp)

set_option backward.isDefEq.respectTransparency false in
/-- Sum all unpinned child positions of a Wick tree with a fixed nonempty
set of pinned vertices. Exactly `pins.card - 1` lines use their pointwise
bounds. Every other line is summed in an independent displacement, with
its full input row weight. Thus if the pointwise and summed line bounds
differ by an area factor, each extra pin saves that factor. The result
works on the lattice or on the quotient, with arbitrary fixed positions
and displacement offsets included in `line` (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_pinnedTreeMass_le
    {V X : Type*} [Fintype V] [AddCommGroup X]
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty) (position : V → X)
    (head tail : G.edgeSet → V)
    (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → X → ℝ) (Linf L₁ : ℝ)
    (hLinf : 0 ≤ Linf)
    (hline : ∀ e d, 0 ≤ line e d)
    (hpoint : ∀ e d, line e d ≤ Linf)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, ∑' d, line e d ≤ L₁) :
    let Xpin := {x : V → X // ∀ v ∈ pins, x v = position v}
    let f (x : Xpin) := ∏ e, line e (x.val (head e) - x.val (tail e))
    Summable f ∧
      (∑' x, f x) ≤ Linf ^ (pins.card - 1) * L₁ ^ (Fintype.card V - pins.card) := by
  classical
  intro Xpin f
  obtain ⟨rank, hrank⟩ := exists_parent_toward_pins G hG.connected pins hpins
  let U := {v : V // v ∉ pins}
  let parent (u : U) := (hrank u.val u.property).choose
  have hp (u : U) : G.Adj u.val (parent u) ∧ rank (parent u) < rank u.val := (hrank u.val u.property).choose_spec
  let edge (u : U) : G.edgeSet :=
    ⟨s(u.val, parent u), (hp u).1⟩
  have hedge : Function.Injective edge := by
    intro u v he
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
    · exact Subtype.ext h.1
    · have hu := (hp u).2
      have hv := (hp v).2
      change u.val = parent v ∧ parent u = v.val at h
      rw [h.2] at hu
      rw [← h.1] at hv
      omega
  let coordinate (x : Xpin) (u : U) := x.val u.val - x.val (parent u)
  have hinj : Function.Injective coordinate := by
    intro x y hxy
    apply Subtype.ext
    funext v
    induction hv : rank v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hpin : v ∈ pins
      · exact (x.property v hpin).trans (y.property v hpin).symm
      · let u : U := ⟨v, hpin⟩
        have hl : rank (parent u) < k := (hp u).2.trans_eq hv
        have hs := congrFun hxy u
        change x.val v - x.val (parent u) = y.val v - y.val (parent u) at hs
        rw [ih _ hl (parent u) rfl] at hs
        exact sub_left_inj.mp hs
  let row (u : U) (d : X) :=
    if head (edge u) = u.val then line (edge u) d else line (edge u) (-d)
  have hrow (x : Xpin) (u : U) :
      row u (coordinate x u) = line (edge u) (x.val (head (edge u)) - x.val (tail (edge u))) := by
    rcases Sym2.eq_iff.mp (hends (edge u)) with h | h
    · change u.val = head (edge u) ∧ parent u = tail (edge u) at h
      simp only [row, ite_eq_left h.1.symm, coordinate]
      exact congrArg (line (edge u)) (congrArg₂ Sub.sub
        (congrArg x.val h.1) (congrArg x.val h.2))
    · change u.val = tail (edge u) ∧ parent u = head (edge u) at h
      have hne : head (edge u) ≠ u.val := fun he => (lt_irrefl (rank u.val))
        (by simpa only [h.2, he] using (hp u).2)
      simp only [row, ite_eq_right hne, coordinate, neg_sub]
      exact congrArg (line (edge u)) (congrArg₂ Sub.sub
        (congrArg x.val h.2) (congrArg x.val h.1))
  have hrow0 (u : U) (d : X) : 0 ≤ row u d := by
    unfold row
    split <;> apply hline
  have hrowSum (u : U) : Summable (row u) ∧ (∑' d, row u d) ≤ L₁ := by
    dsimp only [row]
    split
    · exact ⟨hsum _, hmass _⟩
    · exact ⟨(Equiv.neg X).summable_iff.mpr (hsum _),
        ((Equiv.neg X).tsum_eq (line (edge u))).le.trans (hmass _)⟩
  let product (d : U → X) := ∏ u, row u (d u)
  have hp0 (d : U → X) : 0 ≤ product d := Finset.prod_nonneg (fun u _ => hrow0 u (d u))
  have hs := jetKernelOneStep_fintype_product_rows row (fun _ => L₁) hrow0
    (fun u => (hrowSum u).1) (fun u => (hrowSum u).2)
  have hpush : Summable (fun x => product (coordinate x)) := hs.1.comp_injective hinj
  have hpushBound : (∑' x, product (coordinate x)) ≤ L₁ ^ Fintype.card U := by
    refine (tsum_comp_le_tsum_of_inj hs.1 hp0 hinj).trans ?_
    simpa only [product, Finset.prod_const, Finset.card_univ] using hs.2
  let used : Finset G.edgeSet := Finset.univ.image edge
  let extra := (Finset.univ : Finset G.edgeSet) \ used
  have hU : Fintype.card U = Fintype.card V - pins.card := by
    change Fintype.card {v : V // ¬ v ∈ pins} = _
    rw [Fintype.card_subtype_compl (· ∈ pins), Fintype.card_coe pins]
  have hused : used.card = Fintype.card U := by
    rw [Finset.card_image_of_injective _ hedge, Finset.card_univ]
  have hextra : extra.card = pins.card - 1 := by
    have hcard : Fintype.card G.edgeSet + 1 = Fintype.card V := by
      simpa only [SimpleGraph.edgeFinset_card] using hG.card_edgeFinset
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hused, hU]
    have hpos := hpins.card_pos
    have hle := pins.card_le_univ
    omega
  have hf0 (x : Xpin) : 0 ≤ f x := Finset.prod_nonneg (fun e _ => hline e _)
  have hf (x : Xpin) : f x ≤ Linf ^ (pins.card - 1) * product (coordinate x) := by
    have hsplit : f x =
        (∏ e ∈ extra, line e (x.val (head e) - x.val (tail e))) * product (coordinate x) := by
      have hsplit := Finset.prod_sdiff (f := fun e : G.edgeSet =>
        line e (x.val (head e) - x.val (tail e))) (Finset.subset_univ used)
      change (∏ e, line e (x.val (head e) - x.val (tail e))) = _
      rw [← hsplit]
      congr 1
      rw [Finset.prod_image hedge.injOn]
      exact Finset.prod_congr rfl (fun u _ => (hrow x u).symm)
    rw [hsplit]
    have hb : (∏ e ∈ extra, line e (x.val (head e) - x.val (tail e))) ≤
        Linf ^ (pins.card - 1) := by
      rw [← hextra, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun e _ => hline e _) (fun e _ => hpoint e _)
    exact mul_le_mul_of_nonneg_right hb (hp0 _)
  have hbound := hpush.mul_left (Linf ^ (pins.card - 1))
  have hfs := hbound.of_nonneg_of_le hf0 hf
  refine ⟨hfs, (hfs.tsum_le_tsum hf hbound).trans ?_⟩
  rw [tsum_mul_left, ← hU]
  exact mul_le_mul_of_nonneg_left hpushBound (pow_nonneg hLinf _)

/-- In scaled shell coordinates the same tree has one factor `s ^ 2`
for each additional pinned child. A normalized line has mass of order
`s⁻²` and pointwise mass of order one. Multiplying by the one-pin
integration measure makes the area gain explicit (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem hmsosSampledShell_pinnedTreeAreaGain
    {V X : Type*} [Fintype V] [AddCommGroup X]
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (hG : G.IsTree)
    (pins : Finset V) (hpins : pins.Nonempty) (position : V → X)
    (head tail : G.edgeSet → V) (hends : ∀ e, e.val = s(head e, tail e))
    (line : G.edgeSet → X → ℝ) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hline : ∀ e d, 0 ≤ line e d) (hpoint : ∀ e d, line e d ≤ C)
    (hsum : ∀ e, Summable (line e))
    (hmass : ∀ e, (s ^ 2) * (∑' d, line e d) ≤ C) :
    let Xpin := {x : V → X // ∀ v ∈ pins, x v = position v}
    let f (x : Xpin) := ∏ e, line e (x.val (head e) - x.val (tail e))
    Summable f ∧
      (s ^ 2) ^ (Fintype.card V - 1) * (∑' x, f x) ≤
        C ^ (Fintype.card V - 1) * (s ^ 2) ^ (pins.card - 1) := by
  classical
  intro Xpin f
  have harea : 0 < s ^ 2 := pow_pos hs _
  obtain ⟨hfs, hb⟩ := hmsosSampledShell_pinnedTreeMass_le G hG pins hpins position head tail
    hends line C (C / s ^ 2) hC hline hpoint hsum
    (fun e => (le_div_iff₀ harea).mpr (by rw [mul_comm]; exact hmass e))
  refine ⟨hfs, (mul_le_mul_of_nonneg_left hb (pow_nonneg harea.le _)).trans_eq ?_⟩
  let p := pins.card - 1
  let k := Fintype.card V - pins.card
  have hcount : Fintype.card V - 1 = p + k := by
    have hpos := hpins.card_pos
    have hle := pins.card_le_univ
    dsimp only [p, k]
    omega
  rw [hcount, pow_add, div_pow, pow_add]
  field_simp
  <;> ring

end TiltedIsing.Impl.Transfer

end

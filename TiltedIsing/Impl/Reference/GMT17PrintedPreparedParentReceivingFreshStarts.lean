-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryStarts
import Mathlib.Tactic

/-! # Physical starts at fresh vertices of a mixed branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem chartCellDisplacement_injective : Function.Injective chartCellDisplacement := by
  intro x y h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change x.1 + x.2 = y.1 + y.2 at hx
  change x.1 - x.2 = y.1 - y.2 at hy
  exact Prod.ext (by omega) (by omega)

private theorem anchor_tsum_update {I : Type} [DecidableEq I] (i : I)
    (F : (I → Position) → ℂ) (hF : Summable F)
    (hrow : ∀ x, (∑' p, F (Function.update x i p)) =
      2 * ∑' p, F (Function.update x i (chartCellDisplacement p))) :
    (∑' x, F x) = 2 * ∑' x, F (Function.update x i (chartCellDisplacement (x i))) := by
  let J := {j : I // j ≠ i} → Position
  let e := (Equiv.prodComm J Position).trans (Equiv.funSplitAt i Position).symm
  let P (x : J × Position) := F (e x)
  let T (x : I → Position) := Function.update x i (chartCellDisplacement (x i))
  let Q (x : J × Position) := F (T (e x))
  have hP : Summable P := hF.comp_injective e.injective
  have hT : Function.Injective T := by
    intro x y h
    funext k
    by_cases hk : k = i
    · subst k
      apply chartCellDisplacement_injective
      simpa only [T, Function.update_self] using congrFun h i
    · simpa only [T, Function.update_of_ne hk] using congrFun h k
  have hQ : Summable Q := hF.comp_injective (hT.comp e.injective)
  have he (x : J) (p : Position) : e (x, p) = Function.update (e (x, 0)) i p := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hk]
  have hq (x : J) (p : Position) :
      T (e (x, p)) = Function.update (e (x, 0)) i (chartCellDisplacement p) := by
    rw [he x p]
    simp [T, Function.update_idem]
  calc
    (∑' x, F x) = ∑' x : J × Position, P x := (e.tsum_eq F).symm
    _ = ∑' x : J, ∑' p : Position, P (x, p) := hP.tsum_prod' hP.prod_factor
    _ = ∑' x : J, 2 * ∑' p : Position, Q (x, p) := by
      apply tsum_congr
      intro x
      have hP' (t : Position) : P (x, t) = F (Function.update (e (x, 0)) i t) :=
        congrArg F (he x t)
      have hQ' (t : Position) : Q (x, t) = F (Function.update (e (x, 0)) i (chartCellDisplacement t)) :=
        congrArg F (hq x t)
      simpa only [hP', hQ'] using hrow (e (x, 0))
    _ = 2 * ∑' x : J × Position, Q x := by rw [tsum_mul_left, hQ.tsum_prod' hQ.prod_factor]
    _ = 2 * ∑' x, F (T x) := congrArg (2 * ·) (e.tsum_eq (fun x => F (T x)))

private theorem anchor_tsum_restrict {I : Type} [DecidableEq I] (s : Finset I)
    (F : (I → Position) → ℂ) (hF : Summable F)
    (hrow : ∀ i ∈ s, ∀ x, (∑' p, F (Function.update x i p)) =
      2 * ∑' p, F (Function.update x i (chartCellDisplacement p))) :
    (∑' x, F x) = (2 : ℂ) ^ s.card *
      ∑' x : I → Position, F (fun i => if i ∈ s then chartCellDisplacement (x i) else x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let E (x : I → Position) := fun k => if k ∈ s then chartCellDisplacement (x k) else x k
    let G := F ∘ E
    have hE : Function.Injective E := by
      intro x y h
      funext k
      by_cases hk : k ∈ s
      · apply chartCellDisplacement_injective
        simpa only [E, ite_eq_left hk] using congrFun h k
      · simpa only [E, ite_eq_right hk] using congrFun h k
    have hup (x : I → Position) (p : Position) :
        E (Function.update x i p) = Function.update (E x) i p := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [E, hi]
      · simp [E, Function.update_of_ne hk]
    have hG (x : I → Position) : (∑' p, G (Function.update x i p)) =
        2 * ∑' p, G (Function.update x i (chartCellDisplacement p)) := by
      simpa only [G, Function.comp_apply, hup] using hrow i (Finset.mem_insert_self i s) (E x)
    have hrestrict (x : I → Position) :
        E (Function.update x i (chartCellDisplacement (x i))) =
          fun k => if k ∈ insert i s then chartCellDisplacement (x k) else x k := by
      rw [hup]
      funext k
      by_cases hk : k = i
      · subst k
        simp
      · simp [E, Finset.mem_insert, hk, Function.update_of_ne hk]
    rw [ih (fun k hk => hrow k (Finset.mem_insert_of_mem hk))]
    change (2 : ℂ) ^ s.card * (∑' x, G x) = _
    rw [anchor_tsum_update i G (hF.comp_injective hE) hG]
    simp only [G, Function.comp_apply, hrestrict, Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]

/-- In a signed spatial row with any number of children, restrict
the fresh anchors to the checkerboard cell at a cost of two per
fresh vertex. Each fresh coordinate carries its incident fast
packets and its retained slow packets, of total degree at most four.
The other coordinates, including the inherited placements and
their packet factors, are held fixed in the coordinate identity. -/
theorem printedPreparedFreshStarts_tsum_eq_of_packetRows
    {I : Type} [DecidableEq I] {j : ℕ} (hj : 1 ≤ j)
    (fresh : Finset I) (F : (I → Position) → ℂ) (hF : Summable F)
    (hpackets : ∀ i ∈ fresh, ∀ x : I → Position, ∃ n : ℕ, n + 1 ≤ 4 ∧
      ∃ (q : Probe j (n + 1)) (x₀ : Fin (n + 1) → Position) (b : ℂ),
        ∀ p, F (Function.update x i p) =
          b * ∏ k, packetAt (q.packet k) (x₀ k + p)) :
    (∑' x, F x) = (2 : ℂ) ^ fresh.card *
      ∑' x : I → Position, F (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  apply anchor_tsum_restrict fresh F hF
  intro i hi x
  obtain ⟨n, hn, q, x₀, b, hp⟩ := hpackets i hi x
  simp_rw [hp]
  rw [tsum_mul_left, tsum_mul_left,
    printedPrepared_packet_anchors_eq_two_even_of_le_four hj hn q x₀]
  ring

/-- One packet incident to the anchors of a fixed ordered branch.
A slow packet has no target. A fast packet is oriented from the
source to its target and carries the two sites' relative offset. -/
structure PrintedBranchAnchorPacket (I : Type) (j : ℕ) where
  source : I
  target : Option I
  offset : Position
  packet : Packet j

/-- Evaluate the displacement in the original physical coordinates. -/
@[expose] noncomputable def PrintedBranchAnchorPacket.value
    {I : Type} {j : ℕ} (p : PrintedBranchAnchorPacket I j) (x : I → Position) : ℂ :=
  packetAt p.packet (p.offset + x p.source - (p.target.map x).getD 0)

/-- Moving one anchor affects each slow packet there and each fast
packet between that anchor and another vertex. A same-vertex entry
depends only on its displacement. -/
@[expose] def PrintedBranchAnchorPacket.incident {I : Type} {j : ℕ} [DecidableEq I]
    (p : PrintedBranchAnchorPacket I j) (i : I) : Prop :=
  if p.source = i then p.target ≠ some i else p.target = some i

instance PrintedBranchAnchorPacket.instDecidableIncident {I : Type} {j : ℕ} [DecidableEq I]
    (p : PrintedBranchAnchorPacket I j) (i : I) : Decidable (p.incident i) := by
  by_cases hs : p.source = i
  · exact decidable_of_iff (p.target ≠ some i) (by simp [PrintedBranchAnchorPacket.incident, hs])
  · exact decidable_of_iff (p.target = some i) (by simp [PrintedBranchAnchorPacket.incident, hs])

private theorem anchorPacket_value_constant {I : Type} {j : ℕ} [DecidableEq I]
    (p : PrintedBranchAnchorPacket I j) (i : I) (h : ¬ p.incident i) (x : I → Position)
    (t : Position) : p.value (Function.update x i t) = p.value x := by
  rcases p with ⟨source, target, offset, packet⟩
  cases target with
  | none =>
    have hs : source ≠ i := by
      simpa [PrintedBranchAnchorPacket.incident] using h
    simp [PrintedBranchAnchorPacket.value, Function.update_of_ne hs]
  | some target =>
    by_cases hs : source = i
    · subst source
      have ht : target = i := by
        simpa [PrintedBranchAnchorPacket.incident] using h
      subst target
      simp [PrintedBranchAnchorPacket.value]
    · have ht : target ≠ i := by
        simpa [PrintedBranchAnchorPacket.incident, hs] using h
      simp [PrintedBranchAnchorPacket.value, Function.update_of_ne hs, Function.update_of_ne ht]

private theorem anchorPacket_value_incident {I : Type} {j : ℕ} [DecidableEq I] (hj : 1 ≤ j)
    (p : PrintedBranchAnchorPacket I j) (i : I) (h : p.incident i) (x : I → Position) :
    ∃ (q : Packet j) (x₀ : Position), ∀ t : Position,
      p.value (Function.update x i t) = packetAt q (x₀ + t) := by
  rcases p with ⟨source, target, offset, packet⟩
  by_cases hs : source = i
  · subst source
    cases target with
    | none =>
      exact ⟨packet, offset, fun t => by simp [PrintedBranchAnchorPacket.value]⟩
    | some target =>
      have ht : target ≠ i := by
        simpa [PrintedBranchAnchorPacket.incident] using h
      refine ⟨packet, offset - x target, fun t => ?_⟩
      simp only [PrintedBranchAnchorPacket.value, Function.update_self, Option.map_some,
        Option.getD_some, Function.update_of_ne ht]
      congr 1
      abel
  · have ht : target = some i := by
      simpa [PrintedBranchAnchorPacket.incident, hs] using h
    subst target
    refine ⟨reflectedPacket hj packet, -(offset + x source), fun t => ?_⟩
    simp only [PrintedBranchAnchorPacket.value, Function.update_of_ne hs, Option.map_some,
      Option.getD_some, Function.update_self, reflectedPacket_at]
    congr 1
    abel

/-- For a fixed signed branch row, replace the physical starts at
precisely its fresh vertices. Offsets, fast line directions, and all
inherited anchor coordinates are retained. The incidence count is
local to each fresh vertex, so there is no bound on the arity or on
the number of incoming fields of an inherited child. -/
theorem printedPreparedFreshStarts_tsum_packetProduct {I L : Type} [DecidableEq I] [Fintype L]
    {j : ℕ} (hj : 1 ≤ j) (fresh : Finset I) (p : L → PrintedBranchAnchorPacket I j)
    (A : (I → Position) → ℂ)
    (hA : ∀ i ∈ fresh, ∀ x t, A (Function.update x i t) = A x)
    (hcount : ∀ i ∈ fresh,
      let s := Finset.univ.filter (fun l => (p l).incident i)
      0 < s.card ∧ s.card ≤ 4)
    (hF : Summable (fun x => A x * ∏ l, (p l).value x)) :
    (∑' x, A x * ∏ l, (p l).value x) =
      (2 : ℂ) ^ fresh.card * ∑' x : I → Position,
        let y := fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i
        A y * ∏ l, (p l).value y := by
  classical
  apply printedPreparedFreshStarts_tsum_eq_of_packetRows hj fresh _ hF
  intro i hi x
  let S : Finset L := Finset.univ.filter fun l => (p l).incident i
  obtain ⟨hpos, hle⟩ := hcount i hi
  change 0 < S.card at hpos
  change S.card ≤ 4 at hle
  let n := S.card - 1
  have hcard : Fintype.card ↑S = n + 1 := by
    rw [Fintype.card_coe]
    omega
  have hn : n + 1 ≤ 4 := by omega
  let E : Fin (n + 1) ≃ ↑S := (Fintype.equivFinOfCardEq hcard).symm
  have hp (l : ↑S) : (p l.val).incident i :=
    (Finset.mem_filter.mp l.property).2
  choose q o hq using fun l : ↑S => anchorPacket_value_incident hj (p l.val) i (hp l) x
  let Q : Probe j (n + 1) := ⟨fun _ => 0, q ∘ E⟩
  let B := A x * ∏ l ∈ Finset.univ.filter (fun l => ¬ (p l).incident i), (p l).value x
  refine ⟨n, hn, Q, o ∘ E, B, fun t => ?_⟩
  let y := Function.update x i t
  have hsplit : (∏ l ∈ S, (p l).value y) *
      (∏ l ∈ Finset.univ.filter (fun l => ¬ (p l).incident i), (p l).value y) =
        ∏ l, (p l).value y :=
    Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (fun l => (p l).incident i) _
  have hconst :
      (∏ l ∈ Finset.univ.filter (fun l => ¬ (p l).incident i), (p l).value y) =
        ∏ l ∈ Finset.univ.filter (fun l => ¬ (p l).incident i), (p l).value x := by
    apply Finset.prod_congr rfl
    intro l hl
    exact anchorPacket_value_constant (p l) i (Finset.mem_filter.mp hl).2 x t
  have hactive : (∏ l ∈ S, (p l).value y) = ∏ k, packetAt (Q.packet k) (o (E k) + t) := by
    rw [← Finset.prod_coe_sort]
    exact (E.prod_comp (fun l : ↑S => (p l.val).value y)).symm.trans
      (Finset.prod_congr rfl (fun k _ => hq (E k) t))
  change A y * (∏ l, (p l).value y) = _
  rw [← hsplit, hconst, hactive, hA i hi x t]
  simp only [B, Function.comp_apply]
  ac_rfl

end TiltedIsing.Impl.Reference.GMT17Printed

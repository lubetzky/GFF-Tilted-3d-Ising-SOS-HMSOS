-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBoundaryLayer
public import TiltedIsing.Impl.Lozenge.SparseEntropy

/-!
# Lifts of the two-orientation quotient graph

The cycle-length argument of the proof of Lemma 3.9 [`lem:periodic-unions`], uses the
existing honeycomb and its physical diagonal quotient. A cycle avoiding one
orientation cannot close in the plane; its lifted displacement is a nonzero
period, and its length bounds the Euclidean length of that period.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph

/-- Delete one orientation before taking the honeycomb translation quotient
(the proof of Lemma 3.9 [`lem:periodic-unions`]). This retains the existing quotient triangle carrier. -/
def quotientWithoutOrientation (L : AddSubgroup HexCoord) (o : Fin 3) :
    SimpleGraph (QuotientHexVertex L) where
  Adj v w := ∃ i : Fin 3, i ≠ o ∧ w = quotientNeighbor L v i
  symm := ⟨by
    rintro v w ⟨i, hi, rfl⟩
    exact ⟨i, hi, (quotientNeighbor_involutive L i v).symm⟩⟩
  loopless := ⟨by
    rintro v ⟨i, _, h⟩
    exact (quotientHoneycomb L).loopless.1 v ⟨i, h⟩⟩

/-- Each retained indexed neighbour is an edge of the planar two-orientation
graph, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem lozengeNeighbor_withoutOrientation (v : HexVertex) {i o : Fin 3}
    (hi : i ≠ o) : (honeycombWithoutOrientation o).Adj v (lozengeNeighbor v i) := by
  rcases v with ⟨p, b⟩
  cases b
  · refine ⟨(honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩, ?_⟩
    change edgeOrientation (whiteVertex p) (blackVertex (honeycombWhiteNeighborCoord p i)) ≠ o
    simpa only [edgeOrientation_whiteNeighbor] using hi
  · refine ⟨(honeycomb_adj_black_iff p _).mpr ⟨i, rfl⟩, ?_⟩
    change edgeOrientation (blackVertex p) (whiteVertex (honeycombNeighborCoord p i)) ≠ o
    simpa only [edgeOrientation_blackNeighbor] using hi

/-- A quotient walk has a planar lift from every chosen representative.
The projected vertex and edge lists agree exactly, so simple cycles and trails
can be detected without choosing a fundamental-domain cut (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientWithoutOrientation_walk_lift (L : AddSubgroup HexCoord) (o : Fin 3)
    {a b : QuotientHexVertex L} (p : (quotientWithoutOrientation L o).Walk a b)
    (v : HexVertex) (hv : quotientHex L v = a) :
    ∃ (w : HexVertex) (q : (honeycombWithoutOrientation o).Walk v w),
      quotientHex L w = b ∧ q.length = p.length ∧
      q.support.map (quotientHex L) = p.support ∧
      q.edges.map (Sym2.map (quotientHex L)) = p.edges := by
  induction p generalizing v with
  | nil => exact ⟨v, .nil, hv, rfl, by simp [hv], rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨i, hi, hb⟩ := hab
    have hu : quotientHex L (lozengeNeighbor v i) = b := by
      rw [← quotientNeighbor_mk, hv, hb]
    obtain ⟨w, q, hw, hlen, hs, he⟩ := ih (lozengeNeighbor v i) hu
    refine ⟨w, .cons (lozengeNeighbor_withoutOrientation v hi) q, hw, ?_, ?_, ?_⟩
    · change q.length + 1 = p.length + 1
      rw [hlen]
    · change quotientHex L v :: q.support.map (quotientHex L) = a :: p.support
      rw [hv, hs]
    · change s(quotientHex L v, quotientHex L (lozengeNeighbor v i)) ::
        q.edges.map (Sym2.map (quotientHex L)) = s(a,b) :: p.edges
      rw [hv, hu, he]

/-- A simple cycle in the two-orientation quotient always has nonzero lifted
period displacement. This is the noncontractibility assertion used in the proof of Lemma 3.9 [`lem:periodic-unions`], expressed directly in the covering graph. -/
theorem quotientWithoutOrientation_cycle_lift_ne (L : AddSubgroup HexCoord) (o : Fin 3)
    {a : QuotientHexVertex L} (p : (quotientWithoutOrientation L o).Walk a a)
    (hp : p.IsCycle) (v : HexVertex) (hv : quotientHex L v = a)
    {w : HexVertex} (q : (honeycombWithoutOrientation o).Walk v w)
    (hlen : q.length = p.length)
    (hs : q.support.map (quotientHex L) = p.support)
    (he : q.edges.map (Sym2.map (quotientHex L)) = p.edges) : w ≠ v := by
  intro h
  subst w
  have htrail : q.IsTrail := ⟨List.Nodup.of_map _ (by rw [he]; exact hp.isTrail.edges_nodup)⟩
  have htail : q.support.tail.Nodup := by
    apply List.Nodup.of_map (f := quotientHex L)
    rw [List.map_tail, hs]
    exact hp.support_nodup
  have hne : q ≠ .nil := by
    intro hq
    have hz : p.length = 0 := by simpa [hq] using hlen.symm
    exact hp.ne_nil ((Walk.length_eq_zero_iff.mp hz).eq_nil)
  exact honeycombWithoutOrientation_isAcyclic o q ⟨⟨htrail, hne⟩, htail⟩

/-- Each honeycomb step changes its integer anchor by coordinate ℓ¹ length
at most one. This controls Euclidean displacement of lifted cycles, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem honeycomb_adj_anchor_length {v w : HexVertex} (h : honeycomb.Adj v w) :
    |v.1.1 - w.1.1| + |v.1.2 - w.1.2| ≤ (1 : ℤ) := by
  rcases v with ⟨p, b⟩
  cases b
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_white_iff p w).mp h
    fin_cases i <;> simp [honeycombWhiteNeighborCoord, blackVertex] <;> omega
  · obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p w).mp h
    fin_cases i <;> simp [honeycombNeighborCoord, whiteVertex] <;> omega

/-- The coordinate displacement of a lifted honeycomb walk is bounded by its
number of edges (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem honeycomb_walk_anchor_length {v w : HexVertex} (p : honeycomb.Walk v w) :
    |v.1.1 - w.1.1| + |v.1.2 - w.1.2| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have hstep := honeycomb_adj_anchor_length h
    have hx := abs_sub_le u.1.1 v.1.1 w.1.1
    have hy := abs_sub_le u.1.2 v.1.2 w.1.2
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- The actual shortest diagonal period is a lower bound for each nonzero
period, directly from the systole definition. -/
theorem flatTorusSystole_le_period (n Θ₁ Θ₂ : ℕ+) {d : HexCoord}
    (hd : d ∈ diagonalLattice n Θ₁ Θ₂) (hne : d ≠ 0) :
    flatTorusSystole n Θ₁ Θ₂ ≤ periodDistance true (realHex d) 0 := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, _, _, rfl⟩
    exact Real.sqrt_nonneg _
  · exact ⟨d, hd, hne, rfl⟩

/-- Positive physical periods give a positive systole in the triangular
metric, the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
theorem flatTorusSystole_pos (n Θ₁ Θ₂ : ℕ+) : 0 < flatTorusSystole n Θ₁ Θ₂ := by
  have hn : (0 : ℝ) < (n : ℕ) / 3 := by have := n.pos; positivity
  apply hn.trans_le
  apply le_csInf
  · refine ⟨periodDistance true (realHex (diagonalPeriods n Θ₁ Θ₂ (1,0))) 0, ?_⟩
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (1,0), ⟨(1,0), rfl⟩, ?_, rfl⟩
    have hn := n.pos
    have ht := Θ₁.pos
    intro hz
    have hx := congrArg Prod.fst hz
    simp [diagonalPeriods_apply] at hx
    omega
  · rintro r ⟨d, hd, hne, rfl⟩
    have hl := diagonalLattice_shortest n Θ₁ Θ₂ d hd hne
    have hlR : (n : ℕ) ≤ coordinateLength (realHex d) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast hl
    have hm := (periodDistance_comparison true (realHex d) 0).1
    simp only [sub_zero] at hm
    linarith

/-- Every two-orientation simple cycle on the physical diagonal torus has at
least `λ` edges, where `λ` is the actual shortest Euclidean period. No
contractibility or lift-injectivity premise is imposed (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem quotientWithoutOrientation_cycle_length (n Θ₁ Θ₂ : ℕ+) (o : Fin 3)
    {a : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : (quotientWithoutOrientation (diagonalLattice n Θ₁ Θ₂) o).Walk a a)
    (hp : p.IsCycle) : flatTorusSystole n Θ₁ Θ₂ ≤ (p.length : ℝ) := by
  obtain ⟨v, hv⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) a
  obtain ⟨w, q, hw, hlen, hs, he⟩ :=
    quotientWithoutOrientation_walk_lift (diagonalLattice n Θ₁ Θ₂) o p v hv
  have hne := quotientWithoutOrientation_cycle_lift_ne _ o p hp v hv q hlen hs he
  have hperiod := (quotientHex_eq_iff _ w v).mp (hw.trans hv.symm)
  have hdne : w.1 - v.1 ≠ 0 := by
    intro hz
    exact hne (Prod.ext (sub_eq_zero.mp hz) hperiod.2)
  have hl := honeycomb_walk_anchor_length (q.mapLe (show honeycombWithoutOrientation o ≤ honeycomb from fun _ _ h => h.1))
  simp only [Walk.length_map] at hl
  have hlR : coordinateLength (realHex (w.1-v.1)) ≤ (p.length : ℝ) := by
    have heq : |w.1.1-v.1.1| + |w.1.2-v.1.2| =
        |v.1.1-w.1.1| + |v.1.2-w.1.2| := by rw [abs_sub_comm w.1.1, abs_sub_comm w.1.2]
    rw [← heq, hlen] at hl
    dsimp [coordinateLength, realHex]
    exact_mod_cast hl
  have hdist : periodDistance true (realHex (w.1-v.1)) 0 ≤
      coordinateLength (realHex (w.1-v.1)) := by
    simpa using (periodDistance_comparison true (realHex (w.1-v.1)) 0).2
  exact (flatTorusSystole_le_period n Θ₁ Θ₂ hperiod.1 hdne).trans
    (hdist.trans hlR)

end TiltedIsing.Impl.Lozenge

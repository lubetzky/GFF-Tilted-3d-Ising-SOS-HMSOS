-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetPacking
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.Connected.Basic

/-!
# Connected cell covers and flat diameter

The connected-cell argument in the proof of Proposition 3.10 [`prop:periodic-witness`].
A finite closed cover of a connected region has connected intersection graph.
This gives the metric diameter estimate without assuming graph connectedness.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set Metric SimpleGraph

/-- Intersection graph of a family of closed cells, retaining every boundary
contact (the proof of Lemma 3.9 [`lem:periodic-unions`]; the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def closedCellGraph {X ι : Type*} (F : ι → Set X) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (F i ∩ F j).Nonempty
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm, by simpa only [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

/-- A finite closed cover of a nonempty connected region has a connected
intersection graph, provided every recorded cell meets the region. This is
the topological input in the proof of Proposition 3.10 [`prop:periodic-witness`], not a graph premise. -/
theorem closedCellGraph_connected {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (W : Set X) (hW : IsConnected W) (hcover : W ⊆ ⋃ i, F i)
    (hmeet : ∀ i, (W ∩ F i).Nonempty) : (closedCellGraph F).Connected := by
  classical
  let G := closedCellGraph F
  have hne : Nonempty ι := by
    obtain ⟨x, hx⟩ := hW.nonempty
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcover hx)
    exact ⟨i⟩
  refine { preconnected := ?_, nonempty := hne }
  intro i j
  by_contra hij
  let A : Set ι := {k | G.Reachable i k}
  let U : Set X := ⋃ k ∈ A, F k
  let V : Set X := ⋃ k ∈ Aᶜ, F k
  have hU : IsClosed U := (Set.toFinite A).isClosed_biUnion (fun k _ => hF k)
  have hV : IsClosed V := (Set.toFinite Aᶜ).isClosed_biUnion (fun k _ => hF k)
  have hi : i ∈ A := SimpleGraph.Reachable.refl i
  have hj : j ∈ Aᶜ := hij
  have hsplit : W ⊆ U ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover hx)
    by_cases h : k ∈ A
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, h, hk⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, h, hk⟩)
  have hWU : (W ∩ U).Nonempty := by
    obtain ⟨x, hxW, hxi⟩ := hmeet i
    exact ⟨x, hxW, Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩⟩
  have hWV : (W ∩ V).Nonempty := by
    obtain ⟨x, hxW, hxj⟩ := hmeet j
    exact ⟨x, hxW, Set.mem_iUnion₂.mpr ⟨j, hj, hxj⟩⟩
  obtain ⟨x, _, hxU, hxV⟩ :=
    isPreconnected_closed_iff.mp hW.isPreconnected U V hU hV hsplit hWU hWV
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxU
  obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxV
  have hab : a ≠ b := by intro h; subst b; exact hb ha
  have hedge : G.Adj a b := ⟨hab, ⟨x, hxa, hxb⟩⟩
  exact hb (ha.trans hedge.reachable)

/-- The existing change of quotient chart is continuous. This permits using
the topology and flat metric in the same connectedness argument. -/
theorem continuous_orthonormalTorusEquiv (n Θ₁ Θ₂ : ℕ+) :
    Continuous (orthonormalTorusEquiv n Θ₁ Θ₂) := by
  rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
  change Continuous (fun x : DiagonalPoint =>
    (QuotientAddGroup.mk (diagonalEuclideanEquiv x) :
      GeometryPlane ⧸ orthonormalPeriodLattice n Θ₁ Θ₂))
  exact continuous_quotient_mk'.comp diagonalEuclideanEquiv.continuous

/-- Closedness of the actual metric Voronoi cells on the quotient. -/
theorem FlatTorusNet.isClosed_cell {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (c : FlatDiagonalTorus n Θ₁ Θ₂) :
    IsClosed (N.cell c) := by
  let e := orthonormalTorusEquiv n Θ₁ Θ₂
  have he := continuous_orthonormalTorusEquiv n Θ₁ Θ₂
  have h : N.cell c = ⋂ d ∈ N.centers, {x | dist (e x) (e c) ≤ dist (e x) (e d)} := by
    ext x
    simp only [FlatTorusNet.cell, Set.mem_ofPred_eq, Set.mem_iInter, flatTorusDist, e]
  rw [h]
  exact isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_le (he.dist continuous_const) (he.dist continuous_const)

/-- Every net cell meeting the region is recorded. This includes cells that
touch the region only on their boundary (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
noncomputable def FlatTorusNet.occupiedCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact N.centers.filter fun c => (W ∩ N.cell c).Nonempty

/-- The occupied cells of a connected region form a connected animal. -/
theorem FlatTorusNet.occupiedCells_connected {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (W : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hW : IsConnected W) :
    (closedCellGraph (fun c : N.occupiedCells W => N.cell c.val)).Connected := by
  classical
  apply closedCellGraph_connected (fun c : N.occupiedCells W => N.cell c.val)
    (fun c => N.isClosed_cell c.val) W hW
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := N.exists_mem_cell x
    apply Set.mem_iUnion.mpr
    exact ⟨⟨c, Finset.mem_filter.mpr ⟨hc, x, hx, hxc⟩⟩, hxc⟩
  · intro c
    exact (Finset.mem_filter.mp c.property).2

/-- Endpoint distance along a cell walk is at most twice the scale times its
length (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem FlatTorusNet.cellWalk_dist_le {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    {c d : P} (w : (closedCellGraph (fun c : P => N.cell c.val)).Walk c d) :
    flatTorusDist n Θ₁ Θ₂ c.val d.val ≤ 2 * l * w.length := by
  induction w with
  | nil => simp [flatTorusDist]
  | @cons c b d h w ih =>
    have hcb := N.centers_dist_of_cells_meet h.2
    have htri := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ c.val)
      (orthonormalTorusEquiv n Θ₁ Θ₂ b.val) (orthonormalTorusEquiv n Θ₁ Θ₂ d.val)
    change flatTorusDist n Θ₁ Θ₂ c.val d.val ≤
      flatTorusDist n Θ₁ Θ₂ c.val b.val + flatTorusDist n Θ₁ Θ₂ b.val d.val at htri
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The torus diameter of a connected region is bounded by twice the scale
times its occupied-cell count. The cell graph connectedness is proved above,
not included among the hypotheses. This is the metric step of the proof of Proposition 3.10 [`prop:periodic-witness`]. -/
theorem FlatTorusNet.pair_dist_le_occupiedCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 ≤ l)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (hW : IsConnected W)
    {x y : FlatDiagonalTorus n Θ₁ Θ₂} (hx : x ∈ W) (hy : y ∈ W) :
    flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * l * (N.occupiedCells W).card := by
  classical
  let P := N.occupiedCells W
  obtain ⟨c, hc, hxc⟩ := N.exists_mem_cell x
  obtain ⟨d, hd, hyd⟩ := N.exists_mem_cell y
  have hcP : c ∈ P := Finset.mem_filter.mpr ⟨hc, x, hx, hxc⟩
  have hdP : d ∈ P := Finset.mem_filter.mpr ⟨hd, y, hy, hyd⟩
  obtain ⟨w, hw⟩ := (N.occupiedCells_connected W hW).exists_isPath ⟨c, hcP⟩ ⟨d, hdP⟩
  have hlen : w.length + 1 ≤ P.card := by
    have hlt := hw.length_lt
    have hlt' : w.length < P.card := by simpa only [Fintype.card_coe] using hlt
    omega
  have hcd := N.cellWalk_dist_le P w
  have hxc' : flatTorusDist n Θ₁ Θ₂ x c ≤ l := N.cell_subset_closedBall c hxc
  have hyd' : flatTorusDist n Θ₁ Θ₂ y d ≤ l := N.cell_subset_closedBall d hyd
  have ht₁ := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ x)
    (orthonormalTorusEquiv n Θ₁ Θ₂ c) (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  have ht₂ := dist_triangle (orthonormalTorusEquiv n Θ₁ Θ₂ c)
    (orthonormalTorusEquiv n Θ₁ Θ₂ d) (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  have hlen' : (w.length : ℝ) + 1 ≤ P.card := by exact_mod_cast hlen
  have hmul := mul_le_mul_of_nonneg_left hlen' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl)
  have hsym := dist_comm (orthonormalTorusEquiv n Θ₁ Θ₂ d) (orthonormalTorusEquiv n Θ₁ Θ₂ y)
  change flatTorusDist n Θ₁ Θ₂ x y ≤
    flatTorusDist n Θ₁ Θ₂ x c + flatTorusDist n Θ₁ Θ₂ c y at ht₁
  change flatTorusDist n Θ₁ Θ₂ c y ≤
    flatTorusDist n Θ₁ Θ₂ c d + flatTorusDist n Θ₁ Θ₂ d y at ht₂
  change flatTorusDist n Θ₁ Θ₂ d y = flatTorusDist n Θ₁ Θ₂ y d at hsym
  change flatTorusDist n Θ₁ Θ₂ c d ≤ 2 * l * w.length at hcd
  change flatTorusDist n Θ₁ Θ₂ x y ≤ 2 * l * P.card
  nlinarith

end TiltedIsing.Impl.Lozenge

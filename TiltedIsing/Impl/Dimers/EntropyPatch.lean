-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Kasteleyn
public import TiltedIsing.Impl.Dimers.ExternalAdapters
import Mathlib.Tactic

/-!
# Boundary deletion for entropy patches

The square consists of both colors in each of its fundamental cells. Removing precisely
those vertices whose sampled mate is outside the square gives the region of
the proof of Lemma 5.3 [`lem:entropy-patch`]. No geometric or phase premise is imposed on the sample.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- The three indexed neighbors of a plane vertex are distinct. -/
theorem entropyNeighbor_injective (v : HexVertex) : Function.Injective (lozengeNeighbor v) := by
  intro i j hij
  rcases v with ⟨⟨x,y⟩, c⟩
  cases c <;> fin_cases i <;> fin_cases j <;>
    simp_all [lozengeNeighbor, honeycombNeighborCoord, honeycombWhiteNeighborCoord,
      blackVertex, whiteVertex] <;> omega

/-- The `L × L` fundamental cells of the proof of Lemma 5.3 [`lem:entropy-patch`], based at the origin. -/
@[expose] def entropyCells (L : ℕ) : Finset HexCoord :=
  (Finset.Ico 0 (L : ℤ)).product (Finset.Ico 0 (L : ℤ))

/-- Both honeycomb vertices in every fundamental cell of the entropy square. -/
@[expose] def entropySquare (L : ℕ) : Finset HexVertex :=
  (entropyCells L).product Finset.univ

/-- Delete the inside endpoints of all sampled boundary-crossing edges (the proof of Lemma 5.3 [`lem:entropy-patch`]).
The remaining set is defined for every complete plane matching, including frozen ones. -/
@[expose] noncomputable def entropyInterior (L : ℕ) (T : PlaneHoneycombMatching) : Finset HexVertex :=
  (entropySquare L).filter fun v => T.mate v ∈ entropySquare L

/-- The recorded crossing edges, oriented from their endpoint inside the square.
This records incoming as well as outgoing edges relative to the black color. -/
@[expose] noncomputable def entropyCrossings (L : ℕ) (T : PlaneHoneycombMatching) :
    Finset (HexVertex × HexVertex) :=
  ((entropySquare L).filter fun v => T.mate v ∉ entropySquare L).image
    fun v => (v, T.mate v)

@[simp] theorem mem_entropyInterior (L : ℕ) (T : PlaneHoneycombMatching) (v : HexVertex) :
    v ∈ entropyInterior L T ↔ v ∈ entropySquare L ∧ T.mate v ∈ entropySquare L := by
  classical
  simp [entropyInterior]

/-- The sampled matching closes on the remaining vertices, supplying the complete exterior
required by the relative-sign theorem. -/
theorem entropyInterior_closed (L : ℕ) (T : PlaneHoneycombMatching) :
    ∀ v ∈ entropyInterior L T, T.mate v ∈ entropyInterior L T := by
  intro v hv
  rw [mem_entropyInterior] at hv ⊢
  exact ⟨hv.2, by rw [T.involutive v]; exact hv.1⟩

/-- Boundary data determine the deleted set, independently of the unrecorded matching. -/
theorem entropyInterior_eq_of_crossings_eq (L : ℕ) (T U : PlaneHoneycombMatching)
    (h : entropyCrossings L T = entropyCrossings L U) :
    entropyInterior L T = entropyInterior L U := by
  classical
  have hdel (V : PlaneHoneycombMatching) (v : HexVertex) :
      (∃ w, (v, w) ∈ entropyCrossings L V) ↔
        v ∈ entropySquare L ∧ V.mate v ∉ entropySquare L := by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hw
      have huv : u = v := congrArg Prod.fst he
      subst u
      exact Finset.mem_filter.mp hu
    · intro hv
      exact ⟨V.mate v, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr hv, rfl⟩⟩
  ext v
  have hh : (v ∈ entropySquare L ∧ T.mate v ∉ entropySquare L) ↔
      (v ∈ entropySquare L ∧ U.mate v ∉ entropySquare L) := by
    rw [← hdel T, ← hdel U, h]
  simp only [mem_entropyInterior]
  tauto

/-- The interior orientation data together with the crossing edges recover the sampled
matching-edge datum at every black vertex of the square (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem entropySquare_data_determined (L : ℕ) (T U : PlaneHoneycombMatching)
    (hη : entropyCrossings L T = entropyCrossings L U)
    (hM : ∀ v ∈ entropyInterior L T, T.val v = U.val v) :
    ∀ v ∈ entropySquare L, T.val v = U.val v := by
  classical
  intro v hv
  by_cases hi : T.mate v ∈ entropySquare L
  · exact hM v ((mem_entropyInterior L T v).mpr ⟨hv, hi⟩)
  · have he : (v, T.mate v) ∈ entropyCrossings L T := by
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hi⟩, rfl⟩
    rw [hη] at he
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp he
    have hwv : w = v := congrArg Prod.fst hw
    subst w
    have hm : U.mate v = T.mate v := congrArg Prod.snd hw
    have hadj := T.adjacent v
    have hneigh := U.adjacent v
    change lozengeNeighbor v (U.val v) = lozengeNeighbor v (T.val v) at hm
    exact (entropyNeighbor_injective v hm).symm

/-- The sampled mate always has the opposite color. -/
theorem entropyMate_color (T : PlaneHoneycombMatching) (v : HexVertex) :
    (T.mate v).2 = !v.2 := by
  rcases v with ⟨p,c⟩
  cases c <;> simp [PeriodicHoneycombMatching.mate, lozengeNeighbor,
    blackVertex, whiteVertex]

noncomputable instance entropyInteriorColorFintype (L : ℕ) (T : PlaneHoneycombMatching)
    (c : Bool) : Fintype {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = c} := by
  classical
  exact Fintype.ofFinset ((entropyInterior L T).filter fun v => v.2 = c) (fun v => Finset.mem_filter)

/-- Pairing by the sample is a bijection between the black and white remaining vertices. -/
@[expose] noncomputable def entropyInteriorColorEquiv (L : ℕ) (T : PlaneHoneycombMatching) :
    {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} ≃
      {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} where
  toFun v := ⟨T.mate v.1, entropyInterior_closed L T v.1 v.2.1,
    by rw [entropyMate_color, v.2.2]; rfl⟩
  invFun v := ⟨T.mate v.1, entropyInterior_closed L T v.1 v.2.1,
    by rw [entropyMate_color, v.2.2]; rfl⟩
  left_inv v := Subtype.ext (T.involutive v.1)
  right_inv v := Subtype.ext (T.involutive v.1)

/-- Number of black vertices left after boundary deletion. -/
@[expose] noncomputable def entropyInteriorSize (L : ℕ) (T : PlaneHoneycombMatching) : ℕ :=
  Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true}

/-- Canonical equal-size enumerations, constructed from the sampled matching rather than
assumed as extra input. Balance is a consequence of the internal perfect matching. -/
@[expose] noncomputable def entropyInteriorEnumeration (L : ℕ) (T : PlaneHoneycombMatching) :
    HoneycombRegionEnumeration (entropyInterior L T) (entropyInteriorSize L T) where
  black := (Fintype.equivFin _).symm
  white := (Fintype.equivFin _).symm.trans (entropyInteriorColorEquiv L T)

/-- The remaining set is balanced, as asserted in the proof of Lemma 5.3 [`lem:entropy-patch`]. -/
theorem entropyInterior_balanced (L : ℕ) (T : PlaneHoneycombMatching) :
    Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} =
      Fintype.card {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} :=
  Fintype.card_congr (entropyInteriorColorEquiv L T)

/-- The positive weighted partition function on an enumerated finite region. -/
@[expose] noncomputable def entropyRegionPartition {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (K : Fin n × Fin n → ℝ) : ℝ :=
  ∑ M : BipartitePerfectMatching E.graph, ∏ b, K (b, M.1 b)

/-- Restricted honeycomb signing and the determinant identity for the actual boundary-deleted
region (the proof of Lemma 5.3 [`lem:entropy-patch`]). The first conjunct is constant phase of all matching terms;
no sign or no-holes assumption is made about the region. -/
theorem entropyPatch_determinant_phase_of_enumeration (L : ℕ) (T : PlaneHoneycombMatching)
    {n : ℕ} (E : HoneycombRegionEnumeration (entropyInterior L T) n)
    (K : Fin n × Fin n → ℝ) (hK : ∀ e ∈ E.graph.edges, 0 < K e) :
    (∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
      CommonBipartiteKasteleynPhase E.graph (fun e => (K e : ℂ)) θ) ∧
    ‖(bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det‖ =
      entropyRegionPartition E K := by
  classical
  have hs := honeycombRegion_constantSign_of_planeExtension E T (entropyInterior_closed L T)
  obtain ⟨θ, hθ, hp⟩ := exists_commonBipartiteKasteleynPhase_of_constantSign K hK hs
  refine ⟨⟨θ, hθ, hp⟩, ?_⟩
  have hsum : (∑ M : BipartitePerfectMatching E.graph,
      bipartiteMatchingMagnitude (fun e => (K e : ℂ)) M) =
      (entropyRegionPartition E K : ℂ) := by
    simp only [entropyRegionPartition, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    rw [bipartiteMatchingMagnitude_of_nonneg K (fun e he => (hK e he).le)]
    simp
  have hn : 0 ≤ entropyRegionPartition E K :=
    Finset.sum_nonneg fun M _ => Finset.prod_nonneg fun b _ => (hK _ (M.2 b)).le
  rw [bipartiteFreeDeterminant_of_commonPhase _ θ hp, hsum, norm_mul,
    Complex.norm_of_nonneg hn]
  rcases hθ with rfl | rfl <;> simp

/-- Source honeycomb edge weights on the canonically enumerated selected region. -/
@[expose] noncomputable def entropyInteriorKernel (L : ℕ) (T : PlaneHoneycombMatching)
    (w : TiltedIsing.Impl.RG.LiquidHoneycombWeights) :
    Fin (entropyInteriorSize L T) × Fin (entropyInteriorSize L T) → ℝ :=
  fun e => planeEdgeWeight w ((entropyInteriorEnumeration L T).black e.1).1.1
    ((entropyInteriorEnumeration L T).white e.2).1.1

/-- Node `lem:entropy-patch#determinant-phase` (the proof of Lemma 5.3 [`lem:entropy-patch`]).
The restricted signing has one common phase, and the determinant magnitude is exactly
the positive partition function. The region and its balance are constructed from the sample. -/
theorem entropyPatch_determinant_phase (L : ℕ) (T : PlaneHoneycombMatching)
    (w : TiltedIsing.Impl.RG.LiquidHoneycombWeights) :
    (∃ θ : ℂ, (θ = 1 ∨ θ = -1) ∧
      CommonBipartiteKasteleynPhase (entropyInteriorEnumeration L T).graph
        (fun e => (entropyInteriorKernel L T w e : ℂ)) θ) ∧
    ‖(bipartiteSourceKernel (entropyInteriorEnumeration L T).graph
        (fun e => (entropyInteriorKernel L T w e : ℂ)) 0).det‖ =
      entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w) := by
  apply entropyPatch_determinant_phase_of_enumeration
  intro e he
  let E := entropyInteriorEnumeration L T
  have hadj := (E.mem_graph_edges e.1 e.2).mp he
  have hblack : (E.black e.1).1 = blackVertex (E.black e.1).1.1 :=
    Prod.ext rfl (E.black e.1).2.2
  rw [hblack] at hadj
  obtain ⟨i, hi⟩ := (honeycomb_adj_black_iff _ _).mp hadj
  change 0 < planeEdgeWeight w (E.black e.1).1.1 (E.white e.2).1.1
  rw [congrArg (fun v : HexVertex => v.1) hi]
  change 0 < planeEdgeWeight w (E.black e.1).1.1
    (honeycombNeighborCoord (E.black e.1).1.1 i)
  rw [planeEdgeWeight_neighbor]
  fin_cases i <;> simp [w.a_pos, w.b_pos, w.c_pos]

end TiltedIsing.Impl.Dimers

end

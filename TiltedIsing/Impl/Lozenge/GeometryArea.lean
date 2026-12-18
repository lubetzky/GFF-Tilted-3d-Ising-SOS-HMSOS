-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryStackClasses

/-!
# Uniform area comparisons

The proof of Proposition 3.6 [`prop:stack-witness`] compares geometric area and tile counts.
All regions and the diagonal chart are the existing honeycomb carriers.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set MeasureTheory

/-- Area ratios are unchanged by the diagonal chart (§2 [`sec:tetris`]).
Haar uniqueness suffices here, without choosing a second normalization of area. -/
theorem diagonalArea_image_ratio :
    ∃ k : NNReal, 0 < k ∧ ∀ S : Set DiagonalPoint,
      volume (diagonalEuclidean '' S) = (k : ENNReal) * volume S := by
  let μ : Measure DiagonalPoint := volume.map diagonalEuclideanEquiv.symm
  refine ⟨Measure.addHaarScalarFactor μ volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume, ?_⟩
  intro S
  have hm := Measure.isAddLeftInvariant_eq_smul μ volume
  have he : μ S = volume (diagonalEuclidean '' S) := by
    change (volume.map diagonalEuclideanEquiv.symm) S = _
    change (volume.map diagonalEuclideanEquiv.symm.toHomeomorph.toMeasurableEquiv) S = _
    rw [MeasurableEquiv.map_apply]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨diagonalEuclideanEquiv.symm x, hx, diagonalEuclideanEquiv.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change diagonalEuclideanEquiv.symm (diagonalEuclideanEquiv y) ∈ S
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hy
  rw [← he]
  exact congrArg (fun ν : Measure DiagonalPoint => ν S) hm

/-- A rectangle strictly inside each black triangle, §2 [`sec:tetris`].
Its fixed positive area will convert tile counts into area bounds. -/
def blackInset (p : HexCoord) : Set DiagonalPoint :=
  Icc ((p.1 : ℝ) + 1 / 2) ((p.1 : ℝ) + 3 / 4) ×ˢ
    Icc ((p.2 : ℝ) + 1 / 4) ((p.2 : ℝ) + 1 / 2)

/-- The inset is contained in its actual elementary triangle. -/
theorem blackInset_subset (p : HexCoord) : blackInset p ⊆ triangleRegion (blackVertex p) := by
  rintro x ⟨hx, hy⟩
  apply (mem_triangleRegion_iff _ _).mpr
  simp only [blackVertex, Prod.fst, Prod.snd, ↓reduceIte]
  exact ⟨by linarith [hx.1], by linarith [hx.2],
    by linarith [hy.1], by linarith [hy.2], by linarith [hx.1, hy.2]⟩

/-- The inset has area `1/16` in lattice coordinates. -/
theorem volume_blackInset (p : HexCoord) : volume (blackInset p) = ENNReal.ofReal (1 / 16) := by
  unfold blackInset
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [show (p.1 : ℝ) + 3 / 4 - (p.1 + 1 / 2) = 1 / 4 by ring,
    show (p.2 : ℝ) + 1 / 2 - (p.2 + 1 / 4) = 1 / 4 by ring]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  norm_num

/-- Distinct black insets are disjoint; boundaries are separated as well. -/
theorem blackInset_disjoint {p q : HexCoord} (hpq : p ≠ q) :
    Disjoint (blackInset p) (blackInset q) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, hy⟩ ⟨hx', hy'⟩
  have h₁ : p.1 = q.1 := by
    have : |(p.1 : ℝ) - q.1| < 1 := abs_lt.mpr ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩
    have : |p.1 - q.1| < (1 : ℤ) := by exact_mod_cast this
    have := abs_lt.mp this
    omega
  have h₂ : p.2 = q.2 := by
    have : |(p.2 : ℝ) - q.2| < 1 := abs_lt.mpr ⟨by linarith [hy.2, hy'.1], by linarith [hy.1, hy'.2]⟩
    have : |p.2 - q.2| < (1 : ℤ) := by exact_mod_cast this
    have := abs_lt.mp this
    omega
  exact hpq (Prod.ext h₁ h₂)

/-- A matching has at most one tile at a given black anchor. -/
theorem tileBlackAnchor_injOn (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) : Set.InjOn tileBlackAnchor φ := by
  intro e he f hf ha
  have hi (g : HexVertex × HexVertex) (hg : g ∈ φ) :
      blackVertex (tileBlackAnchor g) = g.1 ∨ blackVertex (tileBlackAnchor g) = g.2 := by
    rcases honeycomb_edge_canonical (hφ.1 g hg) with h | h <;>
      rw [h] <;> simp [tileBlackAnchor, blackVertex, whiteVertex]
  obtain ⟨g, hg, hu⟩ := hφ.2 (blackVertex (tileBlackAnchor e))
  exact (hu e ⟨he, hi e he⟩).trans (hu f ⟨hf, ha ▸ hi f hf⟩).symm

/-- Every tile contains the inset of its black triangle. -/
theorem blackInset_subset_lozenge {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) : blackInset (tileBlackAnchor e) ⊆ lozengeRegion e := by
  have h := blackInset_subset (tileBlackAnchor e)
  rcases honeycomb_edge_canonical he with he | he <;>
    rw [he] at h ⊢ <;>
    simp only [tileBlackAnchor, blackVertex, whiteVertex, Prod.fst, Prod.snd, ↓reduceIte] at h
  · exact h.trans subset_union_left
  · exact h.trans subset_union_right

/-- A uniform lower area bound for actual matching subpatterns, §3.1.2 [`sec:fattening`]. -/
theorem card_le_volume_coveredRegion (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (T : Finset (HexVertex × HexVertex))
    (hT : (T : Set _) ⊆ φ) :
    ENNReal.ofReal (1 / 16) * T.card ≤ volume (coveredRegion (T : Set _)) := by
  classical
  have hd : (T : Set _).PairwiseDisjoint (fun e => blackInset (tileBlackAnchor e)) := by
    intro e he f hf hef
    exact blackInset_disjoint (fun h => hef (tileBlackAnchor_injOn φ hφ (hT he) (hT hf) h))
  calc
    _ = ∑ e ∈ T, volume (blackInset (tileBlackAnchor e)) := by
      simp [volume_blackInset, mul_comm]
    _ = volume (⋃ e ∈ T, blackInset (tileBlackAnchor e)) :=
      (measure_biUnion_finset hd (fun e _ => measurableSet_Icc.prod measurableSet_Icc)).symm
    _ ≤ volume (coveredRegion (T : Set _)) := by
      apply measure_mono
      rintro x hx
      obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨e, he, blackInset_subset_lozenge (hφ.1 e (hT he)) hx⟩

/-- A triangle fits inside one unit lattice square. -/
theorem volume_triangleRegion_le_one (v : HexVertex) : volume (triangleRegion v) ≤ 1 := by
  apply (measure_mono (triangleRegion_subset_square v)).trans
  rw [Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp [latticePoint]

/-- A tile has coordinate area at most two, §3.1.2 [`sec:fattening`]. -/
theorem volume_lozengeRegion_le_two (e : HexVertex × HexVertex) : volume (lozengeRegion e) ≤ 2 := by
  exact (measure_union_le _ _).trans (by
    have h₁ := volume_triangleRegion_le_one e.1
    have h₂ := volume_triangleRegion_le_one e.2
    calc
      _ ≤ 1 + 1 := add_le_add h₁ h₂
      _ = 2 := by norm_num)

/-- Upper area bound for any finite pattern, §3.1.2 [`sec:fattening`]. -/
theorem volume_coveredRegion_le_two (T : Finset (HexVertex × HexVertex)) :
    volume (coveredRegion (T : Set _)) ≤ 2 * T.card := by
  calc
    _ ≤ ∑ e ∈ T, volume (lozengeRegion e) := measure_biUnion_finset_le T _
    _ ≤ ∑ _e ∈ T, (2 : ENNReal) := Finset.sum_le_sum (fun e _ => volume_lozengeRegion_le_two e)
    _ = _ := by simp [mul_comm]

/-- Small tile remainders have proportionally small covered area, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem coveredRegion_remainder_area (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (W E : Finset (HexVertex × HexVertex))
    (hW : (W : Set _) ⊆ φ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : (E.card : ℝ) ≤ δ * W.card) :
    volume (coveredRegion (E : Set _)) ≤ ENNReal.ofReal (32 * δ) *
      volume (coveredRegion (W : Set _)) := by
  have hcount : (E.card : ENNReal) ≤ ENNReal.ofReal δ * W.card := by
    simpa [ENNReal.ofReal_mul hδ] using ENNReal.ofReal_le_ofReal hE
  have hw := card_le_volume_coveredRegion φ hφ W hW
  calc
    _ ≤ (2 : ENNReal) * E.card := volume_coveredRegion_le_two E
    _ ≤ (2 : ENNReal) * (ENNReal.ofReal δ * W.card) := mul_le_mul' le_rfl hcount
    _ = ENNReal.ofReal (32 * δ) * (ENNReal.ofReal (1 / 16) * W.card) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
      have hc : ENNReal.ofReal 32 * ENNReal.ofReal (1 / 16) = 2 := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
      calc
        _ = (ENNReal.ofReal 32 * ENNReal.ofReal (1 / 16)) *
            (ENNReal.ofReal δ * W.card) := by rw [hc]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul' le_rfl hw

end TiltedIsing.Impl.Lozenge

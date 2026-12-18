-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Impl.Lozenge.GeometryPaths

/-!
# Flat lengths in the periodic HMSOS setting

The two metrics here are the ordinary Euclidean metric on sorting coordinates
and the orthogonal-projection metric on diagonal coordinates. Source: §3.1.3 [`sec:periodic-hmsos`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Flat covering-plane distance, using the diagonal chart precisely when the
first argument is `true`. The cross term is the triangular metric. -/
noncomputable def periodDistance (diagonal : Bool) (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt (if diagonal then triangularDistanceSq p q
    else (p.1-q.1)^2 + (p.2-q.2)^2)

/-- Both flat metrics are uniformly comparable to coordinate ℓ¹ length. -/
theorem periodDistance_comparison (d : Bool) (p q : ℝ × ℝ) :
    coordinateLength (p-q) / 3 ≤ periodDistance d p q ∧
      periodDistance d p q ≤ coordinateLength (p-q) := by
  let x := p.1-q.1
  let y := p.2-q.2
  have hx := sq_abs x
  have hy := sq_abs y
  have hab := neg_abs_le (x*y)
  rw [abs_mul] at hab
  have hnon : (0 : ℝ) ≤ if d then (2/3)*(x^2-x*y+y^2) else x^2+y^2 := by
    cases d <;> dsimp
    · positivity
    · nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
  have hs := Real.sq_sqrt hnon
  have hd := Real.sqrt_nonneg (if d then (2/3)*(x^2-x*y+y^2) else x^2+y^2)
  change (|x|+|y|)/3 ≤ Real.sqrt (if d then (2/3)*(x^2-x*y+y^2) else x^2+y^2) ∧
    Real.sqrt (if d then (2/3)*(x^2-x*y+y^2) else x^2+y^2) ≤ |x|+|y|
  change (Real.sqrt (if d then (2/3)*(x^2-x*y+y^2) else x^2+y^2))^2 = _ at hs
  cases d <;> dsimp at hs hd ⊢ <;>
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg (|x|-|y|),
      abs_nonneg x, abs_nonneg y]

/-- Compact slopes give the actual flat shortest-vector estimates for both
lattices. The positive constant is chosen before every period parameter. -/
theorem periodicHmsos_shortest (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ v : HexCoord, v ≠ 0 →
        (v ∈ transverseLattice n Θ₁ Θ₂ → c*(n : ℕ) ≤ periodDistance false (realHex v) 0) ∧
        (v ∈ diagonalLattice n Θ₁ Θ₂ → c*(n : ℕ) ≤ periodDistance true (realHex v) 0) := by
  obtain ⟨c, hc, h⟩ := compactSlopes_shortest_coordinate K hK
  refine ⟨c/3, by positivity, ?_⟩
  intro n Θ₁ Θ₂ hs v hne
  have hlo := h n Θ₁ Θ₂ hs v hne
  have ht := (periodDistance_comparison false (realHex v) 0).1
  have hd := (periodDistance_comparison true (realHex v) 0).1
  simp only [sub_zero] at ht hd
  constructor
  · intro hv; linarith [hlo.1 hv]
  · intro hv; linarith [hlo.2 hv]

/-- Compact slopes give fundamental parallelogram diameter at most `C n` in
the corresponding flat metrics, §3.1.3 [`sec:periodic-hmsos`]. -/
theorem periodicHmsos_diameter (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ u v : ℝ × ℝ,
        (u ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1, 0))
            (transversePeriods n Θ₁ Θ₂ (0, 1)) →
          v ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1, 0))
            (transversePeriods n Θ₁ Θ₂ (0, 1)) → periodDistance false u v ≤ C*(n : ℕ)) ∧
        (u ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1, 0))
            (diagonalPeriods n Θ₁ Θ₂ (0, 1)) →
          v ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1, 0))
            (diagonalPeriods n Θ₁ Θ₂ (0, 1)) → periodDistance true u v ≤ C*(n : ℕ)) := by
  obtain ⟨C, hC, h⟩ := compactSlopes_diameter_coordinate K hK
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ hs u v
  exact ⟨fun hu hv => (periodDistance_comparison false u v).2.trans ((h n Θ₁ Θ₂ hs u v).1 hu hv),
    fun hu hv => (periodDistance_comparison true u v).2.trans ((h n Θ₁ Θ₂ hs u v).2 hu hv)⟩

/-- A radius-five coordinate neighborhood of the square or triangular cover. -/
def radiusFiveNeighborhood (center : HexCoord) : Set HexCoord :=
  {p | |p.1-center.1| ≤ 5 ∧ |p.2-center.2| ≤ 5}

/-- Coordinate separation makes every radius-five neighborhood inject into a
translation quotient, independently of the choice of its center. -/
theorem radiusFive_injective_of_separation (L : AddSubgroup HexCoord)
    (hL : ∀ v ∈ L, v ≠ 0 → (20 : ℝ) < coordinateLength (realHex v))
    (center : HexCoord) :
    Set.InjOn (QuotientAddGroup.mk : HexCoord → HexCoord ⧸ L)
      (radiusFiveNeighborhood center) := by
  intro v hv w hw he
  have hm : v-w ∈ L := QuotientAddGroup.eq_iff_sub_mem.mp he
  by_contra hne
  have h := hL (v-w) hm (sub_ne_zero.mpr hne)
  have h₁ := abs_sub_le v.1 center.1 w.1
  have h₂ := abs_sub_le v.2 center.2 w.2
  rw [abs_sub_comm center.1 w.1] at h₁
  rw [abs_sub_comm center.2 w.2] at h₂
  have hv' : |v.1-center.1| ≤ 5 ∧ |v.2-center.2| ≤ 5 := hv
  have hw' : |w.1-center.1| ≤ 5 ∧ |w.2-center.2| ≤ 5 := hw
  have hbound : |v.1-w.1| + |v.2-w.2| ≤ (20 : ℤ) := by omega
  have hbound' : coordinateLength (realHex (v-w)) ≤ (20 : ℝ) := by
    dsimp [coordinateLength, realHex]
    exact_mod_cast hbound
  linarith

/-- The compact-slope local embedding regime of §3.1.3 [`sec:periodic-hmsos`].
The threshold is chosen from `K` before the period parameters. -/
theorem periodicHmsos_localEmbedding (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ center : HexCoord,
        Set.InjOn (QuotientAddGroup.mk : HexCoord → TransverseTorus n Θ₁ Θ₂)
          (radiusFiveNeighborhood center) ∧
        Set.InjOn (QuotientAddGroup.mk : HexCoord → DiagonalTorus n Θ₁ Θ₂)
          (radiusFiveNeighborhood center) := by
  obtain ⟨c, hc, hshort⟩ := compactSlopes_shortest_coordinate K hK
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (20/c)
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hs center
  have hn' : (n₀ : ℝ) ≤ (n : ℕ) := by exact_mod_cast hn
  have hsep : (20 : ℝ) < c * (n : ℕ) := by
    have h := (div_lt_iff₀ hc).mp hn₀
    nlinarith
  exact ⟨radiusFive_injective_of_separation _ (fun v hv hne =>
      hsep.trans_le ((hshort n Θ₁ Θ₂ hs v hne).1 hv)) center,
    radiusFive_injective_of_separation _ (fun v hv hne =>
      hsep.trans_le ((hshort n Θ₁ Θ₂ hs v hne).2 hv)) center⟩

/-- The geometric and height conclusions of the periodic setting, §3.1.3 [`sec:periodic-hmsos`]. The lattice and quotient types in these fields are the definitions
in `TorusLattice`, identified there with the frozen physical lattice. -/
structure PeriodicHmsosGeometry (n Θ₁ Θ₂ : ℕ+) (c C : ℝ) : Prop where
  shortest : ∀ v : HexCoord, v ≠ 0 →
    (v ∈ transverseLattice n Θ₁ Θ₂ → c*(n : ℕ) ≤ periodDistance false (realHex v) 0) ∧
    (v ∈ diagonalLattice n Θ₁ Θ₂ → c*(n : ℕ) ≤ periodDistance true (realHex v) 0)
  diameter : ∀ u v : ℝ × ℝ,
    (u ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1,0))
        (transversePeriods n Θ₁ Θ₂ (0,1)) →
      v ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1,0))
        (transversePeriods n Θ₁ Θ₂ (0,1)) → periodDistance false u v ≤ C*(n : ℕ)) ∧
    (u ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1,0))
        (diagonalPeriods n Θ₁ Θ₂ (0,1)) →
      v ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1,0))
        (diagonalPeriods n Θ₁ Θ₂ (0,1)) → periodDistance true u v ≤ C*(n : ℕ))
  localEmbedding : ∀ center : HexCoord,
    Set.InjOn (QuotientAddGroup.mk : HexCoord → TransverseTorus n Θ₁ Θ₂)
      (radiusFiveNeighborhood center) ∧
    Set.InjOn (QuotientAddGroup.mk : HexCoord → DiagonalTorus n Θ₁ Θ₂)
      (radiusFiveNeighborhood center)
  heightPeriods : ∀ φ : ℤ × ℤ × ℤ → Bool, IsPhysicalPeriodic n Θ₁ Θ₂ φ →
    Tetris.HasFiberEnds 0 φ → ∀ v : HexCoord,
      sortingHeight φ (v+(0,((Θ₁ : ℕ) : ℤ))) = sortingHeight φ v - (n : ℕ) ∧
      sortingHeight φ (v+(-((n : ℕ) : ℤ),((Θ₂ : ℕ) : ℤ))) = sortingHeight φ v
  heightGraph : ∀ φ : ℤ × ℤ × ℤ → Bool, Tetris.HasFiberEnds 0 φ →
    Tetris.AntitoneIn 0 φ → ∀ (v : HexCoord) (z : ℤ),
      φ (z,v.1,v.2) = decide (z < sortingHeight φ v)

/-- §3.1.3 [`sec:periodic-hmsos`]: for fixed compact positive
slopes, both flat period lattices have uniform linear separation and diameter,
and the radius-five definitions and first-coordinate reference height descend
with the stated period offsets. Constants and threshold depend only on `K`. -/
theorem periodicHmsosSetting (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c C : ℝ, ∃ n₀ : ℕ, 0 < c ∧ 0 < C ∧
      ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ)/(n : ℕ), ((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
        PeriodicHmsosGeometry n Θ₁ Θ₂ c C := by
  obtain ⟨c, hc, hshort⟩ := periodicHmsos_shortest K hK
  obtain ⟨C, hC, hdiam⟩ := periodicHmsos_diameter K hK
  obtain ⟨n₀, hembed⟩ := periodicHmsos_localEmbedding K hK
  refine ⟨c, C, max n₀ 3, hc, hC, ?_⟩
  intro n Θ₁ Θ₂ hn hs
  exact ⟨hshort n Θ₁ Θ₂ hs, hdiam n Θ₁ Θ₂ hs,
    hembed n Θ₁ Θ₂ (le_trans (le_max_left _ _) hn) hs,
    fun φ hp he v => sortingHeight_periods_of_periodic n Θ₁ Θ₂ φ hp he v,
    fun φ he hm v z => sortingHeight_graph φ he hm v z⟩

end TiltedIsing.Impl.Lozenge

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import Mathlib.Tactic

/-! # Stability of signed Taylor ordering on refining grids

A group of legs can share a vertex. Distinct vertices are ordered by
their first coordinate off a null set. Within a vertex the remaining
labels fix the order independently of the mesh.
-/

public section

open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

/-- Chirality and derivative order within a common color and point. -/
@[expose] def taylorTrimLegTieRank {N : ℕ} (a : TaylorTrimLeg N) : ℕ :=
  9 * (taylorChiralityRank a.site.1.2).val +
    ((finProdFinEquiv : TaylorJetOrder ≃ Fin 9) a.order).val

/-- For equal colors and equal points, strict label order suffices. -/
theorem taylorTrimLegLexRank_lt_of_tieRank {N : ℕ} (a b : TaylorTrimLeg N)
    (hc : a.plus = b.plus) (hp : a.point = b.point)
    (h : taylorTrimLegTieRank a < taylorTrimLegTieRank b) :
    taylorTrimLegLexRank a < taylorTrimLegLexRank b := by
  unfold taylorTrimLegLexRank
  rw [hc]
  apply Nat.add_lt_add_left
  change (finProdFinEquiv a.order).val + 9 *
    ((taylorChiralityRank a.site.1.2).val + 2 * (finProdFinEquiv a.point).val) <
    (finProdFinEquiv b.order).val + 9 *
    ((taylorChiralityRank b.site.1.2).val + 2 * (finProdFinEquiv b.point).val)
  rw [hp]
  unfold taylorTrimLegTieRank at h
  omega

/-- Color precedes every other label in the spatial ordering. -/
theorem taylorTrimLegLexRank_lt_of_color {N : ℕ} (a b : TaylorTrimLeg N)
    (ha : a.plus = false) (hb : b.plus = true) :
    taylorTrimLegLexRank a < taylorTrimLegLexRank b := by
  simp only [taylorTrimLegLexRank, ha, hb, Bool.false_eq_true, ite_false, ite_true, zero_add]
  exact (taylorJetSiteRank N a.site).isLt.trans_le (Nat.le_add_right _ _)

/-- Strict first-coordinate comparisons on a centered grid agree
with comparisons of its natural grid indices. -/
theorem centredPoint_fst_lt_iff {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (a b : Fin N × Fin N) :
    (centredPoint L N a).1 < (centredPoint L N b).1 ↔ a.1 < b.1 := by
  have hh : 0 < L / (N : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  change L / (N : ℝ) * ((a.1.val : ℝ) - ((N/2 : ℕ) : ℝ)) <
    L / (N : ℝ) * ((b.1.val : ℝ) - ((N/2 : ℕ) : ℝ)) ↔ _
  rw [mul_lt_mul_iff_of_pos_left hh, sub_lt_sub_iff_right]
  exact Nat.cast_lt

/-- Ordering of two legs at distinct limiting first coordinates
eventually agrees with the spatial ordering on the growing grids. -/
theorem eventually_taylorTrimLegLexRank_lt_of_tendsto {N : ℝ → ℕ}
    (a b : ∀ L : ℝ, TaylorTrimLeg (N L))
    (hN : ∀ᶠ L in atTop, 0 < N L)
    (hc : ∀ᶠ L in atTop, (a L).plus = (b L).plus)
    {x y : ℝ}
    (ha : Tendsto (fun L => (centredPoint L (N L) (a L).point).1) atTop (𝓝 x))
    (hb : Tendsto (fun L => (centredPoint L (N L) (b L).point).1) atTop (𝓝 y))
    (hxy : x < y) :
    ∀ᶠ L in atTop, taylorTrimLegLexRank (a L) < taylorTrimLegLexRank (b L) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hN, hc, ha.eventually_lt hb hxy] with L hL hNL hcolor hpos
  exact taylorTrimLegLexRank_lt_of_fst_lt _ _ hcolor
    ((centredPoint_fst_lt_iff hL hNL _ _).mp hpos)

/-- Once the strict comparisons of a finite order hold eventually,
the grid sorting permutation is eventually the fixed one. In
particular the exterior sign stabilizes with the permutation. -/
theorem eventually_tuple_sort_eq_of_strict {α β : Type*} [LinearOrder α]
    {r : ℕ} {l : Filter β} (rank : β → Fin r → α) (σ : Equiv.Perm (Fin r))
    (h : ∀ i j, i < j → ∀ᶠ b in l, rank b (σ i) < rank b (σ j)) :
    ∀ᶠ b in l, Tuple.sort (rank b) = σ := by
  have he : ∀ᶠ b in l, ∀ i j, i < j → rank b (σ i) < rank b (σ j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => by
      by_cases hij : i < j
      · exact (h i j hij).mono fun _ hb _ => hb
      · exact Eventually.of_forall fun _ hb => (hij hb).elim
  filter_upwards [he] with b hb
  have hm : StrictMono (rank b ∘ σ) := fun i j hij => hb i j hij
  exact (Tuple.eq_sort_iff.mpr ⟨hm.monotone, fun i j hij heq => ((hm hij).ne heq).elim⟩).symm

/-- A finite list of labelled legs has the same sorting permutation
as its limiting order once the distinct vertices separate. Shared
vertices keep their within-vertex labels as the mesh is refined. -/
theorem eventually_taylorTrimLeg_sort_eq_of_grouped_tendsto {N : ℝ → ℕ} {r : ℕ}
    (a : ∀ L : ℝ, Fin r → TaylorTrimLeg (N L))
    (x : Fin r → ℝ) (color : Fin r → Bool) (label : Fin r → ℕ)
    (hN : ∀ᶠ L in atTop, 0 < N L)
    (hx : ∀ i, Tendsto (fun L => (centredPoint L (N L) (a L i).point).1) atTop (𝓝 (x i)))
    (hcolor : ∀ i, ∀ᶠ L in atTop, (a L i).plus = color i)
    (hlabel : ∀ i, ∀ᶠ L in atTop, taylorTrimLegTieRank (a L i) = label i)
    (hshared : ∀ i j, x i = x j → ∀ᶠ L in atTop, (a L i).point = (a L j).point)
    (σ : Equiv.Perm (Fin r))
    (hσ : ∀ i j, i < j →
      (color (σ i) = false ∧ color (σ j) = true) ∨
      (color (σ i) = color (σ j) ∧ x (σ i) < x (σ j)) ∨
      (color (σ i) = color (σ j) ∧ x (σ i) = x (σ j) ∧ label (σ i) < label (σ j))) :
    ∀ᶠ L in atTop, Tuple.sort (fun i => taylorTrimLegLexRank (a L i)) = σ := by
  apply eventually_tuple_sort_eq_of_strict
  intro i j hij
  rcases hσ i j hij with ⟨hi,hj⟩ | ⟨hc,hlt⟩ | ⟨hc,hxe,htie⟩
  · filter_upwards [hcolor (σ i),hcolor (σ j)] with L ha hb
    exact taylorTrimLegLexRank_lt_of_color _ _ (ha.trans hi) (hb.trans hj)
  · have he : ∀ᶠ L in atTop, (a L (σ i)).plus = (a L (σ j)).plus := by
      filter_upwards [hcolor (σ i),hcolor (σ j)] with L ha hb
      exact ha.trans (hc.trans hb.symm)
    exact eventually_taylorTrimLegLexRank_lt_of_tendsto (fun L => a L (σ i)) (fun L => a L (σ j))
      hN he (hx (σ i)) (hx (σ j)) hlt
  · filter_upwards [hcolor (σ i),hcolor (σ j),hlabel (σ i),hlabel (σ j),
      hshared (σ i) (σ j) hxe] with L ha hb hla hlb hp
    exact taylorTrimLegLexRank_lt_of_tieRank _ _ (ha.trans (hc.trans hb.symm)) hp
      (by rw [hla, hlb]; exact htie)

/-- The refining grid is admissible throughout a dyadic volume window. -/
theorem limitGridSize_admissible_of_dyadicSize {c0 L : ℝ} (hc : 0 < c0) (k : ℕ)
    (hvol : max (max 1 (c0/Real.pi)) (2*Real.pi/c0) * (2 : ℝ)^k ≤ L) :
      0 < L ∧ (2 : ℝ)^k ≤ L ∧ 0 < limitGridSize c0 L ∧
      L ≤ limitGridSize c0 L * (Real.pi / c0) ∧
      (∀ n ∈ irModes c0 L, 4 * |n.1| < limitGridSize c0 L ∧ 4 * |n.2| < limitGridSize c0 L) ∧
      ∀ n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)),
        ∃ hn : n ∈ irModes c0 L, ∀ w, irEquiv c0 L (⟨n, hn⟩, w) ∈ lowShellModes c0 L k := by
  let M := max (max 1 (c0/Real.pi)) (2*Real.pi/c0)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hs (x : ℝ) (hx : x ≤ M) : x*(2 : ℝ)^k ≤ L :=
    (mul_le_mul_of_nonneg_right hx (by positivity)).trans hvol
  have hsize : (2 : ℝ)^k ≤ L := by simpa only [one_mul] using hs 1 hM
  have hL₁ : 1 ≤ L := (one_le_pow₀ (by norm_num)).trans hsize
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hN := limitGridSize_pos c0 L
  have hcL : c0/Real.pi ≤ L := ((le_max_right (1 : ℝ) _).trans (le_max_left _ _)).trans
    ((le_mul_of_one_le_right (zero_le_one.trans hM) (one_le_pow₀ (by norm_num))).trans hvol)
  have hinv : 1/L ≤ Real.pi/c0 := by
    apply (div_le_iff₀ hL).mpr
    calc
      1 = (Real.pi/c0)*(c0/Real.pi) := by field_simp
      _ ≤ (Real.pi/c0)*L := mul_le_mul_of_nonneg_left hcL (div_pos Real.pi_pos hc).le
  have hspacing := (div_le_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < limitGridSize c0 L)).mp
    ((limitGridSize_mesh_le c0 hL₁).trans hinv)
  exact ⟨hL, hsize, hN, by simpa only [mul_comm] using hspacing, limitGridSize_modes c0 L,
    minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k (hs _ (le_max_right _ _))⟩

/-- The refining grid is eventually admissible for the exact ordered
restart at any fixed scale. The same grid retains all four corner modes. -/
theorem eventually_limitGridSize_admissible {c0 : ℝ} (hc : 0 < c0) (k : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      0 < L ∧ (2 : ℝ)^k ≤ L ∧ 0 < limitGridSize c0 L ∧
      L ≤ limitGridSize c0 L * (Real.pi / c0) ∧
      (∀ n ∈ irModes c0 L, 4 * |n.1| < limitGridSize c0 L ∧ 4 * |n.2| < limitGridSize c0 L) ∧
      ∀ n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)),
        ∃ hn : n ∈ irModes c0 L, ∀ w, irEquiv c0 L (⟨n, hn⟩, w) ∈ lowShellModes c0 L k := by
  filter_upwards [eventually_ge_atTop
    (max (max 1 (c0/Real.pi)) (2*Real.pi/c0) * (2 : ℝ)^k)] with L hL
  exact limitGridSize_admissible_of_dyadicSize hc k hL

end TiltedIsing.Impl.Reference.GMT20Parameters

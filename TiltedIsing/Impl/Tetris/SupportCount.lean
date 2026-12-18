-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Tetris.DotArrow

import Mathlib.Tactic

/-!
# Counting rooted defect supports

The count and its energy sum are the two estimates in the proof of Proposition 2.14 [`prop:positive-budget`].
Reference dots are the vertical disagreement plaquettes of the reference configuration, in the
dot-and-arrow representation of eq. (2.2) [`eq:dot-arrow`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open TiltedIsing.Impl.Combinatorics
open SimpleGraph

/-- The three possible coordinate differences in one coordinate of a square-star step. -/
private def squareStarCoordinateOffsets : Finset ℤ := {-1, 0, 1}

/-- The eight nonzero coordinate pairs for square-star adjacency. -/
private def squareStarOffsets : Finset Square :=
  (squareStarCoordinateOffsets.product squareStarCoordinateOffsets).erase (0, 0)

/-- A finset containing the eight square-star neighbors of `x`. -/
private def squareStarNeighbors (x : Square) : Finset Square :=
  squareStarOffsets.image fun d => (x.1 + d.1, x.2 + d.2)

private theorem int_mem_squareStarCoordinateOffsets {z : ℤ} (hz : z.natAbs ≤ 1) :
    z ∈ squareStarCoordinateOffsets := by
  have hz' : z.natAbs ≤ (1 : ℤ).natAbs := by simpa using hz
  have hsquare : z ^ 2 ≤ 1 := by
    have h := (Int.natAbs_le_iff_sq_le).mp hz'
    simpa using h
  have hlo : -1 ≤ z := by nlinarith
  have hhi : z ≤ 1 := by nlinarith
  simp [squareStarCoordinateOffsets]
  omega

private theorem sqStarGraph_neighbor_mem (x y : Square)
    (h : sqStarGraph.Adj x y) : y ∈ squareStarNeighbors x := by
  change SqStarAdj x y at h
  rcases h with ⟨hne, hdist⟩
  have hx : (x.1 - y.1).natAbs ≤ 1 := by
    calc
      _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_left _ _
      _ = 1 := hdist
  have hy : (x.2 - y.2).natAbs ≤ 1 := by
    calc
      _ ≤ max (x.1 - y.1).natAbs (x.2 - y.2).natAbs := le_max_right _ _
      _ = 1 := hdist
  have hx' : y.1 - x.1 ∈ squareStarCoordinateOffsets := by
    apply int_mem_squareStarCoordinateOffsets
    rw [show y.1 - x.1 = -(x.1 - y.1) by ring, Int.natAbs_neg]
    exact hx
  have hy' : y.2 - x.2 ∈ squareStarCoordinateOffsets := by
    apply int_mem_squareStarCoordinateOffsets
    rw [show y.2 - x.2 = -(x.2 - y.2) by ring, Int.natAbs_neg]
    exact hy
  have hdiff : (y.1 - x.1, y.2 - x.2) ≠ (0, 0) := by
    intro hzero
    apply hne
    apply Prod.ext
    · have h := congrArg Prod.fst hzero
      dsimp at h
      omega
    · have h := congrArg Prod.snd hzero
      dsimp at h
      omega
  have hoff : (y.1 - x.1, y.2 - x.2) ∈ squareStarOffsets := by
    simp [squareStarOffsets, Finset.mem_product, hx', hy', hdiff]
  apply Finset.mem_image.mpr
  refine ⟨(y.1 - x.1, y.2 - x.2), hoff, ?_⟩
  apply Prod.ext <;> dsimp <;> ring

private noncomputable instance sqStarGraphLocallyFinite : sqStarGraph.LocallyFinite := by
  intro x
  let hfinite : (sqStarGraph.neighborSet x).Finite :=
    (squareStarNeighbors x).finite_toSet.subset (by
      intro y hy
      exact sqStarGraph_neighbor_mem x y hy)
  letI : Finite (↥(sqStarGraph.neighborSet x)) := hfinite.to_subtype
  exact Fintype.ofFinite _

/-- Every square has at most eight square-star neighbors. -/
private theorem sqStarGraph_degree_le_eight (x : Square) : sqStarGraph.degree x ≤ 8 := by
  have hsub : sqStarGraph.neighborSet x ⊆ (squareStarNeighbors x : Set Square) := by
    intro y hy
    exact sqStarGraph_neighbor_mem x y hy
  have hcard := Set.ncard_le_ncard hsub (squareStarNeighbors x).finite_toSet
  calc
    sqStarGraph.degree x = Fintype.card (sqStarGraph.neighborSet x) :=
      (SimpleGraph.card_neighborSet_eq_degree (G := sqStarGraph) x).symm
    _ = (sqStarGraph.neighborSet x).ncard := by simp
    _ ≤ (squareStarNeighbors x : Set Square).ncard := hcard
    _ = (squareStarNeighbors x).card := by simp
    _ ≤ squareStarOffsets.card := Finset.card_image_le
    _ = 8 := by norm_num [squareStarOffsets, squareStarCoordinateOffsets]

/-- A reference plaquette is a disagreement bond of the reference configuration, as in
§2.2 [`sec:enumeration`]. -/
def IsReferencePlaquette (σ : Cube → Bool) (q : Bond) : Prop :=
  σ q.1 ≠ σ (q.1 + TiltedIsing.unitVec q.2)

/-- Reference plaquettes of a spin configuration, using the cube-bond carrier. -/
abbrev ReferencePlaquette (σ : Cube → Bool) := {q : Bond // IsReferencePlaquette σ q}

/-- The square under a reference plaquette. -/
def referencePlaquetteSquare {σ : Cube → Bool} (q : ReferencePlaquette σ) : Square :=
  (q.1.1.1, q.1.1.2.1)

/-- The unique vertical reference plaquette in the SOS column at `x`
(the proof of Proposition 2.14 [`prop:positive-budget`]). -/
noncomputable def sosReferenceDot (h : Square → ℤ) (x : Square) :
    ReferencePlaquette (sosSpin h) := by
  refine ⟨((x.1, x.2, h x - 1), 2), ?_⟩
  simp [IsReferencePlaquette, sosSpin, TiltedIsing.unitVec]

@[simp] theorem referencePlaquetteSquare_sosReferenceDot (h : Square → ℤ) (x : Square) :
    referencePlaquetteSquare (sosReferenceDot h x) = x := rfl

/-- Allowed supports of size `m`: finite nonempty square-star connected sets of squares whose
reference dot in each square belongs to `W`. Defect supports are square-star connected sets
(§2.2 [`sec:enumeration`]); the reference-height and `W` setup is at Proposition 2.14 [`prop:positive-budget`],
and the rooted count is in the proof of Proposition 2.14 [`prop:positive-budget`]. -/
def allowedDefectSupports (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (m : ℕ) : Set (Finset Square) :=
  {D | D.card = m ∧ D.Nonempty ∧ (sqStarGraph.induce (D : Set Square)).Connected ∧
    ∀ x ∈ D, sosReferenceDot h x ∈ W}

/-- The sum of `e^{-β|D|}` over allowed supports, grouped by their positive integer size. -/
noncomputable def defectSupportWeightSum (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((allowedDefectSupports h W (n + 1)).ncard : ℝ) * (Real.exp (-β)) ^ (n + 1)

private theorem allowedDefectSupports_count (h : Square → ℤ)
    (W : Finset (ReferencePlaquette (sosSpin h))) (m : ℕ) :
    (allowedDefectSupports h W m).ncard ≤ W.card * 64 ^ m := by
  classical
  let roots := W.image referencePlaquetteSquare
  have hsub : allowedDefectSupports h W m ⊆
      connectedVertexSetsMeetingRoots sqStarGraph roots m := by
    intro D hD
    rcases hD with ⟨hcard, hne, hconn, hW⟩
    rcases hne with ⟨x, hx⟩
    refine ⟨hcard, hconn, referencePlaquetteSquare (sosReferenceDot h x), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨sosReferenceDot h x, hW x hx, rfl⟩
    · rw [referencePlaquetteSquare_sosReferenceDot]
      exact hx
  have hroots : roots.card ≤ W.card := Finset.card_image_le
  have hbound := connectedSetCountOnRoots sqStarGraph 8 sqStarGraph_degree_le_eight roots m
  have h64 : 8 ^ (2 * (m - 1)) = 64 ^ (m - 1) := by
    rw [show 64 = 8 ^ 2 by norm_num, ← pow_mul]
  have hpow : 64 ^ (m - 1) ≤ 64 ^ m := by
    apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.sub_le m 1
  have hfinite := connectedVertexSetsMeetingRoots_finite sqStarGraph roots m
  have hncard := Set.ncard_le_ncard hsub hfinite
  calc
    (allowedDefectSupports h W m).ncard ≤ roots.card * 8 ^ (2 * (m - 1)) :=
      hncard.trans hbound
    _ = roots.card * 64 ^ (m - 1) := by rw [h64]
    _ ≤ W.card * 64 ^ m := Nat.mul_le_mul hroots hpow

/-- Absolute rooted-support count and exponential energy sum from
the proof of Proposition 2.14 [`prop:positive-budget`]. The constants and threshold precede the SOS height and
reference set, as required by the source's absolute-constant scope. -/
theorem supportCount :
    ∃ C β₀ : ℝ, 0 < C ∧
      (∀ (h : Square → ℤ) (W : Finset (ReferencePlaquette (sosSpin h))) (m : ℕ),
        (allowedDefectSupports h W m).ncard ≤ W.card * 64 ^ m) ∧
      (∀ (h : Square → ℤ) (W : Finset (ReferencePlaquette (sosSpin h))) (β : ℝ),
        β₀ ≤ β → 2 * defectSupportWeightSum h W β ≤
          C * Real.exp (-β) * W.card) := by
  refine ⟨256, 128, by norm_num, ?_, ?_⟩
  · intro h W m
    exact allowedDefectSupports_count h W m
  · intro h W β hβ
    let r : ℝ := 64 * Real.exp (-β)
    have hexp : Real.exp (-β) ≤ (128 : ℝ)⁻¹ := by
      calc
        Real.exp (-β) ≤ Real.exp (-128) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 128)⁻¹ := Real.exp_neg 128
        _ ≤ (129 : ℝ)⁻¹ := by
          apply inv_anti₀ (by norm_num)
          have h129 : (129 : ℝ) ≤ Real.exp 128 := by
            nlinarith [Real.add_one_le_exp (128 : ℝ)]
          exact h129
        _ ≤ (128 : ℝ)⁻¹ := by norm_num
    have hr0 : 0 ≤ r := by positivity [r]
    have hrhalf : r ≤ (1 : ℝ) / 2 := by
      dsimp [r]
      nlinarith [hexp]
    have hrlt : r < 1 := lt_of_le_of_lt hrhalf (by norm_num)
    have hden : (1 : ℝ) / 2 ≤ 1 - r := by linarith
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hden
    have hgeom : Summable (fun n : ℕ => (W.card : ℝ) * r ^ (n + 1)) := by
      have h := (summable_geometric_of_lt_one hr0 hrlt).mul_left ((W.card : ℝ) * r)
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
    have hterm (n : ℕ) :
        ((allowedDefectSupports h W (n + 1)).ncard : ℝ) *
            (Real.exp (-β)) ^ (n + 1) ≤ (W.card : ℝ) * r ^ (n + 1) := by
      have hc := allowedDefectSupports_count h W (n + 1)
      have hc' : ((allowedDefectSupports h W (n + 1)).ncard : ℝ) ≤
          (W.card : ℝ) * (64 : ℝ) ^ (n + 1) := by exact_mod_cast hc
      calc
        _ ≤ ((W.card : ℝ) * (64 : ℝ) ^ (n + 1)) *
            (Real.exp (-β)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = (W.card : ℝ) * r ^ (n + 1) := by
          simp [r, mul_pow]
          ring
    have hleft : Summable (fun n : ℕ =>
        ((allowedDefectSupports h W (n + 1)).ncard : ℝ) *
          (Real.exp (-β)) ^ (n + 1)) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hterm hgeom
    have hshift : Summable (fun n : ℕ => r ^ (n + 1)) := by
      have h := summable_geometric_of_lt_one hr0 hrlt
      simpa [pow_succ, mul_comm] using h.mul_left r
    have hshiftEq : (∑' n : ℕ, r ^ (n + 1)) = r * ∑' n : ℕ, r ^ n := by
      calc
        (∑' n : ℕ, r ^ (n + 1)) = ∑' n : ℕ, r * r ^ n := by
          congr 1
          funext n
          rw [pow_succ]
          ring
        _ = r * ∑' n : ℕ, r ^ n := tsum_mul_left
    have hsum : defectSupportWeightSum h W β ≤
        (W.card : ℝ) * (r * (1 - r)⁻¹) := by
      dsimp [defectSupportWeightSum]
      calc
        _ ≤ ∑' n : ℕ, (W.card : ℝ) * r ^ (n + 1) :=
          hleft.tsum_le_tsum hterm hgeom
        _ = (W.card : ℝ) * (r * (1 - r)⁻¹) := by
          rw [hshift.tsum_mul_left, hshiftEq, tsum_geometric_of_lt_one hr0 hrlt]
    calc
      2 * defectSupportWeightSum h W β ≤
          2 * ((W.card : ℝ) * (r * (1 - r)⁻¹)) := by gcongr
      _ ≤ 256 * Real.exp (-β) * W.card := by
        have hfactor : 2 * (r * (1 - r)⁻¹) ≤ 4 * r := by nlinarith [hr0, hinv]
        calc
          2 * ((W.card : ℝ) * (r * (1 - r)⁻¹)) =
              (W.card : ℝ) * (2 * (r * (1 - r)⁻¹)) := by ring
          _ ≤ (W.card : ℝ) * (4 * r) := by gcongr
          _ = 256 * Real.exp (-β) * W.card := by simp [r]; ring

end TiltedIsing.Impl.Tetris

end

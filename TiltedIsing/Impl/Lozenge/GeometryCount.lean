-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryAnimal
public import TiltedIsing.Impl.Lozenge.GeometryEncoding

import Mathlib.Tactic

/-!
# Joint animal and support-code counting

This file combines the corner-adjacency animal estimate with the dependent
fine-cell and support-code count used in §3.1.2 [`sec:fattening`]. Cell shapes are rooted
at the origin to represent shapes up to translation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open SimpleGraph TiltedIsing.Impl.Combinatorics

/-- Combining the six class supports and remainder preserves corner connectivity,
§3.1.2 [`sec:fattening`]. -/
theorem sixClassSupportCells_connected_of_union (n : ℕ+)
    (W : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (T₀ : Finset (HexVertex × HexVertex))
    (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    (hconn : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected) :
    (supportCornerGraph.induce (sixClassSupportCells n U T₀ : Set HexCoord)).Connected := by
  rw [sixClassSupportCells_eq_supportCells_of_union n W U T₀ hW]
  exact supportCells_connected_of_triangleSupportConnected n _ hconn

/-- A finite connected support-cell pattern containing the origin is one of the rooted
corner animals of its own size, §3.1.2 [`sec:fattening`]. -/
theorem supportCornerAnimalsRootedUpTo_mem_of_connected (P : Finset HexCoord)
    (hconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected)
    (hroot : (0, 0) ∈ P) (M : ℕ) (hcard : P.card ≤ M) :
    P ∈ supportCornerAnimalsRootedUpTo M := by
  classical
  rw [supportCornerAnimalsRootedUpTo]
  apply Finset.mem_biUnion.mpr
  refine ⟨P.card, Finset.mem_range.mpr (by omega), ?_⟩
  have hfinite := connectedVertexSetsMeetingRoots_finite supportCornerGraph {(0, 0)} P.card
  apply hfinite.mem_toFinset.mpr
  exact ⟨rfl, hconn, ⟨(0, 0), by simp, hroot⟩⟩

/-- The finite carrier of rooted corner-connected cell shapes of size at most `M`,
§3.1.2 [`sec:fattening`]. -/
def supportAnimalShapes (M : ℕ) :=
  {P : Finset HexCoord // P ∈ supportCornerAnimalsRootedUpTo M}

/-- A seven-support code on one rooted animal shape, §3.1.2 [`sec:fattening`]. -/
def supportAnimalCodeFamily (n : ℕ+) (M K : ℕ) :=
  Σ P : supportAnimalShapes M, sevenSupportsFineCellCode n P.1 K

noncomputable instance supportAnimalShapesFintype (M : ℕ) : Fintype (supportAnimalShapes M) := by
  classical
  exact Fintype.ofFinset (supportCornerAnimalsRootedUpTo M) (by intro P; rfl)

/-- Every rooted animal in the size-`M` carrier has at most `M` cells, §3.1.2 [`sec:fattening`]. -/
theorem supportAnimalShape_card_le {M : ℕ} {P : Finset HexCoord}
    (hP : P ∈ supportCornerAnimalsRootedUpTo M) : P.card ≤ M := by
  classical
  simp only [supportCornerAnimalsRootedUpTo, Finset.mem_biUnion, Finset.mem_range,
    Set.Finite.mem_toFinset] at hP
  obtain ⟨m, hm, hmem⟩ := hP
  rw [hmem.1]
  exact Nat.le_of_lt_succ hm

/-- The total number of rooted animal and joint support codes, with at most `K`
fine triangles, is at most `559872^M 128^K`. The first factor counts the rooted
animals and the per-cell labels; the second counts the exact fine bits, §3.1.2 [`sec:fattening`]. -/
theorem supportAnimalCodeFamily_card_le (n : ℕ+) (M K : ℕ) (hM : 1 ≤ M) :
    Nat.card (supportAnimalCodeFamily n M K) ≤ 559872 ^ M * 128 ^ K := by
  classical
  letI : Fintype (supportAnimalShapes M) := supportAnimalShapesFintype M
  let Mcode : ℕ := 4374 ^ M * 128 ^ K
  have hshape : Fintype.card (supportAnimalShapes M) ≤ 128 ^ M := by
    simpa [supportAnimalShapes] using supportCornerAnimalsRootedUpTo_card_le M hM
  have hcode (P : supportAnimalShapes M) :
      Nat.card (sevenSupportsFineCellCode n P.1 K) ≤ Mcode := by
    have h₁ := sevenSupports_fineCellCode_card_le n P.1 K
    have hP : P.1.card ≤ M := supportAnimalShape_card_le P.2
    have hpow3 : 3 ^ (7 * P.1.card) = (3 ^ 7) ^ P.1.card := by
      rw [← Nat.pow_mul]
    have hpow2 : 2 ^ (7 * K) = 128 ^ K := by
      rw [show 128 = 2 ^ 7 by norm_num, ← Nat.pow_mul]
    have hfactor : 2 ^ P.1.card * (3 ^ 7) ^ P.1.card = 4374 ^ P.1.card := by
      rw [← Nat.mul_pow, show 2 * 3 ^ 7 = 4374 by norm_num]
    calc
      _ ≤ 2 ^ P.1.card * (3 ^ 7) ^ P.1.card * 128 ^ K := by
        rw [← hpow3, ← hpow2]
        simpa [Nat.mul_assoc] using h₁
      _ = 4374 ^ P.1.card * 128 ^ K := by rw [hfactor]
      _ ≤ 4374 ^ M * 128 ^ K := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hP)
      _ = Mcode := rfl
  rw [supportAnimalCodeFamily, Nat.card_sigma]
  calc
    _ ≤ ∑ P : supportAnimalShapes M, Mcode := by
      apply Finset.sum_le_sum
      intro P _
      exact hcode P
    _ = Fintype.card (supportAnimalShapes M) * Mcode := by simp
    _ ≤ 128 ^ M * Mcode := Nat.mul_le_mul_right _ hshape
    _ = 559872 ^ M * 128 ^ K := by
      dsimp [Mcode]
      calc
        _ = (128 ^ M * 4374 ^ M) * 128 ^ K := by ring
        _ = (128 * 4374) ^ M * 128 ^ K := by rw [← Nat.mul_pow]
        _ = 559872 ^ M * 128 ^ K := by norm_num

/-- Real exponential form of the rooted-animal and joint-code count, §3.1.2 [`sec:fattening`]. -/
theorem supportAnimalCodeFamily_exp_bound (n : ℕ+) (M K : ℕ) (hM : 1 ≤ M) :
    (Nat.card (supportAnimalCodeFamily n M K) : ℝ) ≤
      Real.exp (559872 * M + 128 * K) := by
  have hnat := supportAnimalCodeFamily_card_le n M K hM
  have hreal : (Nat.card (supportAnimalCodeFamily n M K) : ℝ) ≤
      (559872 : ℝ) ^ M * (128 : ℝ) ^ K := by
    exact_mod_cast hnat
  have hA : (559872 : ℝ) ≤ Real.exp 559872 := by
    have h := Real.add_one_le_exp (559872 : ℝ)
    nlinarith
  have hB : (128 : ℝ) ≤ Real.exp 128 := by
    have h := Real.add_one_le_exp (128 : ℝ)
    nlinarith
  calc
    _ ≤ (559872 : ℝ) ^ M * (128 : ℝ) ^ K := hreal
    _ ≤ (Real.exp 559872) ^ M * (Real.exp 128) ^ K := by gcongr
    _ = Real.exp (M * 559872) * Real.exp (K * 128) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = Real.exp (559872 * M + 128 * K) := by
      rw [← Real.exp_add]
      congr 1 <;> ring

/-- The rooted support-code count at the source scales `M ≲ s/l²` and
`K ≲ (l/R + δl²)s`, §3.1.2 [`sec:fattening`]. This is the finite-code form of the
support-encoding estimate; the geometry budget lemmas place actual supports in this
carrier. -/
theorem rootedSupportEncoding_source_scale_count (l R δ : ℝ) (s : ℕ)
    (hl : 2 ≤ l) (hR : 64 * l ≤ R) (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    (hs : 1 ≤ s) (n : ℕ+) (hn : (n : ℕ) = ⌊l⌋₊) :
    let M := Nat.ceil (98312 * (s : ℝ) / l ^ 2)
    let K := Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))
    (Nat.card (supportAnimalCodeFamily n M K) : ℝ) ≤
      Real.exp 560000 * Real.exp ((Real.exp 560000 + 55200000000) *
        (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) := by
  let M : ℕ := Nat.ceil (98312 * (s : ℝ) / l ^ 2)
  let K : ℕ := Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (s : ℝ))
  let C₀ : ℝ := 55200000000
  let C : ℝ := Real.exp 560000 + C₀
  let C_l : ℝ := Real.exp 560000
  have hlpos : 0 < l := by linarith
  have hRpos : 0 < R := by linarith
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hbase : 0 ≤ 1 / l ^ 2 + l / R + δ * l ^ 2 := by positivity
  have hMpos : 1 ≤ M := by
    dsimp [M]
    apply Nat.ceil_pos.mpr
    positivity
  have hMcast : (M : ℝ) ≤ 98312 * (s : ℝ) / l ^ 2 + 1 := by
    dsimp [M]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hKcast : (K : ℝ) ≤ 1000000 * (l / R + δ * l ^ 2) * (s : ℝ) + 1 := by
    dsimp [K]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hterm₁ :
      559872 * (98312 * (s : ℝ) / l ^ 2) ≤ C₀ * (1 / l ^ 2) * (s : ℝ) := by
    calc
      _ = (559872 * 98312) * ((s : ℝ) / l ^ 2) := by ring
      _ ≤ C₀ * ((s : ℝ) / l ^ 2) := by
        gcongr
        norm_num [C₀]
      _ = _ := by ring
  have hterm₂ :
      128 * (1000000 * (l / R + δ * l ^ 2) * (s : ℝ)) ≤
        C₀ * (l / R + δ * l ^ 2) * (s : ℝ) := by
    have hnonneg : 0 ≤ (l / R + δ * l ^ 2) * (s : ℝ) := by positivity
    calc
      _ = (128 * 1000000) * ((l / R + δ * l ^ 2) * (s : ℝ)) := by ring
      _ ≤ C₀ * ((l / R + δ * l ^ 2) * (s : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by norm_num [C₀]) hnonneg
      _ = _ := by ring
  have hscale : 559872 * (M : ℝ) + 128 * (K : ℝ) ≤
      560000 + C₀ * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) := by
    have hM := mul_le_mul_of_nonneg_left hMcast (by norm_num : (0 : ℝ) ≤ 559872)
    have hK := mul_le_mul_of_nonneg_left hKcast (by norm_num : (0 : ℝ) ≤ 128)
    calc
      _ ≤ 559872 * (98312 * (s : ℝ) / l ^ 2 + 1) +
          128 * (1000000 * (l / R + δ * l ^ 2) * (s : ℝ) + 1) := add_le_add hM hK
      _ = 560000 + 559872 * (98312 * (s : ℝ) / l ^ 2) +
          128 * (1000000 * (l / R + δ * l ^ 2) * (s : ℝ)) := by ring
      _ ≤ 560000 + C₀ * (1 / l ^ 2) * (s : ℝ) +
          C₀ * (l / R + δ * l ^ 2) * (s : ℝ) := by linarith [hterm₁, hterm₂]
      _ = _ := by ring
  have harg : C₀ * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) ≤
      C * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) := by
    have hmul : 0 ≤ (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) :=
      mul_nonneg hbase hsR.le
    have hC₀C : C₀ ≤ C := by
      dsimp [C, C₀]
      have hp := Real.exp_pos (560000 : ℝ)
      linarith
    calc
      _ = C₀ * ((1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) := by ring
      _ ≤ C * ((1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hC₀C hmul
      _ = _ := by ring
  have hcount := supportAnimalCodeFamily_exp_bound n M K hMpos
  change (Nat.card (supportAnimalCodeFamily n M K) : ℝ) ≤
    C_l * Real.exp (C * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ))
  calc
    _ ≤ Real.exp (559872 * (M : ℝ) + 128 * (K : ℝ)) := hcount
    _ ≤ Real.exp (560000 + C₀ * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) :=
      Real.exp_le_exp.mpr hscale
    _ = Real.exp 560000 * Real.exp
        (C₀ * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) := by rw [Real.exp_add]
    _ ≤ C_l * Real.exp (C * (1 / l ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) := by
      dsimp [C_l]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _)

/-- Actual six-class supports and remainder embed in the rooted animal-code family once a
translation representative has its root cell at the origin, §3.1.2 [`sec:fattening`]. The `hroot`
condition is the explicit rooted representative used for counting modulo translations. -/
theorem sixUnionSupports_in_rootedCodeFamily (n : ℕ+) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (centers : Fin 6 → Set GeometryPlane)
    {l R δ : ℝ} (hl : 2 ≤ l) (hn : (n : ℕ) = ⌊l⌋₊) (hR : 64 * l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ * l ^ 2 ≤ 1)
    (W T₀ : Finset (HexVertex × HexVertex))
    (U : Fin 6 → Finset (HexVertex × HexVertex))
    (hU : ∀ i, (U i : Set _) =
      tilingClosure φ (diagonalEuclidean ⁻¹' ballUnion (centers i) R))
    (hUW : ∀ i, U i ⊆ W) (hrem : (T₀.card : ℝ) ≤ δ * W.card)
    (hW : W = (Finset.univ.biUnion U) ∪ T₀)
    (hconn : (honeycomb.induce (triangleSupport W : Set HexVertex)).Connected)
    (hroot : (0, 0) ∈ sixClassSupportCells n U T₀) :
    let M := Nat.ceil (98312 * (W.card : ℝ) / l ^ 2)
    let K := Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ))
    ∃ code : supportAnimalCodeFamily n M K,
      ∀ i : Fin 7, (code.2.2 i).val = sixUnionTriangleSupport U T₀ i := by
  let M : ℕ := Nat.ceil (98312 * (W.card : ℝ) / l ^ 2)
  let K : ℕ := Nat.ceil (1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ))
  let P := sixClassSupportCells n U T₀
  have hbudgets := sixUnions_supportBudgets_floor n hl hn hR hδ hδl
    φ hφ centers W T₀ U hU hUW hrem
  have hPReal : (P.card : ℝ) ≤ 98312 * (W.card : ℝ) / l ^ 2 := by
    simpa [P] using hbudgets.1
  have hFReal : ((sixClassFineTriangles n U T₀).card : ℝ) ≤
      1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ) := hbudgets.2
  have hPnat : P.card ≤ M := by
    have hceil : 98312 * (W.card : ℝ) / l ^ 2 ≤ (M : ℝ) := by
      dsimp [M]
      exact Nat.le_ceil _
    exact_mod_cast hPReal.trans hceil
  have hKnat : (sixClassFineTriangles n U T₀).card ≤ K := by
    have hceil : 1000000 * (l / R + δ * l ^ 2) * (W.card : ℝ) ≤ (K : ℝ) := by
      dsimp [K]
      exact Nat.le_ceil _
    exact_mod_cast hFReal.trans hceil
  have hPconn : (supportCornerGraph.induce (P : Set HexCoord)).Connected := by
    simpa [P] using sixClassSupportCells_connected_of_union n W U T₀ hW hconn
  have hAnimal : P ∈ supportCornerAnimalsRootedUpTo M :=
    supportCornerAnimalsRootedUpTo_mem_of_connected P hPconn hroot M hPnat
  let shape : supportAnimalShapes M := ⟨P, hAnimal⟩
  let code : supportAnimalCodeFamily n M K :=
    ⟨shape, sixUnionSupportEncoding n U T₀ K hKnat⟩
  refine ⟨code, ?_⟩
  intro i
  simpa [code, shape] using sixUnionSupportEncoding_decodes n U T₀ K hKnat i

end TiltedIsing.Impl.Lozenge

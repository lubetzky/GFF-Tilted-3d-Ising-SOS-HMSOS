-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyTorusGrid
import Mathlib.Tactic

/-!
# Partition properties of the finite square-grid cover

The grid tiles are disjoint and each tile's complement is the other tiles together with the
remainder (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge

/-- Distinct coordinate tiles have disjoint sets of quotient black vertices. -/
theorem squareTorusGridBlock_disjoint (n L : ℕ) (hL : 0 < L)
    (ij kl : Fin ((n + 3) / L) × Fin ((n + 3) / L)) (hij : ij ≠ kl) :
    Disjoint (squareTorusGridBlock n L hL ij.1 ij.2)
      (squareTorusGridBlock n L hL kl.1 kl.2) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  rcases Finset.mem_image.mp hq with ⟨xy, _, hxy⟩
  rcases Finset.mem_image.mp hq' with ⟨zt, _, hzt⟩
  have hcell : squareTorusGridCell n L hL ij.1 ij.2 xy.1 xy.2 =
      squareTorusGridCell n L hL kl.1 kl.2 zt.1 zt.2 := by
    apply (squareTorusFinGridEquiv n).injective
    calc
      squareTorusFinGridEquiv n
          (squareTorusGridCell n L hL ij.1 ij.2 xy.1 xy.2) = q := hxy
      _ = squareTorusFinGridEquiv n
          (squareTorusGridCell n L hL kl.1 kl.2 zt.1 zt.2) := hzt.symm
  have hfirst := congrArg (fun p : Fin (n + 3) × Fin (n + 3) => p.1.1) hcell
  have hsecond := congrArg (fun p : Fin (n + 3) × Fin (n + 3) => p.2.1) hcell
  have hdivfirst :
      (ij.1.1 * L + xy.1.1) / L = ij.1.1 := by
    have hlo : ij.1.1 ≤ (ij.1.1 * L + xy.1.1) / L := by
      apply (Nat.le_div_iff_mul_le hL).2
      exact Nat.le_add_right _ _
    have hhi : (ij.1.1 * L + xy.1.1) / L < ij.1.1 + 1 := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      have hx := xy.1.2
      nlinarith [Nat.succ_mul ij.1.1 L]
    omega
  have hdivfirst' :
      (kl.1.1 * L + zt.1.1) / L = kl.1.1 := by
    have hlo : kl.1.1 ≤ (kl.1.1 * L + zt.1.1) / L := by
      apply (Nat.le_div_iff_mul_le hL).2
      exact Nat.le_add_right _ _
    have hhi : (kl.1.1 * L + zt.1.1) / L < kl.1.1 + 1 := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      have hx := zt.1.2
      nlinarith [Nat.succ_mul kl.1.1 L]
    omega
  have hdivsecond :
      (ij.2.1 * L + xy.2.1) / L = ij.2.1 := by
    have hlo : ij.2.1 ≤ (ij.2.1 * L + xy.2.1) / L := by
      apply (Nat.le_div_iff_mul_le hL).2
      exact Nat.le_add_right _ _
    have hhi : (ij.2.1 * L + xy.2.1) / L < ij.2.1 + 1 := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      have hy := xy.2.2
      nlinarith [Nat.succ_mul ij.2.1 L]
    omega
  have hdivsecond' :
      (kl.2.1 * L + zt.2.1) / L = kl.2.1 := by
    have hlo : kl.2.1 ≤ (kl.2.1 * L + zt.2.1) / L := by
      apply (Nat.le_div_iff_mul_le hL).2
      exact Nat.le_add_right _ _
    have hhi : (kl.2.1 * L + zt.2.1) / L < kl.2.1 + 1 := by
      apply (Nat.div_lt_iff_lt_mul hL).2
      have hy := zt.2.2
      nlinarith [Nat.succ_mul kl.2.1 L]
    omega
  have hi : ij.1.1 = kl.1.1 := by
    rw [← hdivfirst, ← hdivfirst']
    exact congrArg (fun x : ℕ => x / L) hfirst
  have hj : ij.2.1 = kl.2.1 := by
    rw [← hdivsecond, ← hdivsecond']
    exact congrArg (fun x : ℕ => x / L) hsecond
  have hEq : ij = kl := by
    apply Prod.ext
    · apply Fin.ext
      exact hi
    · apply Fin.ext
      exact hj
  exact hij hEq

/-- For every full tile, the other tiles and the remainder are exactly its complement in the
quotient black-vertex set (the proof of Lemma 5.3 [`lem:entropy-patch`]). -/
theorem squareTorusGridBlock_complement (n L : ℕ) (hL : 0 < L)
    (ij : Fin ((n + 3) / L) × Fin ((n + 3) / L)) :
    ((Finset.univ.erase ij).biUnion
        (fun kl => squareTorusGridBlock n L hL kl.1 kl.2) ∪
      squareTorusGridRemainder n L hL) =
      (Finset.univ : Finset (HexCoord ⧸ squareHoneycombPeriod n)) \
        squareTorusGridBlock n L hL ij.1 ij.2 := by
  classical
  ext q
  constructor
  · intro hq
    rcases Finset.mem_union.mp hq with htiles | hrem
    · rcases Finset.mem_biUnion.mp htiles with ⟨kl, hkl, hqkl⟩
      have hne : kl ≠ ij := (Finset.mem_erase.mp hkl).1
      have hdis := squareTorusGridBlock_disjoint n L hL kl ij hne
      have hnot : q ∉ squareTorusGridBlock n L hL ij.1 ij.2 :=
        fun hqij => (Finset.disjoint_left.mp hdis) hqkl hqij
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hnot⟩
    · have hnotUnion : q ∉ squareTorusGridBlockUnion n L hL :=
        (Finset.mem_sdiff.mp hrem).2
      have hnot : q ∉ squareTorusGridBlock n L hL ij.1 ij.2 := by
        intro hqij
        have hqin : q ∈ squareTorusGridBlockUnion n L hL :=
          Finset.mem_biUnion.mpr ⟨ij, Finset.mem_univ _, hqij⟩
        exact hnotUnion hqin
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hnot⟩
  · intro hq
    have hqnot := (Finset.mem_sdiff.mp hq).2
    have hqcover : q ∈ squareTorusGridBlockUnion n L hL ∪
        squareTorusGridRemainder n L hL := by
      rw [squareTorusGrid_cover n L hL]
      exact Finset.mem_univ q
    rcases Finset.mem_union.mp hqcover with htiles | hrem
    · rcases Finset.mem_biUnion.mp htiles with ⟨kl, hkl, hqkl⟩
      have hne : kl ≠ ij := by
        intro heq
        apply hqnot
        simpa [heq] using hqkl
      exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_biUnion.mpr ⟨kl, Finset.mem_erase.mpr ⟨hne, hkl⟩, hqkl⟩))
    · exact Finset.mem_union.mpr (Or.inr hrem)

end TiltedIsing.Impl.Dimers

end

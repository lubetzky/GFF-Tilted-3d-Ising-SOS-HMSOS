-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PeriodicWitness
public import TiltedIsing.Impl.Lozenge.GeometryTubeSize
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter

/-!
# The deterministic periodic stack enlargement

The proof of Proposition 3.10 [`prop:periodic-witness`] projects the tubes of all retained lifted rows and
keeps the uncovered quotient remainder. Projection may identify tube
tiles; only the rows themselves are required to project injectively.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The uncovered quotient remainder after retaining long rows from the
original cover (the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.6 [`prop:stack-witness`]). -/
def periodicRowRemainder {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (L : ℝ) :
    Finset (PeriodicTile n Θ₁ Θ₂) := by
  classical
  exact T \ (retainedRows pieces L).biUnion
    (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i))

/-- The source periodic witness, retaining every projected tube and
exactly the uncovered quotient remainder (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
def periodicStackEnlargement {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (pieces : ι → StackCoverPiece) (L R : ℝ) : Set (PeriodicTile n Θ₁ Θ₂) :=
  (⋃ j : ↥(retainedRows pieces L),
    projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R) ∪
      (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _)

/-- Projecting a finite planar tube gives a finite set, without assuming
that the tube projects injectively. -/
theorem projectedTube_finite (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (J : StraightRow) {R : ℝ} (hR : 2 ≤ R) :
    (projectedTube n Θ₁ Θ₂ φ J R).Finite :=
  (straightTube_finite φ hφ J hR).image _

/-- The deterministic periodic construction is finite. -/
theorem periodicStackEnlargement_finite {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L : ℝ) {R : ℝ} (hR : 2 ≤ R) :
    (periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R).Finite := by
  apply Set.Finite.union
  · exact Set.finite_iUnion fun j => projectedTube_finite n Θ₁ Θ₂ φ hφ _ hR
  · exact Finset.finite_toSet _

/-- The actual original quotient pattern is contained in its witness.
Each retained row tile has its given lifted preimage (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem subset_periodicStackEnlargement {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (pieces : ι → StackCoverPiece) (L : ℝ) {R : ℝ} (hR : 2 ≤ R)
    (hpieces : ∀ i J, pieces i = .inr J → (J.tiles : Set (HexVertex × HexVertex)) ⊆ φ) :
    (T : Set _) ⊆ periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R := by
  classical
  intro q hq
  by_cases hret : q ∈ (retainedRows pieces L).biUnion
      (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i))
  · obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hret
    let j : ↥(retainedRows pieces L) := ⟨i, hi⟩
    let J := retainedRow pieces L j
    have hp : pieces i = .inr J := retainedRow_piece pieces L j
    have hJ := hpieces i J hp
    rw [hp] at hqi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hqi
    exact Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨e,
      J.tiles_subset_straightTube φ hJ hR he, rfl⟩⟩)
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hq, hret⟩)

/-- The quotient remainder consists only of original tiles. -/
theorem periodicRowRemainder_subset {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (L : ℝ) :
    periodicRowRemainder n Θ₁ Θ₂ T pieces L ⊆ T := Finset.sdiff_subset

/-- The projected tube has at most as many distinct tiles as its planar
lift, so the source absolute total-area bound survives projection. -/
theorem projectedTube_total_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (R : ℝ), 2 ≤ R →
      ∀ (J : StraightRow) (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      (projectedTube n Θ₁ Θ₂ φ J R).encard ≤
        ENNReal.ofReal (C * (R * J.length + R ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := straightTube_total_bound
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R hR J φ hφ
  have hi : ((projectedTube n Θ₁ Θ₂ φ J R).encard : ENNReal) ≤
      ((straightTube φ J R).encard : ENNReal) := by
    exact_mod_cast Set.encard_image_le (projectPeriodicTile n Θ₁ Θ₂) (straightTube φ J R)
  exact hi.trans (hb R hR J φ hφ)


/-- Projection cannot increase the size of a cover piece, so every
unretained piece has at most `L` quotient tiles (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem projectedPiece_card_le_of_not_retained {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (pieces : ι → StackCoverPiece) {L : ℝ} (hL : 1 ≤ L)
    (i : ι) (hi : i ∉ retainedRows pieces L) :
    ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ L := by
  classical
  cases hp : pieces i with
  | inl e => simpa [projectedPieceTiles, hp] using hL
  | inr J =>
    have hlen : (J.length : ℝ) < L := by
      simpa [retainedRows, hp] using hi
    have hc : ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ J.length := by
      rw [hp]
      have hh := Finset.card_image_le (s := J.tiles) (f := projectPeriodicTile n Θ₁ Θ₂)
      rw [J.card_tiles] at hh
      exact_mod_cast hh
    simpa only [hp] using hc.trans hlen.le

/-- The projected uncovered remainder is paid for by the number of
original cover pieces, independently of period identifications. -/
theorem periodicRowRemainder_card_le {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (pieces : ι → StackCoverPiece) {L : ℝ} (hL : 1 ≤ L)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i))) :
    ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ Fintype.card ι * L := by
  classical
  let K := Finset.univ \ retainedRows pieces L
  have hsub : periodicRowRemainder n Θ₁ Θ₂ T pieces L ⊆
      K.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) := by
    intro q hq
    obtain ⟨hqT, hqret⟩ := Finset.mem_sdiff.mp hq
    rw [hcover] at hqT
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hqT
    have hi : i ∉ retainedRows pieces L := by
      intro hi
      exact hqret (Finset.mem_biUnion.mpr ⟨i, hi, hqi⟩)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hqi⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcR : ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤
      ∑ i ∈ K, ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ∑ i ∈ K, ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) := hcR
    _ ≤ ∑ _i ∈ K, L := Finset.sum_le_sum fun i hi =>
      projectedPiece_card_le_of_not_retained n Θ₁ Θ₂ pieces hL i (Finset.mem_sdiff.mp hi).2
    _ = (K.card : ℝ) * L := by simp
    _ ≤ Fintype.card ι * L := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact_mod_cast Finset.card_le_univ K


/-- The source remainder fraction on the quotient. The only assumptions
are the original piece count, scale, cover and mass conditions
(the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem periodicRowRemainder_mass_bound {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (pieces : ι → StackCoverPiece) {L B C₀ m : ℝ}
    (hL : 1 ≤ L) (hB : 0 < B) (hC₀ : 0 ≤ C₀)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hpieces : (Fintype.card ι : ℝ) ≤ C₀ * m) (hmass : B * m ≤ T.card) :
    ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ C₀ * L / B * T.card := by
  have hr := periodicRowRemainder_card_le n Θ₁ Θ₂ T pieces hL hcover
  have h₁ := mul_le_mul_of_nonneg_right hpieces (show 0 ≤ L by linarith)
  have h₂ : ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ C₀ * L * m := by
    nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ hB.le
  have h₄ := mul_le_mul_of_nonneg_left hmass (mul_nonneg hC₀ (by linarith : 0 ≤ L))
  have heq : C₀ * L / B * (T.card : ℝ) = (C₀ * L * T.card) / B := by ring
  rw [heq]
  apply (le_div_iff₀ hB).mpr
  nlinarith

end

end TiltedIsing.Impl.Lozenge

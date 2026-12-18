-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityTubeIntrinsic

/-! # Independence of the chosen planar representatives of periodic pieces

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Actual nonempty incidence rows project injectively. At
`L > 1`, their retained-row test is determined by their quotient tile
count, including singleton incidences. Thus the deterministic witness
depends on the quotient slices and not on the chosen row representatives.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance witnessChoicesTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The projected size of an embedded row is its source length. -/
theorem sosSmallLocality_projectedRow_card {n Θ₁ Θ₂ : ℕ+} (J : StraightRow)
    (hJ : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) :
    (projectedPieceTiles n Θ₁ Θ₂ (Sum.inr J)).card = J.length := by
  change (J.tiles.image (projectPeriodicTile n Θ₁ Θ₂)).card = J.length
  rw [Finset.card_image_iff.mpr hJ, J.card_tiles]

/-- The retained-row test is exactly the quotient slice-size test at the source long-row
scale. This includes the possibility that a one-tile slice was represented as a row. -/
theorem sosSmallLocality_retained_iff_projectedCard {n Θ₁ Θ₂ : ℕ+}
    {ι : Type*} [Fintype ι] (p : ι → StackCoverPiece) (L : ℝ) (hL : 1 < L)
    (hinj : ∀ i J, p i = Sum.inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) (i : ι) :
    i ∈ retainedRows p L ↔ L ≤ ((projectedPieceTiles n Θ₁ Θ₂ (p i)).card : ℝ) := by
  rw [mem_retainedRows_iff_exists]
  cases hi : p i with
  | inl a => simp [hi, projectedPieceTiles, not_le_of_gt hL]
  | inr J =>
    simp only [hi, Sum.inr.injEq, exists_eq_left]
    rw [sosSmallLocality_projectedRow_card J (hinj i J hi)]
    simp

/-- The projected witness is unchanged by an arbitrary bijective reindexing of its quotient
slices, even when the selected planar row representatives differ. -/
theorem sosSmallLocality_periodicWitness_eq_of_projectedSlices
    {n Θ₁ Θ₂ : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (p : ι → StackCoverPiece)
    (q : κ → StackCoverPiece) (e : ι ≃ κ) (L R : ℝ) (hL : 1 < L)
    (hp : ∀ i J, p i = Sum.inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _))
    (hq : ∀ j K, q j = Sum.inr K → (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin ∧
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (K.tiles : Set _))
    (he : ∀ i, projectedPieceTiles n Θ₁ Θ₂ (p i) =
      projectedPieceTiles n Θ₁ Θ₂ (q (e i))) :
    periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T p L R =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) T q L R := by
  have hret (i : ι) : i ∈ retainedRows p L ↔ e i ∈ retainedRows q L := by
    rw [sosSmallLocality_retained_iff_projectedCard p L hL (fun i J hi => (hp i J hi).2),
      sosSmallLocality_retained_iff_projectedCard q L hL (fun j K hj => (hq j K hj).2), he]
  have hrem : periodicRowRemainder n Θ₁ Θ₂ T p L = periodicRowRemainder n Θ₁ Θ₂ T q L := by
    unfold periodicRowRemainder
    congr 1
    ext t
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, ht⟩
      exact ⟨e i, (hret i).mp hi, (he i) ▸ ht⟩
    · rintro ⟨j, hj, ht⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨i, (hret i).mpr hj, (he i).symm ▸ ht⟩
  have htubes :
      (⋃ j : ↥(retainedRows p L), projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (retainedRow p L j) R) =
      (⋃ j : ↥(retainedRows q L), projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (retainedRow q L j) R) := by
    ext t
    rw [mem_periodicRetainedTubeUnion_iff, mem_periodicRetainedTubeUnion_iff]
    constructor
    · rintro ⟨i, J, hi, hlen, ht⟩
      have hri : i ∈ retainedRows p L :=
        (mem_retainedRows_iff_exists p L i).mpr ⟨J, hi, hlen⟩
      obtain ⟨K, hk, hKlen⟩ := (mem_retainedRows_iff_exists q L (e i)).mp ((hret i).mp hri)
      have htiles : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
          K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by
        have hh := he i
        rw [hi, hk] at hh
        exact hh
      refine ⟨e i, K, hk, hKlen, ?_⟩
      rwa [← sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J K R
        (hp i J hi).1 (hq (e i) K hk).1 htiles]
    · rintro ⟨j, K, hk, hlen, ht⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      have hrj : e i ∈ retainedRows q L :=
        (mem_retainedRows_iff_exists q L (e i)).mpr ⟨K, hk, hlen⟩
      obtain ⟨J, hi, hJlen⟩ := (mem_retainedRows_iff_exists p L i).mp ((hret i).mpr hrj)
      have htiles : J.tiles.image (projectPeriodicTile n Θ₁ Θ₂) =
          K.tiles.image (projectPeriodicTile n Θ₁ Θ₂) := by
        have hh := he i
        rw [hi, hk] at hh
        exact hh
      refine ⟨i, J, hi, hJlen, ?_⟩
      rwa [sosSmallLocality_projectedTube_eq_of_tileImage_eq φ J K R
        (hp i J hi).1 (hq (e i) K hk).1 htiles]
  unfold periodicStackEnlargement
  rw [hrem, htubes]

end
end TiltedIsing.Impl.Sos
end

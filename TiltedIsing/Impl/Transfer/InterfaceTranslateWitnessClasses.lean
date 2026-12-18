-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessCounts
public import TiltedIsing.Impl.Transfer.InterfaceTranslateRowsRelations

/-! # Transport of projected witness classes -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Class unions transport when every row has a class-preserving counterpart in each
    direction and corresponding projected tubes agree. -/
theorem interfaceWitness_class_shift_of_rowCorrespondence
    {n a b : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (χ ψ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow)
    (rows' : κ → StraightRow) (t : PeriodicTile n a b ≃ PeriodicTile n a b)
    (f : ι → κ) (g : κ → ι) (p : Fin 3 × Fin 3) (R : ℝ)
    (hc : ∀ i j, (j = f i ∨ i = g j) → rowClass (rows' j) = rowClass (rows i))
    (ht : ∀ i j, (j = f i ∨ i = g j) → ∀ q,
      t q ∈ projectedTube n a b ψ (rows' j) R ↔
        q ∈ projectedTube n a b χ (rows i) R) :
    projectedTubeClassTiles n a b ψ rows' p R =
      (projectedTubeClassTiles n a b χ rows p R).map t.toEmbedding := by
  ext q
  obtain ⟨q, rfl⟩ := t.surjective q
  have hmap : t q ∈ (projectedTubeClassTiles n a b χ rows p R).map t.toEmbedding ↔
      q ∈ projectedTubeClassTiles n a b χ rows p R := by
    constructor
    · intro h
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp h
      exact (t.injective he) ▸ hx
    · exact fun h => Finset.mem_map.mpr ⟨q, h, rfl⟩
  rw [hmap]
  simp only [projectedTubeClassTiles, Set.Finite.mem_toFinset, tubeClass,
    Set.image_iUnion, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  change (∃ j, rowClass (rows' j) = p ∧
      t q ∈ projectedTube n a b ψ (rows' j) R) ↔
    (∃ i, rowClass (rows i) = p ∧ q ∈ projectedTube n a b χ (rows i) R)
  constructor
  · rintro ⟨j, hj, hq⟩
    exact ⟨g j, (hc (g j) j (Or.inr rfl)).symm.trans hj,
      (ht (g j) j (Or.inr rfl) q).mp hq⟩
  · rintro ⟨i, hi, hq⟩
    exact ⟨f i, (hc i (f i) (Or.inl rfl)).trans hi,
      (ht i (f i) (Or.inl rfl) q).mpr hq⟩

/-- Translation preserves the ordered orientation class of a straight row. -/
@[simp] theorem interfaceWitness_translatedRow_class (u : HexCoord) (J : StraightRow) :
    rowClass (translatedRow u J) = rowClass J := by
  rfl

/-- Class unions of explicitly translated rows translate with the reference surface. -/
theorem interfaceWitness_class_shift_translatedRows
    {n a b : ℕ+} {ι : Type*} [Fintype ι]
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (rows : ι → StraightRow) (p : Fin 3 × Fin 3) (R : ℝ) :
    projectedTubeClassTiles n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
      (fun i => translatedRow (-diagProj v) (rows i)) p R =
      (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1) rows p R).map
        (sosPeriodicTileTranslate n a b (-diagProj v)).toEmbedding := by
  apply interfaceWitness_class_shift_of_rowCorrespondence _ _ _ _ _ id id p R
  · intro i j hij
    rcases hij with h | h <;> subst_vars <;> rfl
  · intro i j hij q
    rcases hij with h | h <;> subst_vars <;> exact interfaceTranslateTube_mem hφ v (rows _) R q

/-- Independently chosen rows have translated class unions when their projected tiles
and orientation classes correspond. -/
theorem interfaceWitness_class_shift_of_projectedRows
    {n a b : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (rows : ι → StraightRow) (rows' : κ → StraightRow)
    (f : ι → κ) (g : κ → ι) (p : Fin 3 × Fin 3) (R : ℝ)
    (hrows : ∀ i, ((rows i).tiles : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hrows' : ∀ j, ((rows' j).tiles : Set _) ⊆
      surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
    (hc : ∀ i j, (j = f i ∨ i = g j) → rowClass (rows' j) = rowClass (rows i))
    (hp : ∀ i j, (j = f i ∨ i = g j) →
      (rows' j).tiles.image (projectPeriodicTile n a b) =
        ((rows i).tiles.image (projectPeriodicTile n a b)).image
          (sosPeriodicTileTranslate n a b (-diagProj v))) :
    projectedTubeClassTiles n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
      rows' p R =
      (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1) rows p R).map
        (sosPeriodicTileTranslate n a b (-diagProj v)).toEmbedding := by
  apply interfaceWitness_class_shift_of_rowCorrespondence _ _ _ _ _ f g p R hc
  intro i j hij q
  exact interfaceTranslateTube_of_projectedTiles hφ v (rows i) (rows' j) R
    (hrows i) (hrows' j) (hp i j hij) q

/-- The sum of exceptional-orientation counts is invariant when each class shifts. -/
theorem interfaceWitness_exceptionalCounts_shift
    {n a b : ℕ+} (z : HexCoord)
    (W W' : (Fin 3 × Fin 3) → Finset (PeriodicTile n a b))
    (hW : ∀ p, W' p = periodicTileFinsetShift n a b z (W p)) :
    (∑ p : Fin 3 × Fin 3,
      ({q ∈ (W' p : Set (PeriodicTile n a b)) | q.2 = p.2}.encard : ENNReal)) =
    ∑ p : Fin 3 × Fin 3,
      ({q ∈ (W p : Set (PeriodicTile n a b)) | q.2 = p.2}.encard : ENNReal) := by
  apply Finset.sum_congr rfl
  intro p _
  rw [hW p]
  exact interfaceWitness_orientation_count_shift z (W p) p.2

end
end TiltedIsing.Impl.Transfer

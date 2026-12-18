-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowWindows
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorTubeIntrinsic

/-! # Independence of the retained straight lifts on a fixed reference -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Tiles" => PeriodicTile (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

private theorem slotReadout_tiles (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (i : AuxiliaryLiftFirstLongSlots U s t g L) (J K : StraightRow)
    (f : Fin J.length ↪ ↥Ref) (f' : Fin K.length ↪ ↥Ref)
    (hJ : AuxiliaryLiftFirstRowReadsSlot U s t g L i J f)
    (hK : AuxiliaryLiftFirstRowReadsSlot U s t g L i K f') :
    J.tiles.image (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) =
      K.tiles.image (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) := by
  let code := auxiliaryContactReferenceTile U s
  let project := projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂
  have read (A : StraightRow) (a : Fin A.length ↪ ↥Ref)
      (ha : ∀ k, code (a k) = project (A.tile k.val)) :
      (A.tiles.image project : Set Tiles) = Set.range (fun i => code (a i)) := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_image, StraightRow.tiles, Finset.mem_range, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hq⟩
      exact ⟨⟨j, hj⟩, (ha ⟨j, hj⟩).trans hq⟩
    · rintro ⟨j, rfl⟩
      exact ⟨A.tile j.val, ⟨j.val, j.isLt, rfl⟩, (ha j).symm⟩
  apply Finset.coe_injective
  rw [read J f hJ.2.2, read K f' hK.2.2]
  have hr := hJ.2.1.symm.trans hK.2.1
  ext q
  constructor
  · rintro ⟨j, rfl⟩
    have hmem : (f j).val ∈ Set.range (fun k => (f' k).val) := hr ▸ Set.mem_range_self j
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, congrArg code (Subtype.ext hk)⟩
  · rintro ⟨k, rfl⟩
    have hmem : (f' k).val ∈ Set.range (fun j => (f j).val) := hr.symm ▸ Set.mem_range_self k
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j, congrArg code (Subtype.ext hj)⟩

private theorem stackEnlargement_eq_of_completeRows {I : Type} [Fintype I]
    (S : InterfaceMatchingSector) (T : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
    (J K : I → StraightRow) (L R : ℝ)
    (hJ : ∀ i, L ≤ (J i).length) (hK : ∀ i, L ≤ (K i).length)
    (hJφ : ∀ i, ((J i).tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hKφ : ∀ i, ((K i).tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (htiles : ∀ i, (J i).tiles.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂) =
      (K i).tiles.image (projectPeriodicTile S.n S.Θ₁ S.Θ₂)) :
    let φ := surfacePlaquetteImage (auxiliaryReference S)
    periodicStackEnlargement S.n S.Θ₁ S.Θ₂ φ T (fun i => .inr (J i)) L R =
      periodicStackEnlargement S.n S.Θ₁ S.Θ₂ φ T (fun i => .inr (K i)) L R := by
  intro φ
  let pieces (A : I → StraightRow) : I → StackCoverPiece := fun i => .inr (A i)
  have all (A : I → StraightRow) (hA : ∀ i, L ≤ (A i).length) :
      retainedRows (pieces A) L = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro i _
    exact hA i
  have read (A : I → StraightRow) (hA : ∀ i, L ≤ (A i).length) :
      (⋃ j : ↥(retainedRows (pieces A) L),
        projectedTube S.n S.Θ₁ S.Θ₂ φ (retainedRow (pieces A) L j) R) =
      ⋃ i : I, projectedTube S.n S.Θ₁ S.Θ₂ φ (A i) R := by
    have hrow (j : ↥(retainedRows (pieces A) L)) : retainedRow (pieces A) L j = A j.val :=
      (Sum.inr.inj (retainedRow_piece (pieces A) L j)).symm
    ext q
    simp only [Set.mem_iUnion, hrow]
    exact ⟨fun ⟨j, hq⟩ => ⟨j.val, hq⟩,
      fun ⟨i, hq⟩ => ⟨⟨i, by rw [all A hA]; exact Finset.mem_univ i⟩, hq⟩⟩
  have htube (i : I) :=
    auxiliaryReference_projectedTube_eq_of_tileImage_eq S (J i) (K i) R
      (hJφ i) (hKφ i) (htiles i)
  have hrema : periodicRowRemainder S.n S.Θ₁ S.Θ₂ T (pieces J) L =
      periodicRowRemainder S.n S.Θ₁ S.Θ₂ T (pieces K) L := by
    unfold periodicRowRemainder
    rw [all J hJ, all K hK]
    have hmem (i : I) (q : PeriodicTile S.n S.Θ₁ S.Θ₂) :
        q ∈ projectedPieceTiles S.n S.Θ₁ S.Θ₂ (pieces J i) ↔
          q ∈ projectedPieceTiles S.n S.Θ₁ S.Θ₂ (pieces K i) := by
      simpa only [projectedPieceTiles, pieces, Finset.mem_image] using Finset.ext_iff.mp (htiles i) q
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, hmem]
  change periodicStackEnlargement S.n S.Θ₁ S.Θ₂ φ T (pieces J) L R =
    periodicStackEnlargement S.n S.Θ₁ S.Θ₂ φ T (pieces K) L R
  rw [periodicStackEnlargement, periodicStackEnlargement, read J hJ, read K hK, hrema,
    show (⋃ i : I, projectedTube S.n S.Θ₁ S.Θ₂ φ (J i) R) =
      ⋃ i : I, projectedTube S.n S.Θ₁ S.Θ₂ φ (K i) R from congrArg Set.iUnion (funext htube)]

/-- Any two straight lifts enumerating the actual retained slots give the
same low-cost contact window. This uses projected tiles to compare their
tubes, including winding rows (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstLowCostWindow_unique (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) (L : ℕ) (R : ℝ)
    (Q D : Finset (U.family.Plaquette (some s))) (hQ : Q ⊆ Ref) (hD : D ⊆ Ref)
    (hq : AuxiliaryLiftFirstLowCostWindow U s t g L R Q)
    (hd : AuxiliaryLiftFirstLowCostWindow U s t g L R D) :
    Q = D := by
  let I := AuxiliaryLiftFirstLongSlots U s t g L
  obtain ⟨hI, J, f, hJ, he⟩ := hq
  obtain ⟨hI', K, f', hK, he'⟩ := hd
  have hi : hI' = hI := Subsingleton.elim _ _
  subst hI'
  let : Fintype I := hI
  have long (A : I → StraightRow) (a : ∀ i, Fin (A i).length ↪ ↥Ref)
      (hA : ∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (A i) (a i)) :
      ∀ i, (L : ℝ) ≤ (A i).length := by
    intro i
    exact_mod_cast (hA i).1.symm ▸ i.2.2.property
  have hs := stackEnlargement_eq_of_completeRows S₀ (auxiliaryLiftFirstGasPatternTiles U s t g)
    J K L R (long J f (fun i => (hJ i).1)) (long K f' (fun i => (hK i).1))
    (fun i => (hJ i).2.1) (fun i => (hK i).2.1)
    (fun i => slotReadout_tiles U s t g L i (J i) (K i) (f i) (f' i) (hJ i).1 (hK i).1)
  have hmap : (Q.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) =
      (D.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) :=
    Finset.coe_injective (he.trans (hs.trans he'.symm))
  have hsub := Finset.map_injective _ hmap
  ext q
  constructor
  · intro h
    have h' : (⟨q, hQ h⟩ : ↥Ref) ∈ Q.subtype (· ∈ Ref) := Finset.mem_subtype.mpr h
    rw [hsub] at h'
    exact Finset.mem_subtype.mp h'
  · intro h
    have h' : (⟨q, hD h⟩ : ↥Ref) ∈ D.subtype (· ∈ Ref) := Finset.mem_subtype.mpr h
    rw [← hsub] at h'
    exact Finset.mem_subtype.mp h'

end TiltedIsing.Impl.RG

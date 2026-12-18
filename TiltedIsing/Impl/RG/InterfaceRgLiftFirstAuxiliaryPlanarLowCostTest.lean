-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnlargement
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarRowTiles
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedCopy
import TiltedIsing.Impl.RG.HmsosRgGeometricLift

/-! # The exact low-cost enlargement test for paired configurations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem periodicStack_eq_of_rowShift (S : InterfaceMatchingSector) {I : Type} [Fintype I]
    (A : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) (J : I → StraightRow)
    (d : I → HexCoord) (hd : ∀ i, d i ∈ diagonalLattice S.n S.Θ₁ S.Θ₂)
    (L R : ℝ) (hL : ∀ i, L ≤ (J i).length) :
    periodicStackEnlargement S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S))
      A (fun i => .inr (translatedRow (d i) (J i))) L R =
    periodicStackEnlargement S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S))
      A (fun i => .inr (J i)) L R := by
  let P : I → StackCoverPiece := fun i => .inr (J i)
  let P' : I → StackCoverPiece := fun i => .inr (translatedRow (d i) (J i))
  have hP : retainedRows P L = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hL i)
  have hP' : retainedRows P' L = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hL i)
  have row (i : ↥(retainedRows P L)) : retainedRow P L i = J i.val :=
    (Sum.inr.inj (retainedRow_piece P L i)).symm
  have row' (i : ↥(retainedRows P' L)) : retainedRow P' L i = translatedRow (d i.val) (J i.val) :=
    (Sum.inr.inj (retainedRow_piece P' L i)).symm
  let F (K : StraightRow) := projectedTube S.n S.Θ₁ S.Θ₂
    (surfacePlaquetteImage (auxiliaryReference S)) K R
  have tube : (⋃ i : ↥(retainedRows P' L), F (retainedRow P' L i)) =
      ⋃ i : ↥(retainedRows P L), F (retainedRow P L i) := by
    ext e
    simp only [Set.mem_iUnion, row, row', F, auxiliaryLiftFirst_projectedTube_eq_of_periodTranslate S (hd _)]
    constructor
    · rintro ⟨i, he⟩
      exact ⟨⟨i.val, by rw [hP]; exact Finset.mem_univ _⟩, he⟩
    · rintro ⟨i, he⟩
      exact ⟨⟨i.val, by rw [hP']; exact Finset.mem_univ _⟩, he⟩
  have pieces (i : I) : projectedPieceTiles S.n S.Θ₁ S.Θ₂ (P' i) =
      projectedPieceTiles S.n S.Θ₁ S.Θ₂ (P i) := by
    simp only [P', P, projectedPieceTiles, StraightRow.tiles, Finset.image_image]
    have code (k : ℕ) :
        projectPeriodicTile S.n S.Θ₁ S.Θ₂ ((translatedRow (d i) (J i)).tile k) =
          projectPeriodicTile S.n S.Θ₁ S.Θ₂ ((J i).tile k) := by
      rw [translatedRow_tile]
      exact projectPeriodicTile_translate_period (d i) (hd i) ((J i).tile k) rfl
    have hlen : (translatedRow (d i) (J i)).length = (J i).length := rfl
    ext v
    simp only [Finset.mem_image, Function.comp_apply, code, hlen]
  have rem : periodicRowRemainder S.n S.Θ₁ S.Θ₂ A P' L =
      periodicRowRemainder S.n S.Θ₁ S.Θ₂ A P L := by
    rw [periodicRowRemainder, periodicRowRemainder, hP', hP]
    simp only [pieces]
  change (⋃ i : ↥(retainedRows P' L), F (retainedRow P' L i)) ∪ _ =
    (⋃ i : ↥(retainedRows P L), F (retainedRow P L i)) ∪ _
  rw [tube, rem]

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S" => U.sectorEquiv s
local notation "n" => InterfaceMatchingSector.n S
local notation "a" => InterfaceMatchingSector.Θ₁ S
local notation "b" => InterfaceMatchingSector.Θ₂ S
local notation "Λ" => diagonalLattice n a b
local notation "π" => projectPeriodicTile n a b
local notation "G" => auxiliaryLiftFirstNormalizedGasData U s

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The actual low-cost cylindrical window and planar retained enlargement
-- pass the same test against the common embedded pattern. On success
-- their complete patterns agree under projection and the planar
-- enlargement stays on the selected sheet.
theorem auxiliaryLiftFirst_planarLowCost_test_of_slotEquiv_withSupport
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (ht : P.componentStabilizer root = ⊥)
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hT : (T : Set _) ⊆ φ.tiling)
    (hM : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hW : ∀ e ∈ T, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root)
    (hinj : Set.InjOn π (T : Set _))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (G t).Config) (w : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < ((G t).pattern g).card)
    (hraw : ((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern w).image π =
      auxiliaryLiftFirstGasPatternTiles U s t g)
    (hsub : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ Q)
    (E : AuxiliaryLiftFirstPlanarLongSlots U T t w L ≃ AuxiliaryLiftFirstLongSlots U s t g L)
    (hE : ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
      let k := E j
      cylOrientedFace (auxiliaryPeriodMap S) '' D =
        auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val ∧
      ∀ f ∈ D, IsWBond (P.liftComponent root) f.1) :
    let A := π '' auxiliaryLiftFirstPlanarRetainedEnlargement U T t w L R
    let B := (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g : Set _)
    ((A ⊆ (Q : Set _) ↔ B ⊆ (Q : Set _)) ∧ (A ⊆ (Q : Set _) → A = B)) ∧
      (A ⊆ (Q : Set _) → ∀ e ∈ auxiliaryLiftFirstPlanarRetainedEnlargement U T t w L R,
        e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root) := by
  intro A B
  let I := AuxiliaryLiftFirstLongSlots U s t g L
  let F := (auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern w
  let raw := auxiliaryLiftFirstGasPatternTiles U s t g
  obtain ⟨hI, J, f, hJ, hwin⟩ :=
    (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec.2.2.2 hlow
  let : Fintype I := hI
  have hcard (j : I) : L ≤ (J j).length := (hJ j).1.1.symm ▸ j.2.2.property
  have hbase (j : I) (k : Fin (J j).length) : π ((J j).tile k.val) ∈ Q := by
    rw [← (hJ j).1.2.2 k]
    have hf : (f j k).val ∈ (G t).pattern g := by
      have hs : (f j k).val ∈ auxiliaryOldIncidenceContact U s ''
          auxiliaryLiftFirstRetainedSlot j.1.val.val j.2.1 j.2.2.val := by
        rw [(hJ j).1.2.1]
        exact Set.mem_range_self k
      obtain ⟨z, hz, he⟩ := hs
      rw [← he]
      apply Finset.mem_biUnion.mpr
      refine ⟨.inl j.1.val, Finset.mem_preimage.mp j.1.property, ?_⟩
      exact Finset.mem_image_of_mem _ (auxiliaryLiftFirst_retainedOwnerFaces_subset_expanded
        j.1.val.val j.2.1 hz.1)
    exact hsub (Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hf))
  choose d hd hcode hsheet using fun j : I =>
    auxiliaryLiftFirst_row_has_periodTranslate_in_component P hP root Q hQ (J j)
      (by have := hcard j; omega) (hbase j)
  let J' (j : I) := translatedRow (d j) (J j)
  have read (j : I) : ((J' j).tiles : Set _) =
      auxiliaryLiftFirstPlanarSlotTiles U T t w L (E.symm j) := by
    have keep := hE (E.symm j)
    let V (k : I) := auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val
    have hp := keep.1.trans (congrArg V (E.apply_symm_apply j))
    have rowReads : AuxiliaryLiftFirstRowReadsSlot U s t g L j (J' j) (f j) :=
      ⟨(hJ j).1.1, (hJ j).1.2.1, fun k => ((hJ j).1.2.2 k).trans (hcode j k).symm⟩
    exact auxiliaryLiftFirst_rowTiles_eq_planarRetainedFaces U s P root ht t g L j (J' j) (f j)
      rowReads (hsheet j) _ hp keep.2
  have hlen (j : I) : (L : ℝ) ≤ (J' j).length := by exact_mod_cast hcard j
  have he := auxiliaryLiftFirst_planarRetainedEnlargement_eq_stack U T t w L E.symm J' R hlen read
  have hF : F ⊆ T := by
    intro e he
    change e ∈ (auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern w at he
    simp only [GasData.pattern, Finset.mem_biUnion] at he
    obtain ⟨o, _, ho⟩ := he
    cases o with
    | inl B => exact (Finset.filter_subset _ _) ho
    | inr m => exact (Finset.filter_subset _ _) ho
  have hrow (j : ↥(retainedRows (fun i => (Sum.inr (J' i) : StackCoverPiece)) L)) :
      (retainedRow (fun i => .inr (J' i)) L j).tiles ⊆ F := by
    have eq : retainedRow (fun i => .inr (J' i)) L j = J' j.val :=
      (Sum.inr.inj (retainedRow_piece _ _ j)).symm
    intro e he
    rw [eq] at he
    exact auxiliaryLiftFirst_planarSlotTiles_subset_pattern U T t w L hT (E.symm j.val)
      (read j.val ▸ (show e ∈ ((J' j.val).tiles : Set _) from he))
  have test := auxiliaryLiftFirst_planarStackEnlargement_test S P root Q hQ φ hφ F
    (fun _ he => hM (hF he)) (fun e he => hW e (hF he))
    (hraw.symm ▸ hsub) (hinj.mono hF) (fun i => .inr (J' i)) L R (by exact_mod_cast (show 0 < L by omega)) hR hrow
  have hB : B = periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S))
      (F.image π) (fun j => .inr (J' j)) L R := by
    rw [hraw, periodicStack_eq_of_rowShift S raw J d hd L R (fun i => by exact_mod_cast hcard i)]
    exact hwin
  constructor
  · simpa only [A, he, hB, F, PlanarFootprintReference.tiling] using test
  · intro hm e hmE
    let pieces : I → StackCoverPiece := fun i => .inr (J' i)
    rw [he] at hmE
    change e ∈ (⋃ j : ↥(retainedRows pieces L), straightTube φ.tiling (retainedRow pieces L j) R) ∪
      (rowRemainder F pieces L : Set _) at hmE
    rcases hmE with hmE | hmE
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hmE
      let K := retainedRow pieces L j
      have hpos : 0 < K.length := by
        have hpos' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
        exact_mod_cast hpos'.trans_le (retainedRow_length pieces L j)
      have hmem : K.tile 0 ∈ F := hrow j
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hpos, rfl⟩)
      have href : (K.tiles : Set _) ⊆ surfacePlaquetteImage φ.spin :=
        fun _ h => hT (hF (hrow j h))
      have hs : π '' straightTube φ.tiling K R ⊆ (Q : Set _) := by
        rintro _ ⟨v, hv, rfl⟩
        apply hm
        refine ⟨v, ?_, rfl⟩
        rw [he]
        exact Or.inl (Set.mem_iUnion.mpr ⟨j, hv⟩)
      have htest := auxiliaryLiftFirst_planarTube_test_of_reference_agreement P root Q hQ
        φ.spin φ.spin φ.isPerfectMatching φ.isPerfectMatching (fun _ _ => rfl)
        K hpos R hR href href (hW _ (hF hmem)).1
      exact (htest.2 hs).2 e hj
    · exact hW _ (hF (Finset.sdiff_subset hmE))

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- The actual low-cost cylindrical window and planar retained enlargement
-- pass the same test against the common embedded pattern. On success
-- their complete patterns agree under projection.
theorem auxiliaryLiftFirst_planarLowCost_test_of_slotEquiv
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (ht : P.componentStabilizer root = ⊥)
    (Q : Finset (PeriodicTile n a b)) (hQ : P.support = periodicPatternSupport n a b Q)
    (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hT : (T : Set _) ⊆ φ.tiling)
    (hM : (T : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S))
    (hW : ∀ e ∈ T, e.1 ∈ P.liftComponent root ∧ e.2 ∈ P.liftComponent root)
    (hinj : Set.InjOn π (T : Set _))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (G t).Config) (w : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config)
    (hlow : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < ((G t).pattern g).card)
    (hraw : ((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern w).image π =
      auxiliaryLiftFirstGasPatternTiles U s t g)
    (hsub : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ Q)
    (E : AuxiliaryLiftFirstPlanarLongSlots U T t w L ≃ AuxiliaryLiftFirstLongSlots U s t g L)
    (hE : ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
      let k := E j
      cylOrientedFace (auxiliaryPeriodMap S) '' D =
        auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val ∧
      ∀ f ∈ D, IsWBond (P.liftComponent root) f.1) :
    let A := π '' auxiliaryLiftFirstPlanarRetainedEnlargement U T t w L R
    let B := (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g : Set _)
    (A ⊆ (Q : Set _) ↔ B ⊆ (Q : Set _)) ∧ (A ⊆ (Q : Set _) → A = B) := by
  exact (auxiliaryLiftFirst_planarLowCost_test_of_slotEquiv_withSupport U s P root hP ht Q hQ
    φ T hφ hT hM hW hinj t β L hL R hR g w hlow hraw hsub E hE).1

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryGroupRemainder
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryConnectedRaw
public import TiltedIsing.Impl.Interface.InterfaceAuxiliaryWitnessConstant
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentation
import TiltedIsing.Impl.Lozenge.GeometryPeriodicBudgets
import TiltedIsing.Impl.Lozenge.GeometryPeriodicUniformClasses

import TiltedIsing.Impl.Lozenge.GeometryStackReindex

/-! # Six-class presentation of each revised low-cost enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

local instance liftFirstSixClassVertexDecidableEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

local instance liftFirstSixClassTileDecidableEq (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- The actual auxiliary enlargement of a valid low-cost marked group
has the six-class presentation, with the doubled history threshold in
its remainder bound (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstEnlargedWindow_sixClass_with_constant :
    ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (t β : ℝ) (_hβ : 0 < β)
      (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
      (_hg : IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov g)
      (_hvalid : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g),
      interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card →
      let W := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g
      ∀ root ∈ periodicPatternSupport (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W,
        ∃ p : PeriodicSixUnionPresentation (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ R
            (max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β)
            (interfaceAuxiliaryExceptionalConstant * R ^ 2 / L) W.card root,
          p.tiles = periodicTilePattern (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W ∧
            p.tiling = surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s)) ∧
            (∀ i, p.orientations i = (sixTubeClassPair i).2) ∧
            interfaceHistoryBudget β < (W.card : ℝ) ∧
            (p.remainder.card : ℝ) ≤
              (max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β) *
                ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card ∧
            (∑ i, ((periodicOrientedTiles (p.orientations i) (p.classes i)).card : ℝ)) ≤
              (interfaceAuxiliaryExceptionalConstant * R ^ 2 / L) * ((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card := by
  let Ce := Classical.choose exceptionalClasses_bound_of_length_sum.{0}
  obtain ⟨hCe, hbound⟩ := Classical.choose_spec exceptionalClasses_bound_of_length_sum.{0}
  intro C₀ U s h₃ t β hβ L hL R hR g hg hvalid hlow W root hroot
  let S := U.sectorEquiv s
  let D := auxiliaryLiftFirstNormalizedGasData U s t
  let Φ := surfacePlaquetteImage (auxiliaryReference S)
  let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g
  let ι := AuxiliaryLiftFirstLongSlots U s t g L
  have hQ := (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec
  obtain ⟨iFintype, J, codes, hrows, hW⟩ := hQ.2.2.2 hlow
  let : Fintype ι := iFintype
  let T := auxiliaryLiftFirstGasPatternTiles U s t g
  let pieces : ι → StackCoverPiece := fun i => .inr (J i)
  let I := ↥(retainedRows pieces (L : ℝ))
  let rows : I → StraightRow := retainedRow pieces L
  have htiles : (T : Set _) ⊆ projectPeriodicTile S.n S.Θ₁ S.Θ₂ '' Φ := by
    rw [auxiliaryReference_tileImage]
    exact auxiliaryLiftFirstGasPatternTiles_subset U s t g
  have hW' : (W : Set _) = periodicStackEnlargement S.n S.Θ₁ S.Θ₂ Φ T pieces L R := hW
  have hWφ := periodicStackEnlargement_subset_tiling S.n S.Θ₁ S.Θ₂ Φ T pieces L R htiles
  rw [← hW'] at hWφ
  have hrowsφ (i : I) : ((rows i).tiles : Set _) ⊆ Φ := by
    have he : rows i = J i.val := Sum.inr.inj (retainedRow_piece pieces L i).symm
    rw [he]
    exact (hrows i.val).2.1
  have hlen : (∑ i : I, ((rows i).length : ℝ)) ≤ 75 * T.card := by
    have hmass' := auxiliaryLiftFirst_retainedRowLength_le U s t g hvalid L hL J codes
      (fun i => (hrows i).1)
    have hsum : (∑ i : I, (rows i).length) ≤ ∑ i : ι, (J i).length := by
      calc
        _ = ∑ i ∈ retainedRows pieces (L : ℝ), (J i).length := by
          rw [← Finset.sum_coe_sort (retainedRows pieces (L : ℝ)) (fun i => (J i).length)]
          apply Finset.sum_congr rfl
          intro i _
          exact congrArg StraightRow.length (Sum.inr.inj (retainedRow_piece pieces L i).symm)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
    rw [auxiliaryLiftFirstGasPatternTiles_card]
    exact_mod_cast hsum.trans hmass'
  have hφ := auxiliaryMatchingSurface_perfect S
  let m := (S).planeMatching
  have hmatching (e : HexVertex × HexVertex) (he : e ∈ Φ) :
      m.val e.1 = edgeOrientation e.1 e.2 := by
    have he' : e ∈ surfacePlaquetteImage (matchingSurface m) := he
    rw [matchingSurface_image] at he'
    obtain ⟨x, rfl⟩ := he'
    change m.val (blackVertex x) = edgeOrientation (blackVertex x)
      (whiteVertex (honeycombNeighborCoord x (m.val (blackVertex x))))
    rw [edgeOrientation_blackNeighbor]
  let E := periodicRowRemainder S.n S.Θ₁ S.Θ₂ T pieces L
  let U' (i : Fin 6) := projectedTubeClassTiles S.n S.Θ₁ S.Θ₂ Φ rows (sixTubeClassPair i) R
  have hTc : (T.card : ℝ) ≤ W.card := by
    have hTW : T ⊆ W := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
      exact Finset.mem_map_of_mem _
        (Finset.mem_subtype.mpr (hQ.1 (Finset.mem_subtype.mp hr)))
    exact_mod_cast Finset.card_le_card hTW
  have hunion : W = Finset.univ.biUnion U' ∪ E := by
    apply Finset.coe_injective
    rw [hW', periodicStackEnlargement_class_decomposition]
    simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, U', E, rows]
  let f : Fin 3 × Fin 3 → ENNReal := fun p =>
    ({q ∈ (projectedTubeClassTiles S.n S.Θ₁ S.Θ₂ Φ rows p R : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) | q.2 = p.2}.encard : ENNReal)
  have hdiag (a : Fin 3) : f (a, a) = 0 := by
    simp [f, projectedTubeClassTiles, tubeClass_diagonal_empty]
  have hf (i : Fin 6) : f (sixTubeClassPair i) =
      (((U' i).filter fun q => q.2 = (sixTubeClassPair i).2).card : ENNReal) := by
    change ({q ∈ (U' i : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) | q.2 = (sixTubeClassPair i).2}.encard : ENNReal) = _
    rw [show {q ∈ (U' i : Set (PeriodicTile S.n S.Θ₁ S.Θ₂)) | q.2 = (sixTubeClassPair i).2} =
      (((U' i).filter fun q => q.2 = (sixTubeClassPair i).2) : Set _) by ext q; simp,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hexc : (∑ p : Fin 3 × Fin 3, f p) ≤ ENNReal.ofReal (Ce * 75 * R ^ 2 / L * T.card) :=
    (projectedTubeClass_exceptional_sum_le S.n S.Θ₁ S.Θ₂ Φ rows R).trans
      (hbound 75 T.card L R (by norm_num) (by positivity) hLp hR I Φ hφ rows hrowsφ
        (retainedRow_length pieces L) hlen)
  let X : ℝ := ∑ i : Fin 6, (((U' i).filter fun q => q.2 = (sixTubeClassPair i).2).card : ℝ)
  have hX : X ≤ Ce * 75 * R ^ 2 / L * T.card := by
    have hcast : ENNReal.ofReal X = ∑ p, f p := by
      rw [← sum_sixTubeClassPair f hdiag]
      dsimp only [X]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      simp only [hf, ENNReal.ofReal_natCast]
    rw [← hcast] at hexc
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hexc
  have hX' : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern S.n S.Θ₁ S.Θ₂ (U' i))).card : ℝ)) ≤ Ce * 75 * R ^ 2 / L * T.card := by
    apply le_trans _ hX
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast periodicOrientedTiles_tilePattern_card_le_positive S.n S.Θ₁ S.Θ₂ (sixTubeClassPair i).2 (U' i)
  let V : Finset (U.family.Plaquette (some s)) := Finset.univ.biUnion
    (fun i : ι => Finset.univ.image (fun k => (codes i k).val))
  have hV : (V : Set (U.family.Plaquette (some s))) = ⋃ i, Set.range (fun k => (codes i k).val) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact Set.mem_iUnion.mpr ⟨i, k, rfl⟩
    · intro hq
      obtain ⟨i, k, rfl⟩ := Set.mem_iUnion.mp hq
      exact Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hremContact := auxiliaryLiftFirstGas_remainder_le_of_rowReadout U s h₃ t g L J codes V
    (fun i => (hrows i).1) hV
  let E' := ((D.pattern g \ V).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)
  have hEsub : E ⊆ E' := by
    intro q hq
    have hsplit := Finset.mem_sdiff.mp hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hsplit.1
    refine Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_subtype.mp hp, ?_⟩))
    intro hv
    have hv' : p.val ∈ (V : Set (U.family.Plaquette (some s))) := hv
    obtain ⟨i, k, hk⟩ := Set.mem_iUnion.mp (hV ▸ hv')
    have hpk : codes i k = p := Subtype.ext hk
    have hi : i ∈ retainedRows pieces (L : ℝ) := by
      apply (mem_retainedRows_iff_exists pieces (L : ℝ) i).mpr
      refine ⟨J i, rfl, ?_⟩
      have hlong : L ≤ (J i).length := (hrows i).1.1.symm ▸ i.2.2.property
      exact_mod_cast hlong
    apply hsplit.2
    refine Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩
    change auxiliaryContactReferenceTile U s p ∈
      (J i).tiles.image (projectPeriodicTile (S).n (S).Θ₁ (S).Θ₂)
    rw [← hpk, (hrows i).1.2.2 k]
    exact Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩)
  have hrem : ((E.card : ℕ) : ℝ) ≤
      max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) * (D.pattern g).card / interfaceHistoryBudget β := by
    have hcard : E.card ≤ (D.pattern g \ V).card := by
      refine (Finset.card_le_card hEsub).trans ?_
      rw [Finset.card_map, Finset.card_subtype]
      exact Finset.card_filter_le _ _
    have hC : 0 ≤ max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) := by positivity
    have hcost : auxiliaryLiftFirstGasCost U s g ≤ (D.pattern g).card / interfaceHistoryBudget β :=
      (le_div_iff₀ (interfaceHistoryBudget_pos hβ)).mpr
        (by simpa only [mul_comm] using hlow.le)
    rw [mul_div_assoc]
    exact ((Nat.cast_le.mpr hcard).trans hremContact).trans (mul_le_mul_of_nonneg_left hcost hC)
  have hE : ((periodicTilePattern S.n S.Θ₁ S.Θ₂ E).card : ℝ) ≤
      (max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β) * ((D).pattern g).card := by
    have hc : ((periodicTilePattern S.n S.Θ₁ S.Θ₂ E).card : ℝ) ≤ E.card := by
      exact_mod_cast Finset.card_image_le (s := E) (f := periodicTileEdge S.n S.Θ₁ S.Θ₂)
    rw [div_mul_eq_mul_div]
    exact hc.trans hrem
  refine ⟨{
    tiles := periodicTilePattern S.n S.Θ₁ S.Θ₂ W
    classes := fun i => periodicTilePattern S.n S.Θ₁ S.Θ₂ (U' i)
    remainder := periodicTilePattern S.n S.Θ₁ S.Θ₂ E
    orientations := fun i => (sixTubeClassPair i).2
    matching := periodicTilePattern_matching S.n S.Θ₁ S.Θ₂ Φ hφ m hmatching W hWφ
    size_eq := periodicTilePattern_card S.n S.Θ₁ S.Θ₂ Φ hφ m hmatching W hWφ
    union_eq := by
      rw [hunion, periodicTilePattern_union, periodicTilePattern_biUnion]
      ext e
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tiling := Φ
    perfect := hφ
    periodic := m
    agreement := hmatching
    centers := fun i => projectedTubeClassCenters S.n S.Θ₁ S.Θ₂ rows (sixTubeClassPair i)
    subset_tiling := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a, ha, rfl⟩ := hWφ hq
      exact ⟨a, ha, (periodicTileEdge_project S.n S.Θ₁ S.Θ₂ a (hφ.1 a ha)).symm⟩
    connected := by
      rw [periodicTilePattern_support]
      exact auxiliaryLiftFirstGasEnlargedWindow_connected U s h₃ t β L hL R hR g hg
    rooted := by rw [periodicTilePattern_support]; exact hroot
    closure_eq := fun i => projectedTubeClass_support S.n S.Θ₁ S.Θ₂ Φ hφ m hmatching rows (sixTubeClassPair i) R
    remainder_le := by
      refine hE.trans ?_
      rw [← auxiliaryLiftFirstGasPatternTiles_card U s t g]
      exact mul_le_mul_of_nonneg_left hTc (div_nonneg (by positivity) (interfaceHistoryBudget_pos hβ).le)
    exceptional_le := hX'.trans (mul_le_mul_of_nonneg_left hTc (by positivity))
    }, rfl, rfl, fun _ => rfl, ?_, hE, ?_⟩
  · have hcard : W.card = Q.card := by
      change ((Q.subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)).card = _
      have hQr : Q ⊆ ref := hQ.2.1
      rw [Finset.card_map, Finset.card_subtype, Finset.filter_true_of_mem hQr]
    rw [hcard]
    exact auxiliaryLiftFirstEnlargedWindow_size_of_lowCost U s h₃ t β hβ L hL R hR g hg hlow
  · simpa only [T, auxiliaryLiftFirstGasPatternTiles_card, interfaceAuxiliaryExceptionalConstant, Ce] using hX'

end
end TiltedIsing.Impl.RG

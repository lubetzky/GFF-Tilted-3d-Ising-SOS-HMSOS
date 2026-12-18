-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorSixClass
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFatSize
import TiltedIsing.Impl.Lozenge.GeometryMarkedUnionPresentation
import TiltedIsing.Impl.Lozenge.GeometryMixedPresentation

/-! # Six-class presentation of a regrouped auxiliary fat term -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

local instance auxiliaryFatVertexDecidableEq {Λ : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex Λ) := Classical.decEq _

section ContactCoordinates

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "n₀" => InterfaceMatchingSector.n (U.sectorEquiv s)
local notation "a₀" => InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)
local notation "b₀" => InterfaceMatchingSector.Θ₂ (U.sectorEquiv s)
local notation "D" => auxiliaryNormalizedGasData U s 0
local notation "Φ" => surfacePlaquetteImage (auxiliaryReference S₀)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "contactTiles" => fun A : Finset (U.family.Plaquette (some s)) =>
  Finset.map (auxiliaryContactReferenceTile U s) (Finset.subtype (· ∈ Ref) A)
local notation "edges" => periodicTilePattern n₀ a₀ b₀

private theorem auxiliaryFatWindow_tiles_subset (A : Finset (U.family.Plaquette (some s))) :
    (contactTiles A : Set _) ⊆ projectPeriodicTile n₀ a₀ b₀ '' Φ := by
  rw [auxiliaryReference_tileImage]
  intro q hq
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hq
  exact auxiliaryContactReferenceTile_mem U s r

private theorem auxiliaryFatWindow_tiles_card (A : Finset (U.family.Plaquette (some s)))
    (hA : A ⊆ Ref) : (contactTiles A).card = A.card := by
  rw [Finset.card_map, ← Finset.card_map (f := Function.Embedding.subtype (· ∈ Ref)),
    Finset.subtype_map_of_mem hA]

end ContactCoordinates

/-- The nonzero fat terms of the actual regrouped auxiliary gas have a six-class
presentation. Only the raw sizes pay for the constituent remainder and exceptional
budgets. High-cost groups contribute their whole raw pattern to the remainder
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryGasFatFamily_sixClass_with_constant :
    ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
      (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ) (hβ : 1 < β)
      (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (t : ℝ)
      (F : Finset (auxiliaryNormalizedGasData U s t).Config)
      (hF : ValidFamily (auxiliaryNormalizedGasData U s t).ov F),
      let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
      let A := mixedFamilyPattern Q F
      let W := (A.subtype (· ∈ interfacePerturbedContactFaces U s
        (auxiliaryReference (U.sectorEquiv s)))).map (auxiliaryContactReferenceTile U s)
      let high := F.filter (fun g => (((auxiliaryNormalizedGasData U s 0).pattern g).card : ℝ) ≤
        interfaceHistoryBudget β * auxiliaryGasCost U s g)
      mixedComponents Q F = {F} →
      (∑ g ∈ high, (((auxiliaryNormalizedGasData U s 0).pattern g).card : ℝ)) < β ^ (-(1 / 10 : ℝ)) * (A.card : ℝ) →
      (auxiliaryNormalizedGasData U s t).absWeight (familyConfig F) ≠ 0 →
      interfaceHistoryBudget β < (W.card : ℝ) ∧
      ∀ root ∈ periodicPatternSupport (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W,
        ∃ p : PeriodicSixUnionPresentation (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ R
          (β ^ (-(1 / 10 : ℝ)) +
            max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β)
          (interfaceAuxiliaryExceptionalConstant * R ^ 2 / L) W.card root,
          p.tiles = periodicTilePattern (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W ∧
            p.tiling = surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s)) := by
  let C := interfaceAuxiliaryExceptionalConstant
  have hC : 0 < C := interfaceAuxiliaryExceptionalConstant_pos
  have hsingle := @auxiliaryGasEnlargedWindow_sixClass_with_constant
  intro C₀ U s h₃ β hβ L hL R hR t F hF Q A W high hblock hfat hweight
  let S := U.sectorEquiv s
  let D := auxiliaryNormalizedGasData U s 0
  let Φ := surfacePlaquetteImage (auxiliaryReference S)
  let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let contactTiles (A : Finset (U.family.Plaquette (some s))) :=
    (A.subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s)
  let H := auxiliaryNormalizedGasData U s t
  have hb : 0 < β := by linarith
  change H.absWeight (familyConfig F) ≠ 0 at hweight
  have hov : H.ov = (D).ov := by
    funext x y
    change (¬ Disjoint ((auxiliaryNormalizedGasData U s t).foot x)
      ((auxiliaryNormalizedGasData U s t).foot y)) =
      (¬ Disjoint ((D).foot x) ((D).foot y))
    rw [auxiliaryGas_foot_eq U s t 0]
  have hF₀ : ValidFamily (D).ov F := by rw [← hov]; exact hF
  have hvalid (g) (hg : g ∈ F) : (D).Valid g := by
    have hp := familyConfig_prod H.ov H.weight
      (fun _ _ hs => GasData.weight_add hs) H.weight_zero F hF
    have hw : H.weight (familyConfig F) ≠ 0 := by
      intro hz
      exact hweight (by simp [GasData.absWeight, hz])
    have hwg : H.weight g ≠ 0 := fun hz => hw (hp.trans (Finset.prod_eq_zero hg hz))
    have hv : H.Valid g := by
      by_contra h
      exact hwg (by simp [GasData.weight, h])
    exact hv
  have hQ := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1
  have hA : A ⊆ ref := by
    intro q hq
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp hq
    exact (hQ g).2.1 hg
  have hcard : W.card = A.card := auxiliaryFatWindow_tiles_card U s A hA
  obtain ⟨_, _, _, hsize⟩ :=
    auxiliaryGasFatFamily_size_and_lowCost U s h₃ β hβ L hL R hR F hF₀ hfat
  refine ⟨by simpa only [hcard] using hsize, ?_⟩
  have hFc : ((overlapGraph Q).induce (F : Set _)).Connected :=
    (mixedComponents_isOverlapPartition Q F).2.1 F
      (hblock.symm ▸ Finset.mem_singleton_self F) |>.2
  have hconn : ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce
      (periodicPatternSupport S.n S.Θ₁ S.Θ₂ W : Set _)).Connected :=
    auxiliaryContactWindowUnion_connected_of_overlap U s F Q hFc
      (fun g _ => (hQ g).2.1)
      (fun g hg => auxiliaryGasEnlargedWindow_connected U s h₃ β L hL R hR t g (hF.1 g hg))
  intro root hroot
  let m := (S).planeMatching
  have hφ := auxiliaryMatchingSurface_perfect S
  have hm (e : HexVertex × HexVertex) (he : e ∈ Φ) :
      m.val e.1 = edgeOrientation e.1 e.2 := by
    change e ∈ surfacePlaquetteImage (matchingSurface m) at he
    rw [matchingSurface_image] at he
    obtain ⟨x, rfl⟩ := he
    exact (edgeOrientation_blackNeighbor x (m.val (blackVertex x))).symm
  have hWφ := auxiliaryFatWindow_tiles_subset U s A
  let low := F.filter fun g => interfaceHistoryBudget β * auxiliaryGasCost U s g < ((D).pattern g).card
  let I := ↥low
  let V (j : I) := contactTiles (Q j.val)
  let raw (j : I) := ((D).pattern j.val).card
  let δ := max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β
  let κ := C * R ^ 2 / L
  let d := β ^ (-(1 / 10 : ℝ))
  have hp (j : I) :
      ∃ r, ∃ p : PeriodicSixUnionPresentation S.n S.Θ₁ S.Θ₂ R δ κ (V j).card r,
        p.tiles = periodicTilePattern S.n S.Θ₁ S.Θ₂ (V j) ∧ p.tiling = Φ ∧
        (∀ i, p.orientations i = (sixTubeClassPair i).2) ∧
        (p.remainder.card : ℝ) ≤ δ * raw j ∧
        (∑ i, ((periodicOrientedTiles (p.orientations i) (p.classes i)).card : ℝ)) ≤ κ * raw j := by
    obtain ⟨r⟩ := (auxiliaryGasEnlargedWindow_connected U s h₃ β L hL R hR t j.val
      (hF.1 j.val (Finset.mem_filter.mp j.property).1)).nonempty
    obtain ⟨p, htiles, htiling, ho, _, hrem, hexc⟩ :=
      hsingle U s h₃ β hb L hL R hR j.val
        (hF₀.1 j.val (Finset.mem_filter.mp j.property).1)
        (hvalid j.val (Finset.mem_filter.mp j.property).1)
        (Finset.mem_filter.mp j.property).2 r.val r.property
    exact ⟨r.val, p, htiles, htiling, ho, hrem, hexc⟩
  choose roots p hpW hpφ hpo hpE hpX using hp
  let G := periodicTilePattern S.n S.Θ₁ S.Θ₂ (contactTiles (high.biUnion (D).pattern))
  let E := G ∪ Finset.univ.biUnion (fun j => (p j).remainder)
  let P (i : Fin 6) := Finset.univ.biUnion fun j => (p j).classes i
  let Z (i : Fin 6) := Finset.univ.biUnion fun j => (p j).centers i
  have hunion : periodicTilePattern S.n S.Θ₁ S.Θ₂ W = (Finset.univ.biUnion P) ∪ E := by
    have hsplit : periodicTilePattern S.n S.Θ₁ S.Θ₂ W = (Finset.univ.biUnion fun j => (p j).tiles) ∪ G := by
      ext e
      simp only [W, A, Sos.EnlargedGas.mixedFamilyPattern, hpW, G, V, contactTiles, periodicTilePattern, Finset.mem_image,
        Finset.mem_map, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_union]
      constructor
      · rintro ⟨q, ⟨r, ⟨g, hg, hrg⟩, rfl⟩, rfl⟩
        by_cases h : (((D).pattern g).card : ℝ) ≤ interfaceHistoryBudget β * auxiliaryGasCost U s g
        · exact Or.inr ⟨_, ⟨r, ⟨g, Finset.mem_filter.mpr ⟨hg, h⟩, (hQ g).2.2.1 h ▸ hrg⟩, rfl⟩, rfl⟩
        · exact Or.inl ⟨⟨g, Finset.mem_filter.mpr ⟨hg, lt_of_not_ge h⟩⟩, _, ⟨r, hrg, rfl⟩, rfl⟩
      · rintro (⟨j, q, ⟨r, hr, rfl⟩, rfl⟩ | ⟨q, ⟨r, ⟨g, hg, hr⟩, rfl⟩, rfl⟩)
        · exact ⟨_, ⟨r, ⟨j.val, (Finset.mem_filter.mp j.property).1, hr⟩, rfl⟩, rfl⟩
        · exact ⟨_, ⟨r, ⟨g, (Finset.mem_filter.mp hg).1, (hQ g).1 hr⟩, rfl⟩, rfl⟩
    rw [hsplit]
    ext e
    have hu (j : I) : e ∈ (p j).tiles ↔ (∃ i, e ∈ (p j).classes i) ∨ e ∈ (p j).remainder := by
      rw [(p j).union_eq]
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    simp only [P, E, hu, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨j, ⟨i, hi⟩ | hj⟩ | hg)
      · exact Or.inl ⟨i, j, hi⟩
      · exact Or.inr (Or.inr ⟨j, hj⟩)
      · exact Or.inr (Or.inl hg)
    · rintro (⟨i, j, hi⟩ | hg | ⟨j, hj⟩)
      · exact Or.inl ⟨j, Or.inl ⟨i, hi⟩⟩
      · exact Or.inr hg
      · exact Or.inl ⟨j, Or.inr hj⟩
  have hclosure (i : Fin 6) : TorusPatterns.lozengePatternSupport (P i) =
      quotientTilingClosureSupport S.n S.Θ₁ S.Θ₂ Φ (flatTorusBallUnion S.n S.Θ₁ S.Θ₂ (Z i : Set _) R) := by
    have hcl (j : I) := (p j).closure_eq i
    change TorusPatterns.lozengePatternSupport (Finset.univ.biUnion fun j => (p j).classes i) = _
    rw [markedPatternSupport_biUnion S.n S.Θ₁ S.Θ₂]
    simp_rw [hcl, hpφ]
    change _ = quotientTilingClosureSupport S.n S.Θ₁ S.Θ₂ Φ
      (flatTorusBallUnion S.n S.Θ₁ S.Θ₂
        ((Finset.univ.biUnion fun j => (p j).centers i) : Set _) R)
    rw [flatTorusBallUnion_finite_biUnion, quotientTilingClosureSupport_finite_iUnion]
  have hraw : (∑ j : I, (raw j : ℝ)) ≤ 1 * (W.card : ℝ) := by
    rw [one_mul, hcard, Finset.sum_coe_sort low (fun g => (((D).pattern g).card : ℝ))]
    have hmass : (∑ g ∈ F, ((D).pattern g).card) ≤ A.card :=
      auxiliaryGasFamily_rawMass_le_enlargedCard U s h₃ β L hL R hR F hF₀
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (by exact_mod_cast hmass)
  have hG : (G.card : ℝ) ≤ d * (W.card : ℝ) := by
    rw [hcard]
    refine le_trans ?_ hfat.le
    have hc : G.card ≤ (high.biUnion (D).pattern).card := calc
      G.card ≤ (contactTiles (high.biUnion (D).pattern)).card := Finset.card_image_le
      _ ≤ _ := by rw [Finset.card_map, Finset.card_subtype]; exact Finset.card_filter_le _ _
    exact_mod_cast hc.trans Finset.card_biUnion_le
  have hδ : 0 ≤ δ := div_nonneg (by positivity) (interfaceHistoryBudget_pos hb).le
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨{
    tiles := periodicTilePattern S.n S.Θ₁ S.Θ₂ W
    classes := P
    remainder := E
    orientations := fun i => (sixTubeClassPair i).2
    matching := periodicTilePattern_matching S.n S.Θ₁ S.Θ₂ Φ hφ m hm W hWφ
    size_eq := periodicTilePattern_card S.n S.Θ₁ S.Θ₂ Φ hφ m hm W hWφ
    union_eq := by
      ext e
      have he := congrArg (fun A => e ∈ A) hunion
      simpa only [Finset.mem_union, Finset.mem_biUnion] using iff_of_eq he
    tiling := Φ
    perfect := hφ
    periodic := m
    agreement := hm
    centers := Z
    subset_tiling := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a, ha, rfl⟩ := hWφ hq
      exact ⟨a, ha, (periodicTileEdge_project S.n S.Θ₁ S.Θ₂ a (hφ.1 a ha)).symm⟩
    connected := by rw [periodicTilePattern_support]; exact hconn
    rooted := by rw [periodicTilePattern_support]; exact hroot
    closure_eq := hclosure
    remainder_le := by
      simpa only [one_mul] using markedRemainder_bound_of_sizeSum
        (fun j => (p j).remainder) G raw δ d 1 W.card hδ hpE hG hraw
    exceptional_le := by
      have hx (j : I) : (∑ i, ((periodicOrientedTiles (sixTubeClassPair i).2
          ((p j).classes i)).card : ℝ)) ≤ κ * raw j := by
        simpa only [← hpo j] using hpX j
      simpa only [one_mul] using markedClassExceptional_bound_of_sizeSum S.n S.Θ₁ S.Θ₂
        (fun j i => (p j).classes i) (fun i => (sixTubeClassPair i).2)
        raw κ 1 W.card hκ hx hraw
    }, rfl, rfl⟩

/-- The witness estimate admits an absolute constant. -/
theorem auxiliaryGasFatFamily_sixClass :
    ∃ C : ℝ, 0 < C ∧
      ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
        (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ) (hβ : 1 < β)
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (t : ℝ)
        (F : Finset (auxiliaryNormalizedGasData U s t).Config)
        (hF : ValidFamily (auxiliaryNormalizedGasData U s t).ov F),
        let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
        let A := mixedFamilyPattern Q F
        let W := (A.subtype (· ∈ interfacePerturbedContactFaces U s
          (auxiliaryReference (U.sectorEquiv s)))).map (auxiliaryContactReferenceTile U s)
        let high := F.filter (fun g => (((auxiliaryNormalizedGasData U s 0).pattern g).card : ℝ) ≤
          interfaceHistoryBudget β * auxiliaryGasCost U s g)
        mixedComponents Q F = {F} →
        (∑ g ∈ high, (((auxiliaryNormalizedGasData U s 0).pattern g).card : ℝ)) < β ^ (-(1 / 10 : ℝ)) * (A.card : ℝ) →
        (auxiliaryNormalizedGasData U s t).absWeight (familyConfig F) ≠ 0 →
        interfaceHistoryBudget β < (W.card : ℝ) ∧
        ∀ root ∈ periodicPatternSupport (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W,
          ∃ p : PeriodicSixUnionPresentation (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ R
            (β ^ (-(1 / 10 : ℝ)) +
              max (38 * (L : ℝ) + 3) (2 * (C₀ : ℝ)) / interfaceHistoryBudget β)
            (C * R ^ 2 / L) W.card root,
            p.tiles = periodicTilePattern (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ W ∧
              p.tiling = surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s)) :=
  ⟨interfaceAuxiliaryExceptionalConstant, interfaceAuxiliaryExceptionalConstant_pos,
    @auxiliaryGasFatFamily_sixClass_with_constant⟩

end
end TiltedIsing.Impl.RG

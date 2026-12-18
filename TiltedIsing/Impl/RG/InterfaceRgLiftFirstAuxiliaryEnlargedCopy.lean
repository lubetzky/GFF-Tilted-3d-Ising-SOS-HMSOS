-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedPolynomial
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowCopy
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargementTest
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowUniqueness
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCommonWindow

/-! # Exact enlarged tile patterns of the copied configurations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "M" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference M)
local notation "Tiles" => PeriodicTile (InterfaceMatchingSector.n M)
  (InterfaceMatchingSector.Θ₁ M) (InterfaceMatchingSector.Θ₂ M)

/-- The exact enlarged contact window, encoded in diagonal torus tiles. -/
def auxiliaryLiftFirstEnlargedTiles (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) : Finset Tiles :=
  ((auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g).subtype (· ∈ Ref)).map
    (auxiliaryContactReferenceTile U s)

private theorem mapStackEnlargement {A B : InterfaceMatchingSector} (h : A = B)
    {I : Type} [Fintype I] (P : Finset (PeriodicTile A.n A.Θ₁ A.Θ₂))
    (J : I → StraightRow) (L R : ℝ) :
    let e := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) h)).toEmbedding
    e '' periodicStackEnlargement A.n A.Θ₁ A.Θ₂ (surfacePlaquetteImage (auxiliaryReference A))
        P (fun i => .inr (J i)) L R =
      periodicStackEnlargement B.n B.Θ₁ B.Θ₂ (surfacePlaquetteImage (auxiliaryReference B))
        (P.map e) (fun i => .inr (J i)) L R := by
  subst B
  change id '' _ = periodicStackEnlargement A.n A.Θ₁ A.Θ₂
    (surfacePlaquetteImage (auxiliaryReference A)) (P.map (Function.Embedding.refl _)) _ L R
  rw [Finset.map_refl, Set.image_id]

private theorem mapMatchingTiles {A B : InterfaceMatchingSector} (h : A = B) :
    (canonicalMatchingTiles A.matching).map
      (Equiv.cast (congrArg (fun S : InterfaceMatchingSector => PeriodicTile S.n S.Θ₁ S.Θ₂) h)).toEmbedding =
    canonicalMatchingTiles B.matching := by
  subst B
  exact Finset.map_refl

private theorem rowReference_and_injective (J : StraightRow) (f : Fin J.length ↪ ↥Ref)
    (hf : ∀ k, auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile (M).n (M).Θ₁ (M).Θ₂ (J.tile k.val)) :
    (J.tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference M) ∧
      Set.InjOn (projectPeriodicTile (M).n (M).Θ₁ (M).Θ₂) (J.tiles : Set _) := by
  refine ⟨auxiliaryProjectedRow_subset_reference M J
    (fun k => hf k ▸ auxiliaryContactReferenceTile_mem U s (f k)), ?_⟩
  rintro e he e' he' h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
  let a' : Fin J.length := ⟨a, Finset.mem_range.mp ha⟩
  let b' : Fin J.length := ⟨b, Finset.mem_range.mp hb⟩
  have heq := f.injective ((auxiliaryContactReferenceTile U s).injective
    ((hf a').trans (h.trans (hf b').symm)))
  exact congrArg (fun k : Fin J.length => J.tile k.val) heq

/-- Exact enlargement transport for the complete rows of the actual copy,
including the unchanged high-cost pattern. -/
theorem auxiliaryLiftFirstEnlargedTiles_eq_of_copiedRows
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (matching : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (P : Finset Tiles) (hM : P ⊆ canonicalMatchingTiles (M).matching)
    (hN : P ⊆ canonicalMatchingTiles matching)
    (hW : auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g ⊆ P) :
    let N₀ := interfaceMatchingSectorOf (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching
    let s' := U.sectorEquiv.symm N₀
    let h := (U.sectorEquiv.apply_symm_apply N₀).symm
    let p := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) h)).toEmbedding
    ∀ g' : (auxiliaryLiftFirstNormalizedGasData U s' t).Config,
      auxiliaryLiftFirstGasPatternTiles U s' t g' = (auxiliaryLiftFirstGasPatternTiles U s t g).map p →
      auxiliaryLiftFirstGasCost U s' g' = auxiliaryLiftFirstGasCost U s g →
      (∃ E : AuxiliaryLiftFirstLongSlots U s t g L ≃ AuxiliaryLiftFirstLongSlots U s' t g' L,
        ∀ i (J : StraightRow) (f : Fin J.length ↪ ↥Ref),
          AuxiliaryLiftFirstRowReadsSlot U s t g L i J f →
          ∃ f' : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s'
              (auxiliaryReference (U.sectorEquiv s'))),
            AuxiliaryLiftFirstRowReadsSlot U s' t g' L (E i) J f') →
      auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR g' =
        (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g).map p := by
  intro N₀ s' h p g' htiles hcost rows
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let G' := auxiliaryLiftFirstNormalizedGasData U s' t
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g
  let Q' := auxiliaryLiftFirstEnlargedWindow U s' t β L hL R hR g'
  let T := auxiliaryLiftFirstGasPatternTiles U s t g
  have spec := (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec
  have spec' := (auxiliaryLiftFirstGas_exists_enlargedWindow U s' t β g' L hL R hR).choose_spec
  have hcard : (G'.pattern g').card = (G.pattern g).card := by
    exact (auxiliaryLiftFirstGasPatternTiles_card U s' t g').symm.trans
      ((congrArg Finset.card htiles).trans
        ((Finset.card_map (f := p)).trans (auxiliaryLiftFirstGasPatternTiles_card U s t g)))
  by_cases high : (G.pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g
  · have high' : (G'.pattern g').card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s' g' := by
      rw [hcard, hcost]
      exact high
    change (Q'.subtype _).map _ = ((Q.subtype _).map _).map p
    have eq : Q = G.pattern g := spec.2.2.1 high
    have eq' : Q' = G'.pattern g' := spec'.2.2.1 high'
    rw [eq', eq]
    exact htiles
  · have low : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < (G.pattern g).card :=
      lt_of_not_ge high
    have low' : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s' g' < (G'.pattern g').card := by
      rw [hcard, hcost]
      exact low
    obtain ⟨E, hE⟩ := rows
    obtain ⟨hI, J, f, hJ, he⟩ := spec.2.2.2 low
    let I := AuxiliaryLiftFirstLongSlots U s t g L
    let K := AuxiliaryLiftFirstLongSlots U s' t g' L
    let : Fintype I := hI
    let hK : Fintype K := Fintype.ofEquiv I E
    let : Fintype K := hK
    let J' (k : K) := J (E.symm k)
    have hlong (i : I) : (L : ℝ) ≤ (J i).length := by
      exact_mod_cast (hJ i).1.1.symm ▸ i.2.2.property
    have dest (k : K) := hE (E.symm k) (J' k) (f (E.symm k)) (hJ (E.symm k)).1
    have dest' (k : K) :
        ∃ f', AuxiliaryLiftFirstRowReadsSlot U s' t g' L k (J' k) f' := by
      simpa only [Equiv.apply_symm_apply] using dest k
    choose f' hf' using dest'
    have hsource : (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g : Set Tiles) =
        periodicStackEnlargement (M).n (M).Θ₁ (M).Θ₂
          (surfacePlaquetteImage (auxiliaryReference M)) T (fun i => .inr (J i)) L R := he
    have hsub : periodicStackEnlargement (M).n (M).Θ₁ (M).Θ₂
      (surfacePlaquetteImage (auxiliaryReference M)) T (fun i => .inr (J i)) L R ⊆ (P : Set _) :=
      hsource ▸ (show (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g : Set Tiles) ⊆ (P : Set Tiles) from hW)
    have hgeom := auxiliaryLiftFirstStackEnlargement_eq_of_subset (M).localEmbedding
      (M).matching matching P T hM hN (fun i => .inr (J i)) L R hsub
    have hre := liftFirstStackEnlargement_reindex (surfacePlaquetteImage (auxiliaryReference N₀))
      T E J L R hlong
    have hcast := mapStackEnlargement h T J' L R
    have hmap : (↑((auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g).map p) : Set _) =
        periodicStackEnlargement (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂
          (surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s')))
          (auxiliaryLiftFirstGasPatternTiles U s' t g') (fun k => .inr (J' k)) L R := by
      refine (Finset.coe_map p _).trans ?_
      have hraw : T.map p = auxiliaryLiftFirstGasPatternTiles U s' t g' := htiles.symm
      exact (congrArg (Set.image p) (hsource.trans (hgeom.trans hre))).trans
        (hcast.trans (congrArg (fun A => periodicStackEnlargement
          (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂
          (surfacePlaquetteImage (auxiliaryReference (U.sectorEquiv s')))
          A (fun k => .inr (J' k)) L R) hraw))
    have hTarget : (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g).map p ⊆
        canonicalMatchingTiles (U.sectorEquiv s').matching := by
      have hm : (canonicalMatchingTiles matching).map p =
          canonicalMatchingTiles (U.sectorEquiv s').matching := mapMatchingTiles h
      exact hm ▸ Finset.map_subset_map.mpr (hW.trans hN)
    obtain ⟨D, hD, hcode, _⟩ :=
      (auxiliaryLiftFirstGas_contactWindow_of_tiles U s' t g' _ hTarget).exists
    let coeTarget (F : Finset (PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁
        (U.sectorEquiv s').Θ₂)) : Set (PeriodicTile (U.sectorEquiv s').n
          (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂) := ↑F
    have hwindow : AuxiliaryLiftFirstLowCostWindow U s' t g' L R D :=
      ⟨hK, J', f', fun k => ⟨hf' k, rowReference_and_injective U s' (J' k) (f' k) (hf' k).2.2⟩,
        (congrArg coeTarget hcode).trans hmap⟩
    have heq : Q' = D := auxiliaryLiftFirstLowCostWindow_unique U s' t g' L R Q' D
      spec'.2.1 hD (spec'.2.2.2 low') hwindow
    change (Q'.subtype _).map _ = _
    rw [heq]
    exact hcode

/-- The raw tile pattern is contained in the actual enlarged pattern. -/
theorem auxiliaryLiftFirstGasPatternTiles_subset_enlarged (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    auxiliaryLiftFirstGasPatternTiles U s t g ⊆ auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g := by
  have h := (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec.1
  apply Finset.map_subset_map.mpr
  intro q hq
  exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hq))

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). The common
-- connected tile window contains the actual enlarged pattern. The
-- copied configuration has the same raw and enlarged tile patterns,
-- weight, cost and raw overlap connectivity.
theorem auxiliaryLiftFirstGas_config_copy_on_enlargedWindow
    (h₃ : AuxiliarySectorVerticalActive M) (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g)
    (matching : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (W : Finset Tiles) (hM : W ⊆ canonicalMatchingTiles (M).matching)
    (hN : W ⊆ canonicalMatchingTiles matching)
    (hW : auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g ⊆ W)
    (hc : ((honeycombTorus (M).n (M).Θ₁ (M).Θ₂).induce
      (periodicPatternSupport (M).n (M).Θ₁ (M).Θ₂ W : Set _)).Connected) :
    let N₀ := interfaceMatchingSectorOf (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching
    let s' := U.sectorEquiv.symm N₀
    let p := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let G' := auxiliaryLiftFirstNormalizedGasData U s' t
    ∃ e : ↥g.support ↪ G'.Obj,
      let g' := (g.subtypeDomain (· ∈ g.support)).embDomain e
      G'.Valid g' ∧ G'.weight g' = G.weight g ∧
        auxiliaryLiftFirstGasPatternTiles U s' t g' = (auxiliaryLiftFirstGasPatternTiles U s t g).map p ∧
        auxiliaryLiftFirstGasCost U s' g' = auxiliaryLiftFirstGasCost U s g ∧
        (IsGroup G.ov g → IsGroup G'.ov g') ∧
        auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR g' =
          (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g).map p := by
  intro N₀ s' p G G'
  obtain ⟨P, hPW, hPM, hPN⟩ := auxiliaryCommonWindow_partialMatching (M).localEmbedding
    (M).matching matching W hM hN
  have hconn : ((quotientHoneycomb _).induce P.support).Connected := hPW.symm ▸ hc
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨r, hr⟩ := quotientHex_surjective _ v.val
  let root : P.liftSupport := ⟨r, show quotientHex _ r ∈ P.support from hr.symm ▸ v.property⟩
  have hraw := (auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s t β L hL R hR g).trans hW
  have hWin : (periodicPatternSupport (M).n (M).Θ₁ (M).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support := by
    rw [hPW]
    intro x hx
    obtain ⟨p, hp, hxp⟩ := (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mp hx
    exact (Lozenge.mem_periodicPatternSupport_iff _ _ _ _ _).mpr ⟨p, hraw hp, hxp⟩
  obtain ⟨e, hv, hw, ht, hcost, hg', rows⟩ :=
    auxiliaryLiftFirstGas_config_copy_with_longRows U s h₃ t g hg P hconn root hPM hWin matching
      (hraw.trans hN) hPN 0
  refine ⟨e, hv, hw, ht, hcost, hg', ?_⟩
  exact auxiliaryLiftFirstEnlargedTiles_eq_of_copiedRows U s t β L hL R hR g matching W hM hN hW
    _ ht hcost (rows L (by omega))

end
end TiltedIsing.Impl.RG

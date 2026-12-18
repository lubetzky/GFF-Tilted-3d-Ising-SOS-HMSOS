-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryConnectedRaw
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientCoordinates
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompletion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternCoordinates

/-! # Signed completion in revised matching-tile coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Match" => canonicalMatchingTiles (InterfaceMatchingSector.matching (U.sectorEquiv s))
local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

/-- The active signed coefficient in the tile coordinates of its own matching
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryLiftFirstActiveTileCoefficient
    (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Tile) : ℝ :=
  if hP : P ⊆ Match then
    auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨P, hP⟩).val
  else 0

/-- The active auxiliary primitive is a finite signed sum over collections of
tile subsets of its matching whose covered triangles are pairwise disjoint
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_finiteTilePatternSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let S := U.sectorEquiv s
      let A : Finset (Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) :=
        ((canonicalMatchingTiles S.matching).powerset.powerset).filter
        (fun (F : Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) =>
          (F : Set (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))).PairwiseDisjoint
          (periodicPatternSupport S.n S.Θ₁ S.Θ₂))
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (A.sum fun F => F.prod (auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_enlargedContactPolynomial_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s hS β L hL R hR S A
  rw [ht₀ t ht s hS β L hL R hR]
  apply congrArg ENNReal.ofReal
  let contact := U.family.Plaquette (some s)
  let tile := PeriodicTile S.n S.Θ₁ S.Θ₂
  let reference := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let matching := canonicalMatchingTiles S.matching
  let support := periodicPatternSupport S.n S.Θ₁ S.Θ₂
  let E := auxiliaryReferencePatternTileEquiv U s
  let j : {P : Finset contact // P ⊆ reference} ↪ Finset tile :=
    E.toEmbedding.trans (Function.Embedding.subtype _)
  let k : {P : Finset tile // P ⊆ matching} ↪ Finset contact :=
    E.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let C : Finset (PatternCollection contact) := ((reference).powerset.powerset).subtype
    (fun (F : Finset (Finset contact)) => (F : Set (Finset contact)).Pairwise Disjoint)
  let c := auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR
  let d := auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t
  let supportedContact (F : Finset (Finset contact)) := F.subtype (· ⊆ reference)
  let supportedTile (F : Finset (Finset tile)) := F.subtype (· ⊆ matching)
  have hc (F : PatternCollection contact) (hF : F ∈ C) :
      ∀ P ∈ F.val, P ⊆ reference := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_subtype.mp hF) hP)
  have hd (F : Finset (Finset tile)) (hF : F ∈ A) :
      ∀ P ∈ F, P ⊆ matching := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1 hP)
  have hj (P Q : {P : Finset contact // P ⊆ reference}) :
      Disjoint (support (j P)) (support (j Q)) ↔ Disjoint P.val Q.val :=
    auxiliaryReferencePatternTileEquiv_supportDisjoint_iff U s P Q
  have hk (P Q : {P : Finset tile // P ⊆ matching}) :
      Disjoint (k P) (k Q) ↔ Disjoint (support P.val) (support Q.val) := by
    have h := (hj (E.symm P) (E.symm Q)).symm
    change Disjoint (k P) (k Q) ↔ _ at h
    simpa only [j, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.subtype_apply, Equiv.apply_symm_apply] using h
  have hread (P : {P : Finset contact // P ⊆ reference}) : d (j P) = c P.val := by
    have hp : j P ⊆ canonicalMatchingTiles (U.sectorEquiv s).matching := (E P).property
    unfold d auxiliaryLiftFirstActiveTileCoefficient
    rw [dite_eq_left hp]
    change c ((E.symm (E P)).val) = c P.val
    rw [Equiv.symm_apply_apply]
  let encode (F : PatternCollection contact) := (supportedContact F.val).map j
  let decode (F : Finset (Finset tile)) (hF : F ∈ A) : PatternCollection contact :=
    ⟨(supportedTile F).map k, by
      intro P hP Q hQ hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hP
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hQ
      exact (hk a b).mpr ((Finset.mem_filter.mp hF).2
        (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
        (fun h => hne (congrArg k (Subtype.ext h))))⟩
  change (∑ F ∈ C, ∏ P : F.val, c P.val) = ∑ F ∈ A, ∏ P ∈ F, d P
  refine Finset.sum_bij' (fun F _ => encode F) decode ?_ ?_ ?_ ?_ ?_
  · intro F hF
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro P hP
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hP
      exact Finset.mem_powerset.mpr (E p).property
    · intro P hP Q hQ hne
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hP
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hQ
      exact (hj p q).mpr (F.2 (Finset.mem_subtype.mp hp) (Finset.mem_subtype.mp hq)
        (fun h => hne (congrArg j (Subtype.ext h))))
  · intro F hF
    apply Finset.mem_subtype.mpr
    apply Finset.mem_powerset.mpr
    intro P hP
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hP
    exact Finset.mem_powerset.mpr (E.symm p).property
  · intro F hF
    apply Subtype.ext
    ext P
    constructor
    · intro hP
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hP
      obtain ⟨p, hp, he⟩ := Finset.mem_map.mp (Finset.mem_subtype.mp hq)
      have h : q = E p := Subtype.ext he.symm
      simpa only [h, k, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Function.Embedding.subtype_apply, Equiv.symm_apply_apply] using Finset.mem_subtype.mp hp
    · intro hP
      let p : {P : Finset contact // P ⊆ reference} := ⟨P, hc F hF P hP⟩
      refine Finset.mem_map.mpr ⟨E p, Finset.mem_subtype.mpr
        (Finset.mem_map_of_mem j (Finset.mem_subtype.mpr hP)), ?_⟩
      exact congrArg Subtype.val (Equiv.symm_apply_apply E p)
  · intro F hF
    ext P
    constructor
    · intro hP
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hP
      obtain ⟨p, hp, he⟩ := Finset.mem_map.mp (Finset.mem_subtype.mp hq)
      have h : q = E.symm p := Subtype.ext he.symm
      simpa only [h, j, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
        Function.Embedding.subtype_apply, Equiv.apply_symm_apply] using Finset.mem_subtype.mp hp
    · intro hP
      let p : {P : Finset tile // P ⊆ matching} := ⟨P, hd F hF P hP⟩
      refine Finset.mem_map.mpr ⟨E.symm p, Finset.mem_subtype.mpr
        (Finset.mem_map_of_mem k (Finset.mem_subtype.mpr hP)), ?_⟩
      exact congrArg Subtype.val (Equiv.apply_symm_apply E p)
  · intro F hF
    rw [Finset.prod_coe_sort]
    change (∏ P ∈ F.val, c P) = ∏ P ∈ (supportedContact F.val).map j, d P
    rw [Finset.prod_map]
    simp only [hread]
    let val : {P : Finset contact // P ⊆ reference} ↪ Finset contact :=
      Function.Embedding.subtype (· ⊆ reference)
    calc
      (∏ P ∈ F.val, c P) = ((supportedContact F.val).map val).prod c :=
        congrArg (fun W : Finset (Finset contact) => W.prod c)
          (Finset.subtype_map_of_mem (hc F hF)).symm
      _ = _ := Finset.prod_map (supportedContact F.val) val c

local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "G" => honeycombTorus (InterfaceMatchingSector.n (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "W" => auxiliaryContactWindowTriangleSupport U s
local notation "support" => periodicPatternSupport (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

/-- Every active signed contact coefficient with disconnected support vanishes:
a decoration is a connected union of actual enlarged atom windows. -/
theorem auxiliaryLiftFirstEnlargedContactCoefficient_eq_zero_of_not_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact)
    (hP : ¬ ((G).induce (W P)).Connected) :
    auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P = 0 := by
  let D := auxiliaryLiftFirstNormalizedGasData U s t
  let Q := auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR
  let Atom := {g : D.Config // IsGroup D.ov g}
  let base : Atom → Finset Contact := fun g => D.pattern g.val
  let window : Atom → Finset Contact := fun g => Q g.val
  let : IsEmpty (SummandFiber base window P) := ⟨fun B => hP (by
    rw [← B.property.2]
    exact auxiliaryLiftFirstContactWindowFamily_connected U s h₃ t β L hL R hR
      B.val B.property.1.2.2)⟩
  change (∑' B : SummandFiber base window P, ∏ g ∈ B.val, D.weight g.val) = 0
  exact tsum_empty

/-- In the tile coordinates of the auxiliary matching, the active signed
coefficient is supported on connected tile patterns. -/
theorem auxiliaryLiftFirstActiveTileCoefficient_eq_zero_of_not_connected
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Tile)
    (hP : ¬ ((G).induce (support P : Set _)).Connected) :
    auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t P = 0 := by
  unfold auxiliaryLiftFirstActiveTileCoefficient
  split_ifs with h
  · let e := auxiliaryReferencePatternTileEquiv U s
    let T := e.symm ⟨P, h⟩
    apply auxiliaryLiftFirstEnlargedContactCoefficient_eq_zero_of_not_connected U s h₃ t β L hL R hR
    have he := auxiliaryReferencePatternTileEquiv_val U s T
    have he' : e T = ⟨P, h⟩ := e.apply_symm_apply _
    change (e T).val = _ at he
    rw [he'] at he
    change ¬ ((G).induce (support ((T.val.subtype (· ∈ Ref)).map
      (auxiliaryContactReferenceTile U s)) : Set _)).Connected
    rwa [← he]
  · rfl

/-- The established finite signed active polynomial restricts to the canonical
collections of connected patterns, for every auxiliary matching (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_canonicalTileSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let S := U.sectorEquiv s
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (∑ F ∈ canonicalCompletionCollections S.matching,
          ∏ P ∈ F, auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t P) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_finiteTilePatternSum_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s h₃ β L hL R hR S
  rw [ht₀ t ht s h₃ β L hL R hR]
  apply congrArg ENNReal.ofReal
  let c := auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t
  let tile := PeriodicTile S.n S.Θ₁ S.Θ₂
  let supp := periodicPatternSupport S.n S.Θ₁ S.Θ₂
  let A : Finset (Finset (Finset tile)) := ((canonicalMatchingTiles S.matching).powerset.powerset).filter
    (fun F : Finset (Finset tile) => (F : Set (Finset tile)).PairwiseDisjoint supp)
  let B := canonicalCompletionCollections S.matching
  have hB : B ⊆ A := by
    intro F hF
    simp only [B, canonicalCompletionCollections, Finset.mem_filter, Finset.mem_powerset,
      canonicalCompletionPatterns] at hF
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (fun P hP => ?_), hF.2⟩
    have hp := hF.1 hP
    simp only [Finset.mem_filter, Finset.mem_powerset] at hp
    exact Finset.mem_powerset.mpr hp.1
  change (∑ F ∈ A, ∏ P ∈ F, c P) = ∑ F ∈ B, ∏ P ∈ F, c P
  symm
  refine Finset.sum_subset hB (fun F hFA hFB => ?_)
  have hex : ∃ P ∈ F, ¬ ((honeycombTorus S.n S.Θ₁ S.Θ₂).induce (supp P : Set _)).Connected := by
    by_contra! hh
    apply hFB
    simp only [B, canonicalCompletionCollections, Finset.mem_filter, Finset.mem_powerset,
      canonicalCompletionPatterns]
    constructor
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.mem_powerset.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hFA).1 hP), hh P hP⟩
    · exact (Finset.mem_filter.mp hFA).2
  obtain ⟨P, hP, hconn⟩ := hex
  exact Finset.prod_eq_zero hP
    (auxiliaryLiftFirstActiveTileCoefficient_eq_zero_of_not_connected U s h₃ β L hL R hR t P hconn)

/-- The canonical signed polynomial of each active matching can be evaluated
on any RG torus basis of the matching's diagonal lattice. -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_rgTileSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
      (T : RGTorusShape), ∀ (hperiod : rgPeriodLattice T.basis =
        diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂),
      let S := U.sectorEquiv s
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (rgTorusPatternCompletion
          (fun P => auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t
            (hmsosRgPattern T S.n S.Θ₁ S.Θ₂ hperiod P.val))
          (interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_canonicalTileSum_of_active U
  refine ⟨t₀, ?_⟩
  intro t ht s h₃ β L hL R hR T hperiod S
  let E := interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hperiod S.matching
  have h := interfaceRgTorusCompletion_eq_canonical_of_containment T S.n S.Θ₁ S.Θ₂ hperiod S.matching E
    (interfaceRgTorusPattern_containment_of_matching_image T S.n S.Θ₁ S.Θ₂ hperiod S.matching E
      (interfaceRgMatchingEdges_image T S.n S.Θ₁ S.Θ₂ hperiod S.matching))
    (auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t)
  rw [h]
  exact ht₀ t ht s h₃ β L hL R hR

/-- For contained patterns the fixed-reference tile coefficient is the
exact final-overlap-group sum in tile coordinates. -/
theorem auxiliaryLiftFirstActiveTileCoefficient_eq_tileSummandSum
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset Tile) (hP : P ⊆ Match) :
    auxiliaryLiftFirstActiveTileCoefficient U s β L hL R hR t P =
      ∑' B, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR P B := by
  unfold auxiliaryLiftFirstActiveTileCoefficient
  rw [dite_eq_left hP]
  exact auxiliaryLiftFirstEnlargedContactCoefficient_eq_tileSummandSum U s t β L hL R hR P hP

end
end TiltedIsing.Impl.RG

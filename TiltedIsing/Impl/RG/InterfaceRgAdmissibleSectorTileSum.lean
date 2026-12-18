-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorFinitePhysical
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternCoordinates

/-! # Finite signed completion in auxiliary matching-tile coordinates -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Match" => canonicalMatchingTiles (InterfaceMatchingSector.matching (U.sectorEquiv s))
local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

/-- The active signed coefficient in the tile coordinates of its own matching
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryGasActiveTileCoefficient
    (hS : AuxiliarySectorVerticalActive S₀) (β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (t : ℝ) (P : Finset Tile) : ℝ :=
  if hP : P ⊆ Match then
    auxiliaryGasActiveContactCoefficient U s hS β L hL R hR t
      ((auxiliaryReferencePatternTileEquiv U s).symm ⟨P, hP⟩).val
  else 0

/-- The active auxiliary primitive is a finite signed sum over collections of
tile subsets of its matching whose covered triangles are pairwise disjoint
(Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceAuxiliaryPrimitive_eq_finiteTilePatternSum_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let S := U.sectorEquiv s
      let A : Finset (Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) :=
        ((canonicalMatchingTiles S.matching).powerset.powerset).filter
        (fun (F : Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) =>
          (F : Set (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))).PairwiseDisjoint
          (periodicPatternSupport S.n S.Θ₁ S.Θ₂))
      interfacePerturbedPositivePrimitiveCompletion U s t =
        ENNReal.ofReal (A.sum fun F => F.prod (auxiliaryGasActiveTileCoefficient U s hS β L hL R hR t)) := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_finiteEnlargedPatternSum_of_active U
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
  let c := auxiliaryGasActiveContactCoefficient U s hS β L hL R hR t
  let d := auxiliaryGasActiveTileCoefficient U s hS β L hL R hR t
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
    unfold d auxiliaryGasActiveTileCoefficient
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

/-- At the manuscript's enlargement scales, the signed auxiliary tile
polynomial gives the actual image mass on every selected matching
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]; §6.5.1 [`sec:interface-rooting`]).

The threshold precedes the size, winding, and physical matching. The tile
collections and their signed activities are read on that matching's own
cylinder, and distinct patterns cover disjoint sets of triangles. -/
theorem interfaceImageMass_eq_finiteAuxiliaryTilePatternSum_eventually :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : TiltedIsing.Impl.Transfer.RootingVolumeTorusTiling n a b),
      let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.1)
      let S := U.sectorEquiv s
      let A : Finset (Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) :=
        ((canonicalMatchingTiles S.matching).powerset.powerset).filter
          (fun (F : Finset (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))) =>
            (F : Set (Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))).PairwiseDisjoint
              (periodicPatternSupport S.n S.Θ₁ S.Θ₂))
      let L := ⌈β ^ (1 / 10 : ℝ)⌉₊
      let R : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℕ)
      ∃ (hS : AuxiliarySectorVerticalActive S) (hL : 2 ≤ L) (hR : 2 ≤ R),
        ENNReal.ofReal (A.sum fun F => F.prod
          (auxiliaryGasActiveTileCoefficient U s hS β L hL R hR β)) =
          interfaceImageMass U β hn M := by
  obtain ⟨t₀, ht₀⟩ := interfaceAuxiliaryPrimitive_eq_finiteTilePatternSum_of_active U
  filter_upwards [eventually_ge_atTop t₀, interfaceImageMass_eq_finiteAuxiliaryPatternSum_eventually U]
    with β hβ hphysical
  intro n a b hn M s S A L R
  obtain ⟨hS, hL, hR, _⟩ := hphysical hn M
  refine ⟨hS, hL, hR, ?_⟩
  exact (ht₀ β hβ s hS β L hL R hR).symm.trans
    (interfaceAuxiliaryPrimitive_eq_imageMass U β hn M)

end
end TiltedIsing.Impl.RG

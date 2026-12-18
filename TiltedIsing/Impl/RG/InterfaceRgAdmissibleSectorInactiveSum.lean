-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompletion
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternSum
import TiltedIsing.Impl.RG.CanonicalMatchingSupport

/-! # Canonical signed completion for inactive auxiliary sectors -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

local instance inactiveVerticesFintype (n a b : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Tile" => PeriodicTile (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))
local notation "support" => periodicPatternSupport (InterfaceMatchingSector.n (U.sectorEquiv s))
  (InterfaceMatchingSector.Θ₁ (U.sectorEquiv s)) (InterfaceMatchingSector.Θ₂ (U.sectorEquiv s))

local notation "Mark" => AuxiliaryReferenceMark U s
local notation "ov" => AuxiliaryReferenceMarkOverlap U s
local notation "Atom" => {g : Mark →₀ ℕ // IsGroup ov g}

private theorem auxiliaryReferenceMarkTiles_disjoint_iff (a b : Mark) :
    Disjoint (auxiliaryReferenceMarkTiles U s a) (auxiliaryReferenceMarkTiles U s b) ↔
      Disjoint (auxiliaryReferenceMarkFootprint U s a) (auxiliaryReferenceMarkFootprint U s b) := by
  let A := interfaceContactClosurePattern U (some s) Ref a.1
  let B := interfaceContactClosurePattern U (some s) Ref b.1
  let val : ↥Ref ↪ U.family.Plaquette (some s) := Function.Embedding.subtype _
  change Disjoint (A.map (auxiliaryContactReferenceTile U s)) (B.map (auxiliaryContactReferenceTile U s)) ↔
    Disjoint (A.image Subtype.val) (B.image Subtype.val)
  change _ ↔ Disjoint (A.image val) (B.image val)
  rw [← Finset.map_eq_image, ← Finset.map_eq_image, Finset.disjoint_map, Finset.disjoint_map]

private theorem auxiliaryReferenceMarkTiles_nonempty (a : Mark) :
    (auxiliaryReferenceMarkTiles U s a).Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := (auxiliaryContactClosurePattern_connected U s a.1).nonempty
  obtain ⟨p, hp, _⟩ := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ _ v).mp hv
  exact ⟨p, hp⟩

private theorem auxiliaryReferenceGasTiles_separated_iff (g h : Mark →₀ ℕ) :
    Separated ov g h ↔ Disjoint (auxiliaryReferenceGasTiles U s g) (auxiliaryReferenceGasTiles U s h) := by
  constructor
  · intro hs
    apply Finset.disjoint_left.mpr
    intro p pg ph
    obtain ⟨a, ha, hpa⟩ := Finset.mem_biUnion.mp pg
    obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp ph
    exact (hs a ha b hb).2 (fun hd => Finset.disjoint_left.mp
      ((auxiliaryReferenceMarkTiles_disjoint_iff U s a b).mpr hd) hpa hpb)
  · intro hs a ha b hb
    have hdis : Disjoint (auxiliaryReferenceMarkTiles U s a) (auxiliaryReferenceMarkTiles U s b) :=
      Disjoint.mono (Finset.subset_biUnion_of_mem _ ha) (Finset.subset_biUnion_of_mem _ hb) hs
    refine ⟨?_, fun hov => hov ((auxiliaryReferenceMarkTiles_disjoint_iff U s a b).mp hdis)⟩
    intro he
    subst b
    obtain ⟨p, hp⟩ := auxiliaryReferenceMarkTiles_nonempty U s a
    exact Finset.disjoint_left.mp hdis hp hp

private def auxiliaryReferenceGasFamilyEquiv :
    {F : Finset (Mark →₀ ℕ) // ValidFamily ov F} ≃
      {F : Finset Atom // Compatible (fun a => auxiliaryReferenceGasTiles U s a.val) F} := by
  let val : Atom ↪ Mark →₀ ℕ := Function.Embedding.subtype _
  refine
    { toFun := fun F => ⟨F.val.subtype (IsGroup ov), ?_⟩
      invFun := fun F => ⟨F.val.map val, ?_⟩
      left_inv := fun F => Subtype.ext (Finset.subtype_map_of_mem F.2.1)
      right_inv := fun F => Subtype.ext ?_ }
  · intro a ha b hb hab
    exact (auxiliaryReferenceGasTiles_separated_iff U s a.val b.val).mp
      (F.2.2 _ (Finset.mem_subtype.mp ha) _ (Finset.mem_subtype.mp hb)
        (fun h => hab (Subtype.ext h)))
  · constructor
    · rintro _ h
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
      exact a.property
    · intro g hg h hh hne
      obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hg
      obtain ⟨b, hb, hbh⟩ := Finset.mem_map.mp hh
      rw [← hag, ← hbh] at hne ⊢
      exact (auxiliaryReferenceGasTiles_separated_iff U s a.val b.val).mpr
        (F.2 ha hb (fun h => hne (congrArg val h)))
  · ext a
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- The signed coefficient for a reference-only gas at a supported torus pattern.
The base and enlargement windows coincide in this branch (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryReferenceTileCoefficient (t : ℝ) (P : Finset Tile) : ℝ :=
  let base : Atom → Finset Tile := fun a => auxiliaryReferenceGasTiles U s a.val
  ∑' B : SummandFiber base base P, ∏ a ∈ B.val, auxiliaryReferenceConfigWeight U s t a.val

/-- On a sector without vertical lozenges the signed reference-only gas is
the finite canonical matching polynomial at its own signed tile coefficients
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceAuxiliaryPrimitive_eq_canonicalReferenceSum_of_noVertical
    (t : ℝ) (ht : U.threshold ≤ t)
    (hS : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 2 = 0) :
    interfacePerturbedPositivePrimitiveCompletion U s t =
      ENNReal.ofReal (∑ F ∈ canonicalCompletionCollections (S₀).matching,
        ∏ P ∈ F, auxiliaryReferenceTileCoefficient U s t P) := by
  let base : Atom → Finset Tile := fun a => auxiliaryReferenceGasTiles U s a.val
  let w : Atom → ℝ := fun a => auxiliaryReferenceConfigWeight U s t a.val
  let c := auxiliaryReferenceTileCoefficient U s t
  have hconn (a : Atom) : ((honeycombTorus (S₀).n (S₀).Θ₁ (S₀).Θ₂).induce
      (support (base a) : Set _)).Connected :=
    auxiliaryReferenceGroup_pattern_connected U s a.val a.property
  have hne (a : Atom) : (base a).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := (hconn a).nonempty
    obtain ⟨p, hp, _⟩ := (TiltedIsing.Impl.Lozenge.mem_periodicPatternSupport_iff _ _ _ _ v).mp hv
    exact ⟨p, hp⟩
  let e := auxiliaryReferenceGasFamilyEquiv U s
  have he (F : {F : Finset Atom // Compatible base F}) :
      (∏ g ∈ (e.symm F).val, auxiliaryReferenceConfigWeight U s t g) = ∏ a ∈ F.val, w a := by
    change (∏ g ∈ F.val.map (Function.Embedding.subtype _), auxiliaryReferenceConfigWeight U s t g) = _
    rw [Finset.prod_map]
    rfl
  obtain ⟨hs, hp⟩ := auxiliaryReferenceGroups_completion_noVertical U s t ht hS
  have hs' : Summable (fun F : {F : Finset Atom // Compatible base F} => ‖∏ a ∈ F.val, w a‖) :=
    (e.symm.summable_iff.mpr hs).congr fun F => congrArg norm (he F)
  rw [← hp]
  apply congrArg ENNReal.ofReal
  calc
    _ = ∑' F : {F : Finset Atom // Compatible base F}, ∏ a ∈ F.val, w a := by
      rw [← e.symm.tsum_eq]
      exact tsum_congr he
    _ = ∑' F : PatternCollection Tile, ∏ P : F.val, c P.val :=
      signedGasSum_eq_patternSum_of_summable base base w hne (fun _ => Finset.Subset.refl _) hs'
    _ = _ := by
      let K := canonicalCompletionCollections (S₀).matching
      let A : Finset (PatternCollection Tile) := K.subtype
        (fun (F : Finset (Finset Tile)) => (F : Set (Finset Tile)).Pairwise Disjoint)
      have hP (P : Finset Tile) (B : SummandFiber base base P) :
          P ∈ canonicalCompletionPatterns (S₀).matching := by
        obtain ⟨a, ha⟩ := B.property.1.1
        let H := (overlapGraph base).induce (B.val : Set Atom)
        have hH : H.Connected := B.property.1.2.2
        have hsingle : B.val = {a} := by
          ext b
          rw [Finset.mem_singleton]
          refine ⟨fun hb => ?_, fun he => he.symm ▸ ha⟩
          have hwalk := hH.preconnected ⟨b, hb⟩ ⟨a, ha⟩
          rw [SimpleGraph.reachable_iff_reflTransGen] at hwalk
          have hd {u v : ↥(B.val : Set Atom)} (huv : H.Adj u v) : False :=
            huv.2 (B.property.1.2.1 u.property v.property huv.1)
          have hrefl {u v : ↥(B.val : Set Atom)} (h : Relation.ReflTransGen H.Adj u v) : u = v := by
            induction h with
            | refl => rfl
            | tail _ hstep _ => exact (hd hstep).elim
          exact congrArg Subtype.val (hrefl hwalk)
        have hPa : P = base a := by
          rw [← B.property.2]
          simp [TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern, hsingle]
        rw [hPa]
        simp only [canonicalCompletionPatterns, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, hconn a⟩
        intro p hp
        obtain ⟨m, _, hpm⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hpm
        exact auxiliaryContactReferenceTile_mem U s q
      have hzero (P : Finset Tile) (hnot : P ∉ canonicalCompletionPatterns (S₀).matching) :
          c P = 0 := by
        have : IsEmpty (SummandFiber base base P) := ⟨fun B => hnot (hP P B)⟩
        exact tsum_empty
      have hmatching (P : Finset Tile) (hP : P ∈ canonicalCompletionPatterns (S₀).matching) :
          P ⊆ canonicalMatchingTiles (S₀).matching := by
        simp only [canonicalCompletionPatterns, Finset.mem_filter, Finset.mem_powerset] at hP
        exact hP.1
      have hA (F : PatternCollection Tile) (hF : ∀ P ∈ F.val,
          P ∈ canonicalCompletionPatterns (S₀).matching) : F ∈ A := by
        simp only [A, Finset.mem_subtype, K, canonicalCompletionCollections,
          Finset.mem_filter, Finset.mem_powerset]
        refine ⟨hF, ?_⟩
        intro P hP Q hQ hne
        exact (canonicalMatchingTiles_supportDisjoint_iff _ P Q
          (hmatching P (hF P hP)) (hmatching Q (hF Q hQ))).mpr (F.2 hP hQ hne)
      calc
        _ = ∑ F ∈ A, ∏ P : F.val, c P.val := by
          apply tsum_eq_sum
          intro F hF
          have hex : ∃ P ∈ F.val, P ∉ canonicalCompletionPatterns (S₀).matching := by
            by_contra! h
            exact hF (hA F h)
          obtain ⟨P, hP, hnot⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨P, hP⟩ : F.val)) (hzero P hnot)
        _ = _ := by
          have hK (F : Finset (Finset Tile)) (hF : F ∈ K) :
              (F : Set (Finset Tile)).Pairwise Disjoint := by
            intro P hP Q hQ hne
            simp only [K, canonicalCompletionCollections, Finset.mem_filter] at hF
            exact (canonicalMatchingTiles_supportDisjoint_iff _ P Q
              (hmatching P (Finset.mem_powerset.mp hF.1 hP))
              (hmatching Q (Finset.mem_powerset.mp hF.1 hQ))).mp
                (hF.2 hP hQ hne)
          simp_rw [Finset.prod_coe_sort]
          exact Finset.sum_subtype_of_mem (s := K) (fun F => F.prod c) hK

/-- The inactive canonical polynomial is the RG torus completion on the
actual encoded matching, at every basis of its diagonal period lattice
(Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceAuxiliaryPrimitive_eq_rgReferenceSum_of_noVertical
    (t : ℝ) (ht : U.threshold ≤ t)
    (hS : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 2 = 0)
    (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂) :
    interfacePerturbedPositivePrimitiveCompletion U s t =
      ENNReal.ofReal (rgTorusPatternCompletion
        (fun P => auxiliaryReferenceTileCoefficient U s t
          (hmsosRgPattern T (S₀).n (S₀).Θ₁ (S₀).Θ₂ hL P.val))
        (interfaceRgMatchingEdges T (S₀).n (S₀).Θ₁ (S₀).Θ₂ hL (S₀).matching)) := by
  let S := U.sectorEquiv s
  let M := S.matching
  let E := interfaceRgMatchingEdges T S.n S.Θ₁ S.Θ₂ hL M
  have hE := interfaceRgMatchingEdges_image T S.n S.Θ₁ S.Θ₂ hL M
  have h := interfaceRgTorusCompletion_eq_canonical_of_containment T S.n S.Θ₁ S.Θ₂ hL M E
    (interfaceRgTorusPattern_containment_of_matching_image T S.n S.Θ₁ S.Θ₂ hL M E hE)
    (auxiliaryReferenceTileCoefficient U s t)
  exact (interfaceAuxiliaryPrimitive_eq_canonicalReferenceSum_of_noVertical U s t ht hS).trans
    (congrArg ENNReal.ofReal h.symm)

end
end TiltedIsing.Impl.RG

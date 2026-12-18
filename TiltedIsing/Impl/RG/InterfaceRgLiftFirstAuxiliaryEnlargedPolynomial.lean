-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowWindows
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasSum
public import TiltedIsing.Impl.Interface.InterfacePerturbedConditionalLocalityStatement
public import TiltedIsing.Impl.Interface.InterfacePerturbedPositivePrimitive
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorPatternSum
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliarySignedImageMass
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternNonempty
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # The exact enlarged-pattern polynomial on a fixed lift-first reference -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer TiltedIsing.Impl.Ising TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- Every actual normalized block has a reference face in its expanded window. -/
private theorem normalizedBlockFootprint_nonempty
    (hS : AuxiliarySectorVerticalActive S₀) (B : AuxiliaryLiftFirstNormalizedBlock S₀) :
    (auxiliaryLiftFirstNormalizedBlockFootprint U s B).Nonempty := by
  let X := B.val
  have hu : Finset.univ ∈ auxiliaryLiftFirstExpandedComponents X :=
    cast (congrArg (fun F => Finset.univ ∈ F) B.2.symm) (Finset.mem_singleton_self _)
  obtain ⟨C, _⟩ := ((auxiliaryLiftFirstExpandedComponents_isOverlapPartition X).2.1 _ hu).1
  have hc : ∃ c, X.history.interface c ≠ auxiliaryReference S₀ c := by
    by_contra! he
    have hx : X = auxiliaryEmptyHistory S₀ hS :=
      auxiliaryHistory_interface_injective S₀ (funext he)
    have hn : Nonempty (AuxiliaryLiftFirstBaseComponent X) := ⟨C⟩
    rw [hx] at hn
    obtain ⟨D⟩ := hn
    obtain ⟨d, _⟩ := D.nonempty_supp
    rcases d with l | d
    · obtain ⟨a, _⟩ := l.nonempty_supp
      rcases a with a | a
      · exact Finset.notMem_empty a.val a.property
      · exact Finset.notMem_empty a.val a.property
    · exact Finset.notMem_empty d.val d.property
  obtain ⟨c, hc⟩ := hc
  have hw := auxiliaryLiftFirst_stageChange_in_window X X.history.interface (Or.inr (Or.inr rfl))
    c hc (hexTri_mem_projection c 0)
  obtain ⟨D, q, hq, _⟩ := Set.mem_iUnion.mp hw
  have hD : cylOrientedFace (auxiliaryPeriodMap S₀) q ∈ auxiliaryLiftFirstExpandedFootprint X D := by
    rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
    exact ⟨q, hq, rfl⟩
  have hm : (auxiliaryLiftFirstExpandedFaces X).Nonempty :=
    ⟨_, Finset.mem_biUnion.mpr ⟨D, Finset.mem_univ _, hD⟩⟩
  exact hm.image _

/-- Every object of the actual active lift-first gas has a nonempty raw window. -/
theorem auxiliaryLiftFirstNormalizedObjectFoot_nonempty
    (hS : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (o : (auxiliaryLiftFirstNormalizedGasData U s t).Obj) :
    ((auxiliaryLiftFirstNormalizedGasData U s t).foot o).Nonempty := by
  rcases o with B | ⟨x, J⟩
  · exact normalizedBlockFootprint_nonempty U s hS B
  · rcases x with m | x
    · exact ⟨m.2.val, auxiliaryReferenceMark_incidence_mem U s m⟩
    · obtain ⟨B, hB⟩ := J.2.1
      obtain ⟨p, _, hp⟩ := Finset.not_disjoint_iff.mp (J.2.2 B hB)
      exact ⟨p, hp⟩

/-- Separated families of actual groups are precisely the compatible
families of their nonempty raw patterns. -/
def auxiliaryLiftFirstBaseFamilyEquiv (hS : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let Atom := {g : G.Config // IsGroup G.ov g}
    let base : Atom → Finset Contact := fun g => G.pattern g.val
    {B : Finset G.Config // ValidFamily G.ov B} ≃ {B : Finset Atom // Compatible base B} := by
  intro G Atom base
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  refine
    { toFun := fun B => ⟨B.val.subtype (IsGroup G.ov), ?_⟩
      invFun := fun B => ⟨B.val.map val, ?_⟩
      left_inv := fun B => Subtype.ext (Finset.subtype_map_of_mem B.2.1)
      right_inv := fun B => Subtype.ext ?_ }
  · intro a ha b hb hab
    exact pattern_disjoint_of_separated G
      (B.2.2 a.val (Finset.mem_subtype.mp ha) b.val (Finset.mem_subtype.mp hb)
        (fun h => hab (Subtype.ext h)))
  · refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hg
      exact a.property
    · intro g hg g' hg' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hg
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hg'
      exact separated_of_pattern_disjoint G
        (fun x _ => auxiliaryLiftFirstNormalizedObjectFoot_nonempty U s hS t x)
        (B.2 ha hb (fun h => hne (congrArg val h)))
  · ext a
    rw [Finset.mem_subtype, Finset.mem_map]
    exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- The contact window chosen from the actual high-cost or retained-row test. -/
def auxiliaryLiftFirstEnlargedWindow (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) : Finset Contact :=
  (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose

/-- The signed coefficient of exactly one final overlap group on this fixed
reference. `SummandFiber` requires the enlarged overlap graph to be connected
and its pattern to be exactly `P` ( clarification (b), Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryLiftFirstEnlargedContactCoefficient (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) : ℝ :=
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  ∑' B : SummandFiber base window P, ∏ g ∈ B.val, G.weight g.val

private theorem coefficient_eq_zero_of_not_subset (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Contact) (hP : ¬ P ⊆ Ref) :
    auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P = 0 := by
  unfold auxiliaryLiftFirstEnlargedContactCoefficient
  dsimp only
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  haveI : IsEmpty (SummandFiber base window P) := by
    refine ⟨fun B => hP ?_⟩
    intro q hq
    rw [← B.2.2] at hq
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hq
    exact (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β a.val L hL R hR).choose_spec.2.1 ha
  exact tsum_empty

/-- Absolute summability permits the one-final-group coefficients to
factor the signed lift-first gas over disjoint enlarged patterns. -/
theorem auxiliaryLiftFirstGas_eq_enlargedContactPolynomial_of_summable
    (hS : AuxiliarySectorVerticalActive S₀) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let A : Finset (PatternCollection Contact) := ((Ref).powerset.powerset).subtype
      (fun (F : Finset (Finset Contact)) => (F : Set (Finset Contact)).Pairwise Disjoint)
    Summable (fun F : {F : Finset G.Config // ValidFamily G.ov F} => ‖∏ g ∈ F.val, G.weight g‖) →
      (∑' F : {F : Finset G.Config // ValidFamily G.ov F}, ∏ g ∈ F.val, G.weight g) =
        ∑ F ∈ A, ∏ P : F.val, auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P.val := by
  intro G A hs
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base : Atom → Finset Contact := fun g => G.pattern g.val
  let window : Atom → Finset Contact := fun g => auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g.val
  let w (a : Atom) := G.weight a.val
  let c := auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR
  let e := auxiliaryLiftFirstBaseFamilyEquiv U s hS t
  have hsub (a : Atom) : base a ⊆ window a :=
    (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β a.val L hL R hR).choose_spec.1
  have hne (a : Atom) : (window a).Nonempty := by
    obtain ⟨o, ho⟩ := Finsupp.support_nonempty_iff.mpr a.property.1
    obtain ⟨p, hp⟩ := auxiliaryLiftFirstNormalizedObjectFoot_nonempty U s hS t o
    exact ⟨p, hsub a (Finset.mem_biUnion.mpr ⟨o, ho, hp⟩)⟩
  have hw (B : {B : Finset Atom // Compatible base B}) :
      (∏ g ∈ (e.symm B).val, G.weight g) = ∏ a ∈ B.val, w a := by
    change (∏ g ∈ B.val.map (Function.Embedding.subtype _), G.weight g) = _
    rw [Finset.prod_map]
    rfl
  have hsum : Summable (fun B : {B : Finset Atom // Compatible base B} => ‖∏ a ∈ B.val, w a‖) :=
    (e.symm.summable_iff.mpr hs).congr fun B => congrArg norm (hw B)
  calc
    _ = ∑' B : {B : Finset Atom // Compatible base B}, ∏ a ∈ B.val, w a :=
      (e.symm.tsum_eq _).symm.trans (tsum_congr hw)
    _ = ∑' F : PatternCollection Contact, ∏ P : F.val, c P.val :=
      signedGasSum_eq_patternSum_of_summable base window w hne hsub hsum
    _ = _ := by
      apply tsum_eq_sum
      intro F hF
      obtain ⟨P, hP, hn⟩ : ∃ P ∈ F.val, ¬ P ⊆ Ref := by
        by_contra! h
        exact hF (Finset.mem_subtype.mpr (Finset.mem_powerset.mpr
          (fun P hP => Finset.mem_powerset.mpr (h P hP))))
      let a : F.val := ⟨P, hP⟩
      exact Finset.prod_eq_zero (Finset.mem_univ a)
        (coefficient_eq_zero_of_not_subset U s t β L hL R hR P hn)

/-- On every vertically active auxiliary matching, the actual positive
primitive completion is the fixed-reference signed enlarged polynomial
(eq. (3.35) [`eq:interface-perturbed-positive-primitive-completion`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfaceLiftFirstAuxiliaryPrimitive_eq_enlargedContactPolynomial_of_active :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ (s : U.family.Sector) (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
      (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
      let reference := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
      let Face := U.family.Plaquette (some s)
      let A : Finset (PatternCollection Face) := (reference.powerset.powerset).subtype
        (fun (F : Finset (Finset Face)) => (F : Set (Finset Face)).Pairwise Disjoint)
      interfacePerturbedPositivePrimitiveCompletion U s t = ENNReal.ofReal
        (∑ F ∈ A, ∏ P : F.val, auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P.val) := by
  obtain ⟨t₀, ht₀⟩ := interfaceLiftFirstAuxiliaryPrimitive_eq_sectorGas U
  refine ⟨t₀, ?_⟩
  intro t ht s hS β L hL R hR reference Face A
  have h := ht₀ t ht s
  dsimp only at h
  unfold auxiliaryLiftFirstSectorGasPresentation at h
  rw [ite_eq_left hS] at h
  exact h.2.trans (congrArg ENNReal.ofReal
    (auxiliaryLiftFirstGas_eq_enlargedContactPolynomial_of_summable U s hS t β L hL R hR h.1))

/-- The fixed-reference signed enlarged polynomial gives the actual
physical image mass on every vertically active prescribed sector above
a common temperature threshold (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem interfaceImageMass_eq_liftFirstEnlargedContactPolynomial :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n a b),
      let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M.val)
      let reference := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
      let Face := U.family.Plaquette (some s)
      let A : Finset (PatternCollection Face) := (reference.powerset.powerset).subtype
        (fun (F : Finset (Finset Face)) => (F : Set (Finset Face)).Pairwise Disjoint)
      AuxiliarySectorVerticalActive (U.sectorEquiv s) →
      ∀ (β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R),
        interfaceImageMass U t hn M = ENNReal.ofReal
          (∑ F ∈ A, ∏ P : F.val, auxiliaryLiftFirstEnlargedContactCoefficient U s t β L hL R hR P.val) := by
  obtain ⟨t₀, ht₀⟩ := interfaceImageMass_eq_liftFirstSectorGas U
  refine ⟨t₀, ?_⟩
  intro t ht n a b hn M s reference Face A hS β L hL R hR
  have h := ht₀ t ht hn M
  change let G := auxiliaryLiftFirstSectorGasPresentation U s t
    Summable (fun F => ‖G.weight F‖) ∧
      interfaceImageMass U t hn M = ENNReal.ofReal (∑' F, G.weight F) at h
  unfold auxiliaryLiftFirstSectorGasPresentation at h
  rw [ite_eq_left hS] at h
  exact h.2.trans (congrArg ENNReal.ofReal
    (auxiliaryLiftFirstGas_eq_enlargedContactPolynomial_of_summable U s hS t β L hL R hR h.1))

end
end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCompatibleBlocks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryEnergy
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport

/-! # Contact changes and energy of the independently inserted revised blocks

See the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

section Changes

private theorem cylRebasedFamilies_change_iff
    {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {i : Fin 3} {a b ρ : Cube → Bool}
    {F : Finset (CylAxisDefect P i a)} {G : Finset (CylAxisDefect P i b)}
    (hsF : CylAxisDefectFamilySeparated F) (hsG : CylAxisDefectFamilySeparated G)
    (f : ↥F → CylAxisDefect P i ρ) (g : ↥G → CylAxisDefect P i ρ)
    (hs : CylAxisDefectFamilySeparated (cylRebasedFamily F f ∪ cylRebasedFamily G g))
    (hf : ∀ d, (f d).support = d.val.support) (hg : ∀ d, (g d).support = d.val.support)
    (c : Cube) (r : Bool)
    (hfc : ∀ d, axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support →
      (f d).configuration c = d.val.configuration c ∧ b c = r)
    (hgc : ∀ d, axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support →
      (g d).configuration c = d.val.configuration c ∧ a c = r)
    (hCross : ∀ (d : ↥F) (e : ↥G), axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support →
      axisPlanePoint i c ∉ cylAxisSupportLift P i e.val.support)
    (hRef : ρ c ≠ r ↔ a c ≠ r ∨ b c ≠ r) :
    combineCylAxisDefectFamily P i ρ (cylRebasedFamily F f ∪ cylRebasedFamily G g) hs c ≠ r ↔
      combineCylAxisDefectFamily P i a F hsF c ≠ r ∨
      combineCylAxisDefectFamily P i b G hsG c ≠ r := by
  by_cases hF : ∃ d : ↥F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.val.support
  · obtain ⟨d, hd⟩ := hF
    have hmem : f d ∈ cylRebasedFamily F f ∪ cylRebasedFamily G g :=
      Finset.mem_union_left _ ((cylRebasedFamily_mem_iff f _).mpr ⟨d, rfl⟩)
    rw [combineCylAxisDefectFamily_eq_on_support _ _ _ hmem c (by rw [hf]; exact hd), (hfc d hd).1,
      combineCylAxisDefectFamily_eq_on_support _ _ d.val d.2 c hd,
      combineCylAxisDefectFamily_eq_off_support G hsG c (fun e he => hCross d ⟨e, he⟩ hd),
      (hfc d hd).2]
    simp
  by_cases hG : ∃ e : ↥G, axisPlanePoint i c ∈ cylAxisSupportLift P i e.val.support
  · obtain ⟨e, he⟩ := hG
    have hmem : g e ∈ cylRebasedFamily F f ∪ cylRebasedFamily G g :=
      Finset.mem_union_right _ ((cylRebasedFamily_mem_iff g _).mpr ⟨e, rfl⟩)
    rw [combineCylAxisDefectFamily_eq_on_support _ _ _ hmem c (by rw [hg]; exact he), (hgc e he).1,
      combineCylAxisDefectFamily_eq_on_support _ _ e.val e.2 c he,
      combineCylAxisDefectFamily_eq_off_support F hsF c (fun d hd hcd => hF ⟨⟨d, hd⟩, hcd⟩),
      (hgc e he).2]
    simp
  have hu (d : CylAxisDefect P i ρ) (hd : d ∈ cylRebasedFamily F f ∪ cylRebasedFamily G g) :
      axisPlanePoint i c ∉ cylAxisSupportLift P i d.support := by
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff f _).mp hd
      rw [hf]
      exact fun he => hF ⟨e, he⟩
    · obtain ⟨e, rfl⟩ := (cylRebasedFamily_mem_iff g _).mp hd
      rw [hg]
      exact fun he => hG ⟨e, he⟩
  rw [combineCylAxisDefectFamily_eq_off_support _ hs c hu,
    combineCylAxisDefectFamily_eq_off_support F hsF c (fun d hd hc => hF ⟨⟨d, hd⟩, hc⟩),
    combineCylAxisDefectFamily_eq_off_support G hsG c (fun d hd hc => hG ⟨⟨d, hd⟩, hc⟩)]
  exact hRef

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryLiftFirstUnionIntermediate X Y h
local notation "R" => auxiliaryLiftFirstUnionFinal X Y h hS
local notation "I" => auxiliaryLiftFirstUnionInterface X Y h hS

/-- The combined intermediate has precisely the union of the original intermediate changes. -/
theorem auxiliaryLiftFirstUnionIntermediate_change_iff (c : Cube) :
    T c ≠ ref c ↔
      X.history.lower.intermediate c ≠ ref c ∨ Y.history.lower.intermediate c ≠ ref c := by
  let F := X.history.lower.outerDefects
  let G := Y.history.lower.outerDefects
  have hF : cylRebasedFamily F Subtype.val = F := by
    ext d
    exact (cylRebasedFamily_mem_iff Subtype.val d).trans ⟨by
      rintro ⟨a, rfl⟩
      exact a.2, fun hd => ⟨⟨d, hd⟩, rfl⟩⟩
  have hG : cylRebasedFamily G Subtype.val = G := by
    ext d
    exact (cylRebasedFamily_mem_iff Subtype.val d).trans ⟨by
      rintro ⟨a, rfl⟩
      exact a.2, fun hd => ⟨⟨d, hd⟩, rfl⟩⟩
  have he := congrArg₂ (· ∪ ·) hF hG
  have hs := he.symm ▸ auxiliaryLiftFirstOuterFamily_union_separated X Y h
  rw [X.history.lower.intermediateIsPatch, Y.history.lower.intermediateIsPatch]
  unfold auxiliaryLiftFirstUnionIntermediate
  rw [combineCylAxisDefectFamily_congr he.symm (auxiliaryLiftFirstOuterFamily_union_separated X Y h) hs]
  exact cylRebasedFamilies_change_iff X.history.lower.outerSeparated Y.history.lower.outerSeparated
    Subtype.val Subtype.val hs (fun _ => rfl) (fun _ => rfl) c (ref c)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun a b ha hb =>
      auxiliaryLiftFirstOuterSupports_cross_separated X Y h a b _ _ ha hb (Or.inl rfl)) (by simp)

/-- The combined lower output has precisely the union of the original lower-output changes. -/
theorem auxiliaryLiftFirstUnionFinal_change_iff (c : Cube) :
    R c ≠ ref c ↔
      X.history.lower.finalSurface c ≠ ref c ∨ Y.history.lower.finalSurface c ≠ ref c := by
  by_cases hN : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0
  · let f := auxiliaryLiftFirstUnionInnerDefectLeft X Y h hS hN
    let g := auxiliaryLiftFirstUnionInnerDefectRight X Y h hS hN
    have he : auxiliaryLiftFirstUnionInnerFamily X Y h hS =
        cylRebasedFamily X.history.lower.innerDefects f ∪ cylRebasedFamily Y.history.lower.innerDefects g :=
      dite_eq_left hN
    have hs := he ▸ auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS
    unfold auxiliaryLiftFirstUnionFinal
    rw [X.history.lower.finalIsPatch, Y.history.lower.finalIsPatch,
      combineCylAxisDefectFamily_congr he (auxiliaryLiftFirstUnionInnerFamily_separated X Y h hS) hs]
    exact cylRebasedFamilies_change_iff X.history.lower.innerSeparated Y.history.lower.innerSeparated
      f g hs (fun _ => rfl) (fun _ => rfl) c (ref c)
      (fun d hd => ⟨by
        change cylSingleRebase d.val T c = _
        rw [cylSingleRebase_apply, ite_eq_left hd],
        auxiliaryLiftFirstInnerCollar_foreign_intermediate_eq Y X h.symm d c
          (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist]))⟩)
      (fun d hd => ⟨by
        change cylSingleRebase d.val T c = _
        rw [cylSingleRebase_apply, ite_eq_left hd],
        auxiliaryLiftFirstInnerCollar_foreign_intermediate_eq X Y h d c
          (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist]))⟩)
      (fun a b ha hb => auxiliaryLiftFirstInnerSupports_cross_separated X Y h a b _ _ ha hb (Or.inl rfl))
      (auxiliaryLiftFirstUnionIntermediate_change_iff X Y h c)
  · have hn := not_ne_iff.mp hN
    rw [(auxiliaryLiftFirstUnionFinal_sorting X Y h hS).2 hn, X.innerStep.1 hn, Y.innerStep.1 hn]
    exact auxiliaryLiftFirstUnionIntermediate_change_iff X Y h c

/-- The full inserted interface has exactly the union of the original histories'
changed cubes, including when some lower sorting directions are inactive. -/
theorem auxiliaryLiftFirstUnionInterface_change_iff (c : Cube) :
    I c ≠ ref c ↔ X.history.interface c ≠ ref c ∨ Y.history.interface c ≠ ref c := by
  unfold auxiliaryLiftFirstUnionInterface auxiliaryLiftFirstUnionVerticalFamily
  rw [X.history.interfaceIsPatch, Y.history.interfaceIsPatch]
  exact cylRebasedFamilies_change_iff X.history.verticalSeparated Y.history.verticalSeparated
    (auxiliaryLiftFirstUnionVerticalDefectLeft X Y h hS) (auxiliaryLiftFirstUnionVerticalDefectRight X Y h hS)
    (auxiliaryLiftFirstUnionVerticalFamily_separated X Y h hS) (fun _ => rfl) (fun _ => rfl) c (ref c)
    (fun d hd => ⟨by
      change cylSingleRebase d.val R c = _
      rw [cylSingleRebase_apply, ite_eq_left hd],
      (auxiliaryLiftFirstVerticalCollar_foreign_lower_eq Y hS X h.symm d (axisPlanePoint 2 c)
        (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist])) c.2.2).2⟩)
    (fun d hd => ⟨by
      change cylSingleRebase d.val R c = _
      rw [cylSingleRebase_apply, ite_eq_left hd],
      (auxiliaryLiftFirstVerticalCollar_foreign_lower_eq X hS Y h d (axisPlanePoint 2 c)
        (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist])) c.2.2).2⟩)
    (fun a b ha hb => auxiliaryLiftFirstVerticalSupports_cross_separated X Y h hS a b _ _ ha hb (Or.inl rfl))
    (auxiliaryLiftFirstUnionFinal_change_iff X Y h hS c)

end Changes

section Energy

variable {S : InterfaceMatchingSector} (X Y : AuxiliaryInterfaceHistory S)
  (h : Disjoint (auxiliaryLiftFirstExpandedFaces X) (auxiliaryLiftFirstExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "ref" => auxiliaryReference S
local notation "Pₛ" => auxiliaryPeriodMap S

private theorem auxiliaryLiftFirstFullChangedCube_mem_expandedFaces (Z : AuxiliaryInterfaceHistory S)
    (c : Cube) (hc : Z.history.interface c ≠ ref c)
    {q : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces ref)
    {v : HexVertex} (hvq : v ∈ projectedPlaquetteTriangles q.1)
    (hvc : v ∈ cubeProjectionTriangles c) :
    cylOrientedFace Pₛ q ∈ auxiliaryLiftFirstExpandedFaces Z := by
  have hn : cylLiftFirstInterfaceRestrictedInterface Z.history (fun _ => True) c ≠ ref c := by
    rwa [auxiliaryLiftFirstRestrictedInterface_all Z]
  obtain ⟨B, _, hB⟩ := auxiliaryLiftFirstRestrictedInterface_changedCube_mem_footprint Z _ c hn hq hvq hvc
  apply Finset.mem_biUnion.mpr
  refine ⟨B, Finset.mem_univ _, ?_⟩
  rw [← Finset.mem_coe, auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
  exact ⟨q, hB, rfl⟩

include h in
private theorem auxiliaryLiftFirstFullChangedCube_foreign_eq (c d : Cube) {v : HexVertex}
    (hc : v ∈ cubeProjectionTriangles c) (hd : v ∈ cubeProjectionTriangles d)
    (hX : X.history.interface c ≠ ref c) :
    Y.history.interface d = ref d := by
  by_contra hY
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  exact Finset.disjoint_left.mp h (auxiliaryLiftFirstFullChangedCube_mem_expandedFaces X c hX hq hvq hc)
    (auxiliaryLiftFirstFullChangedCube_mem_expandedFaces Y d hY hq hvq hd)

private theorem aux_bool_eq_of_ne_iff (a b r : Bool) (h : a ≠ r ↔ b ≠ r) :
    a = b := by
  cases a <;> cases b <;> cases r <;> simp_all

/-- At every bond the inserted interface records the union of the two changes in
disagreement, and a bond can be changed by at most one of the originals. -/
theorem auxiliaryLiftFirstUnion_bondChange (b : Bond) :
    let changeOn (σ : Cube → Bool) := ¬ (IsReferencePlaquette σ b ↔ IsReferencePlaquette ref b)
    (changeOn (auxiliaryLiftFirstUnionInterface X Y h hS) ↔
      changeOn X.history.interface ∨ changeOn Y.history.interface) ∧
      ¬ (changeOn X.history.interface ∧ changeOn Y.history.interface) := by
  let c := b.1
  let d := b.1 + TiltedIsing.unitVec b.2
  let v := (plaquetteEdge b.1 b.2).1
  obtain ⟨hc, hd⟩ := plaquette_firstTriangle_mem_both_endpoints b
  have test (A B Z : Cube → Bool) (r : Cube → Bool)
      (hZ : ∀ e, Z e ≠ r e ↔ A e ≠ r e ∨ B e ≠ r e)
      (hA : A c = r c ∧ A d = r d) :
      (¬ (Z c ≠ Z d ↔ r c ≠ r d) ↔
        ¬ (A c ≠ A d ↔ r c ≠ r d) ∨ ¬ (B c ≠ B d ↔ r c ≠ r d)) ∧
        ¬ (¬ (A c ≠ A d ↔ r c ≠ r d) ∧ ¬ (B c ≠ B d ↔ r c ≠ r d)) := by
    have hZc : Z c = B c := aux_bool_eq_of_ne_iff _ _ _ ((hZ c).trans (by simp [hA.1]))
    have hZd : Z d = B d := aux_bool_eq_of_ne_iff _ _ _ ((hZ d).trans (by simp [hA.2]))
    rw [hZc, hZd, hA.1, hA.2]
    simp
  change (¬ ((auxiliaryLiftFirstUnionInterface X Y h hS) c ≠ (auxiliaryLiftFirstUnionInterface X Y h hS) d ↔
        ref c ≠ ref d) ↔
      ¬ (X.history.interface c ≠ X.history.interface d ↔ ref c ≠ ref d) ∨
        ¬ (Y.history.interface c ≠ Y.history.interface d ↔ ref c ≠ ref d)) ∧
      ¬ (¬ (X.history.interface c ≠ X.history.interface d ↔ ref c ≠ ref d) ∧
        ¬ (Y.history.interface c ≠ Y.history.interface d ↔ ref c ≠ ref d))
  by_cases hx : X.history.interface c = ref c ∧ X.history.interface d = ref d
  · exact test _ _ _ _ (auxiliaryLiftFirstUnionInterface_change_iff X Y h hS) hx
  · have hy : Y.history.interface c = ref c ∧ Y.history.interface d = ref d := by
      by_cases he : X.history.interface c = ref c
      · have hxd : X.history.interface d ≠ ref d := fun hf => hx ⟨he, hf⟩
        exact ⟨auxiliaryLiftFirstFullChangedCube_foreign_eq X Y h d c hd hc hxd,
          auxiliaryLiftFirstFullChangedCube_foreign_eq X Y h d d hd hd hxd⟩
      · exact ⟨auxiliaryLiftFirstFullChangedCube_foreign_eq X Y h c c hc hc he,
          auxiliaryLiftFirstFullChangedCube_foreign_eq X Y h c d hc hd he⟩
    obtain ⟨h₁, h₂⟩ := test Y.history.interface X.history.interface
      (auxiliaryLiftFirstUnionInterface X Y h hS) ref
      (fun e => (auxiliaryLiftFirstUnionInterface_change_iff X Y h hS e).trans or_comm) hy
    exact ⟨h₁.trans or_comm, fun hh => h₂ hh.symm⟩

private theorem binaryEnergy_card_difference {A : Type} (X R : Finset A) :
    (X.card : ℝ) - R.card = (X \ R).card - (R \ X).card := by
  have hX : ((X \ R).card : ℝ) + (X ∩ R).card = X.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter X R
  have hR : ((R \ X).card : ℝ) + (X ∩ R).card = R.card := by
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter R X
  linarith

private theorem binaryContactChange_of_bondChange (A B C R : Prop)
    (h : (¬ (C ↔ R) ↔ ¬ (A ↔ R) ∨ ¬ (B ↔ R)) ∧ ¬ (¬ (A ↔ R) ∧ ¬ (B ↔ R))) :
    (C ∧ ¬ R ∨ R ∧ ¬ C ↔ (A ∧ ¬ R ∨ R ∧ ¬ A) ∨ (B ∧ ¬ R ∨ R ∧ ¬ B)) ∧
      ¬ ((A ∧ ¬ R ∨ R ∧ ¬ A) ∧ (B ∧ ¬ R ∨ R ∧ ¬ B)) := by
  tauto

/-- Binary insertion combines disjoint plaquette changes on the contact carrier. -/
theorem auxiliaryLiftFirstUnion_contactChange {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (A B : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (hab : Disjoint (auxiliaryLiftFirstExpandedFaces A) (auxiliaryLiftFirstExpandedFaces B))
    (hs : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) (p : U.family.Plaquette (some s)) :
    let R := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
    let P := interfacePerturbedContactFaces U s A.history.interface
    let Q := interfacePerturbedContactFaces U s B.history.interface
    let W := interfacePerturbedContactFaces U s (auxiliaryLiftFirstUnionHistory A B hab hs).history.interface
    (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R) := by
  let S := U.sectorEquiv s
  let φ := auxiliaryReference S
  let C := auxiliaryLiftFirstUnionHistory A B hab hs
  let R := interfacePerturbedContactFaces U s φ
  let P := interfacePerturbedContactFaces U s A.history.interface
  let Q := interfacePerturbedContactFaces U s B.history.interface
  let W := interfacePerturbedContactFaces U s C.history.interface
  let b := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p)
  have hap (σ : Cube → Bool) (hp : CylPeriodic (auxiliaryPeriodMap S) σ)
      (hf : (auxiliaryInterfacePlaquettes S σ).Finite) :
      p ∈ interfacePerturbedContactFaces U s σ ↔ IsReferencePlaquette σ b := by
    rw [auxiliaryContactFace_equiv_mem U s σ hf p,
      ← interfaceCylinderPlaquetteProjection_liftOne S (U.auxiliaryPlaquetteEquiv s p)]
    exact auxiliaryInterfacePlaquettes_mem_projection_iff hp b
  have hW : p ∈ W ↔ IsReferencePlaquette C.history.interface b :=
    hap _ C.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s C hs)
  have hP : p ∈ P ↔ IsReferencePlaquette A.history.interface b :=
    hap _ A.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s A hs)
  have hQ : p ∈ Q ↔ IsReferencePlaquette B.history.interface b :=
    hap _ B.history.interfaceAdmissible.1 (auxiliaryHistory_plaquettes_finite U s B hs)
  have hR : p ∈ R ↔ IsReferencePlaquette φ b :=
    hap _ (auxiliaryReference_periodic S) (auxiliaryReference_plaquettes_finite S)
  change (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R)
  simp only [Finset.mem_symmDiff, hW, hP, hQ, hR]
  have hbond := auxiliaryLiftFirstUnion_bondChange A B hab hs b
  change (¬ (IsReferencePlaquette C.history.interface b ↔ IsReferencePlaquette φ b) ↔
      ¬ (IsReferencePlaquette A.history.interface b ↔ IsReferencePlaquette φ b) ∨
        ¬ (IsReferencePlaquette B.history.interface b ↔ IsReferencePlaquette φ b)) ∧
    ¬ (¬ (IsReferencePlaquette A.history.interface b ↔ IsReferencePlaquette φ b) ∧
      ¬ (IsReferencePlaquette B.history.interface b ↔ IsReferencePlaquette φ b)) at hbond
  exact binaryContactChange_of_bondChange _ _ _ _ hbond

private theorem binary_card_difference_add {A : Type} (W P Q R : Finset A)
    (hmem : ∀ p, (p ∈ W ∆ R ↔ p ∈ P ∆ R ∨ p ∈ Q ∆ R) ∧ ¬ (p ∈ P ∆ R ∧ p ∈ Q ∆ R)) :
    (W.card : ℝ) - R.card = (P.card - R.card) + (Q.card - R.card) := by
  have hadd : W \ R = (P \ R) ∪ (Q \ R) := by
    ext p
    by_cases hr : p ∈ R
    · simp [hr]
    · simpa only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union,
        hr, not_false_eq_true, and_true, false_and, or_false] using (hmem p).1
  have hrem : R \ W = (R \ P) ∪ (R \ Q) := by
    ext p
    by_cases hr : p ∈ R
    · simpa only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union,
        hr, not_true_eq_false, and_false, true_and, false_or] using (hmem p).1
    · simp [hr]
  have hdadd : Disjoint (P \ R) (Q \ R) := by
    exact Finset.disjoint_left.mpr fun p hp hq => (hmem p).2
      ⟨Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hp)),
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hq))⟩
  have hdrem : Disjoint (R \ P) (R \ Q) := by
    exact Finset.disjoint_left.mpr fun p hp hq => (hmem p).2
      ⟨Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hp)),
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hq))⟩
  rw [binaryEnergy_card_difference W R, binaryEnergy_card_difference P R,
    binaryEnergy_card_difference Q R, hadd, hrem, Finset.card_union_of_disjoint hdadd,
    Finset.card_union_of_disjoint hdrem]
  push_cast
  ring

/-- Genuine disjoint insertion adds the Ising excess on the actual matching cylinder. -/
theorem auxiliaryLiftFirstUnionHistory_excess_add {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
    (A B : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (hab : Disjoint (auxiliaryLiftFirstExpandedFaces A) (auxiliaryLiftFirstExpandedFaces B))
    (hs : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂
      (U.sectorEquiv s).matching 2) :
    (auxiliaryLiftFirstUnionHistory A B hab hs).history.excess = A.history.excess + B.history.excess := by
  let S := U.sectorEquiv s
  let C := auxiliaryLiftFirstUnionHistory A B hab hs
  let R := interfacePerturbedContactFaces U s (auxiliaryReference S)
  let P := interfacePerturbedContactFaces U s A.history.interface
  let Q := interfacePerturbedContactFaces U s B.history.interface
  let W := interfacePerturbedContactFaces U s C.history.interface
  have hW := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s C hs)
  have hP := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s A hs)
  have hQ := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryHistory_plaquettes_finite U s B hs)
  have hR := interfacePerturbedContactFaces_card_eq_cylEnergy U s _
    (auxiliaryReference_plaquettes_finite S)
  change W.card = _ at hW
  change P.card = _ at hP
  change Q.card = _ at hQ
  change R.card = _ at hR
  change (C.history.excess : ℝ) = A.history.excess + B.history.excess
  unfold CylCompleteHistory.excess
  rw [← hW, ← hP, ← hQ, ← hR]
  exact binary_card_difference_add W P Q R (auxiliaryLiftFirstUnion_contactChange U s A B hab hs)

end Energy

end
end TiltedIsing.Impl.Interface

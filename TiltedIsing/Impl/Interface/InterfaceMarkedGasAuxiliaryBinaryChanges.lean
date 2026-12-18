-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryHistory
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryRecoveryEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Exact union of changed cubes under admissible binary insertion -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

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
  (h : Disjoint (auxiliaryHistoryExpandedFaces X) (auxiliaryHistoryExpandedFaces Y))
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "ref" => auxiliaryReference S
local notation "T" => auxiliaryUnionIntermediate X Y h
local notation "R" => auxiliaryUnionFinal X Y h hS
local notation "I" => auxiliaryUnionInterface X Y h hS

/-- The combined intermediate has precisely the union of the original intermediate changes. -/
theorem auxiliaryUnionIntermediate_change_iff (c : Cube) :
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
  have hs := he.symm ▸ auxiliaryOuterFamily_union_separated X Y h
  rw [X.history.lower.intermediateIsPatch, Y.history.lower.intermediateIsPatch]
  unfold auxiliaryUnionIntermediate
  rw [combineCylAxisDefectFamily_congr he.symm (auxiliaryOuterFamily_union_separated X Y h) hs]
  exact cylRebasedFamilies_change_iff X.history.lower.outerSeparated Y.history.lower.outerSeparated
    Subtype.val Subtype.val hs (fun _ => rfl) (fun _ => rfl) c (ref c)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun a b ha hb =>
      auxiliaryOuterSupports_cross_separated X Y h a b _ _ ha hb (Or.inl rfl)) (by simp)

/-- The combined lower output has precisely the union of the original lower-output changes. -/
theorem auxiliaryUnionFinal_change_iff (c : Cube) :
    R c ≠ ref c ↔
      X.history.lower.finalSurface c ≠ ref c ∨ Y.history.lower.finalSurface c ≠ ref c := by
  by_cases hN : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0
  · let f := auxiliaryUnionInnerDefectLeft X Y h hS hN
    let g := auxiliaryUnionInnerDefectRight X Y h hS hN
    have he : auxiliaryUnionInnerFamily X Y h hS =
        cylRebasedFamily X.history.lower.innerDefects f ∪ cylRebasedFamily Y.history.lower.innerDefects g :=
      dite_eq_left hN
    have hs := he ▸ auxiliaryUnionInnerFamily_separated X Y h hS
    unfold auxiliaryUnionFinal
    rw [X.history.lower.finalIsPatch, Y.history.lower.finalIsPatch,
      combineCylAxisDefectFamily_congr he (auxiliaryUnionInnerFamily_separated X Y h hS) hs]
    exact cylRebasedFamilies_change_iff X.history.lower.innerSeparated Y.history.lower.innerSeparated
      f g hs (fun _ => rfl) (fun _ => rfl) c (ref c)
      (fun d hd => ⟨by
        change cylSingleRebase d.val T c = _
        rw [cylSingleRebase_apply, ite_eq_left hd],
        auxiliaryInnerCollar_foreign_intermediate_eq Y X h.symm d c
          (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist]))⟩)
      (fun d hd => ⟨by
        change cylSingleRebase d.val T c = _
        rw [cylSingleRebase_apply, ite_eq_left hd],
        auxiliaryInnerCollar_foreign_intermediate_eq X Y h d c
          (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist]))⟩)
      (fun a b ha hb => auxiliaryInnerSupports_cross_separated X Y h a b _ _ ha hb (Or.inl rfl))
      (auxiliaryUnionIntermediate_change_iff X Y h c)
  · have hn := not_ne_iff.mp hN
    rw [(auxiliaryUnionFinal_sorting X Y h hS).2 hn, X.innerStep.1 hn, Y.innerStep.1 hn]
    exact auxiliaryUnionIntermediate_change_iff X Y h c

/-- The full inserted interface has exactly the union of the original histories'
changed cubes, including when some lower sorting directions are inactive. -/
theorem auxiliaryUnionInterface_change_iff (c : Cube) :
    I c ≠ ref c ↔ X.history.interface c ≠ ref c ∨ Y.history.interface c ≠ ref c := by
  unfold auxiliaryUnionInterface auxiliaryUnionVerticalFamily
  rw [X.history.interfaceIsPatch, Y.history.interfaceIsPatch]
  exact cylRebasedFamilies_change_iff X.history.verticalSeparated Y.history.verticalSeparated
    (auxiliaryUnionVerticalDefectLeft X Y h hS) (auxiliaryUnionVerticalDefectRight X Y h hS)
    (auxiliaryUnionVerticalFamily_separated X Y h hS) (fun _ => rfl) (fun _ => rfl) c (ref c)
    (fun d hd => ⟨by
      change cylSingleRebase d.val R c = _
      rw [cylSingleRebase_apply, ite_eq_left hd],
      (auxiliaryVerticalCollar_foreign_lower_eq Y hS X h.symm d (axisPlanePoint 2 c)
        (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist])) c.2.2).2⟩)
    (fun d hd => ⟨by
      change cylSingleRebase d.val R c = _
      rw [cylSingleRebase_apply, ite_eq_left hd],
      (auxiliaryVerticalCollar_foreign_lower_eq X hS Y h d (axisPlanePoint 2 c)
        (mem_nbhd2_of_sqStarDist_le hd (by simp [sqStarDist_eq_supDist])) c.2.2).2⟩)
    (fun a b ha hb => auxiliaryVerticalSupports_cross_separated X Y h hS a b _ _ ha hb (Or.inl rfl))
    (auxiliaryUnionFinal_change_iff X Y h hS c)

end
end TiltedIsing.Impl.Interface

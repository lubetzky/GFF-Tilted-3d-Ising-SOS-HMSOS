-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapDefect

/-! # Invariants of the vertical reference swap

The common-footprint rebase preserves the exact changed cubes, transverse
support, and isolated excess (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical

variable {φ ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (d : ↥H.vertical) (hd : H.assignedFootprint (.inr d) ⊆ P)

/-- The changed cubes of a vertical defect survive the common-pattern rebase. -/
theorem interfacePlanarSwap_defect_changes :
    {c | (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d hd).1.1 c ≠
      H.lower.rebaseFinal ψ c} = {c | d.1.1.1 c ≠ H.lower.finalState.1 c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d (hd.trans hψP) c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- The transverse support is unchanged by the common-pattern rebase. -/
theorem interfacePlanarSwap_defect_support :
    axisDefectSupport 2 (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d hd).1.1
      (H.lower.rebaseFinal ψ) = axisDefectSupport 2 d.1.1.1 H.lower.finalState.1 := by
  apply planarHistory_rebaseSpin_support
  intro c hc
  exact interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d (hd.trans hψP) c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- The isolated vertical excess is unchanged by the common-pattern rebase. -/
theorem interfacePlanarSwap_defect_excess :
    (∑' b : Bond, sosLocalityBondWeight
      (interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d hd).1.1
      (H.lower.rebaseFinal ψ) b) =
    ∑' b : Bond, sosLocalityBondWeight d.1.1.1 H.lower.finalState.1 b := by
  exact interfacePlanarSwapVertical_excess_of_localAgreement _ _ _
    (interfacePlanarSwap_vertical_reference_eq_of_commonFootprint H d (hd.trans hψP))

/-- Rebased members retain their identities within the original family. -/
theorem interfacePlanarSwap_defect_injective
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P) :
    Function.Injective (fun d : ↥H.vertical =>
      interfacePlanarSwap_defect_of_commonFootprints H P hP hψP d (hD d)) := by
  intro a b hab
  have hc : {c | a.1.1.1 c ≠ H.lower.finalState.1 c} =
      {c | b.1.1.1 c ≠ H.lower.finalState.1 c} := by
    rw [← interfacePlanarSwap_defect_changes H P hP hψP a (hD a),
      ← interfacePlanarSwap_defect_changes H P hP hψP b (hD b)]
    exact congrArg (fun x => {c | x.1.1 c ≠ H.lower.rebaseFinal ψ c}) hab
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext c
  have he := Set.ext_iff.mp hc c
  simp only [Set.mem_ofPred_eq] at he
  cases ha : a.1.1.1 c <;> cases hb : b.1.1.1 c <;>
    cases hf : H.lower.finalState.1 c <;> simp_all

end TiltedIsing.Impl.Interface

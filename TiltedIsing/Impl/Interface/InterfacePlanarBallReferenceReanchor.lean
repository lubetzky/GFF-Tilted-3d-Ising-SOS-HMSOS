-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarBallReferenceAlignment
public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction

/-! # Reanchoring the contact data of a common tiling patch

In the anchored lifting in the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], a carrier is read in the
same lifted component as its anchor. The following comparison uses the
anchor height difference to align the reference spins of all carrier
bonds above the common orientation patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped ENNReal

/-- The common patch fixes the pair of reference spins of every bond over
the patch after reanchoring the second volume lift. The displacement is
the first anchor height minus the second anchor height. -/
theorem interfaceReference_bond_eq_of_tiling_patch_after_reanchor
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected) (root : S) :
    let m := physicalMatchingEquiv n a b M.1
    let m' := physicalMatchingEquiv n' a' b' N.1
    let k := diagonalTilingRootShift n a b M.1 M.2
    let k' := diagonalTilingRootShift n' a' b' N.1 N.2
    let K := matchingHeight m root.1.1 + k - (matchingHeight m' root.1.1 + k')
    (∀ v ∈ S, m.val v = m'.val v) →
    ∀ g : Bond, (plaquetteEdge g.1 g.2).1 ∈ S →
      (interfaceReferenceSurface M).1 g.1 =
        (interfaceReferenceSurface N).1 (g.1 - sosMixedLiftTranslation K) ∧
      (interfaceReferenceSurface M).1 (g.1 + TiltedIsing.unitVec g.2) =
        (interfaceReferenceSurface N).1 (g.1 + TiltedIsing.unitVec g.2 -
          sosMixedLiftTranslation K) := by
  intro m m' k k' K hchoice g hg
  have hroot : matchingHeight m root.1.1 + k = matchingHeight m' root.1.1 + (k' + K) := by
    dsimp only [K]
    omega
  let ψ := sosMixedLiftTranslateReference K (interfaceReferenceSurface N)
  have hψ := sosMixedLiftTranslate_monotone K (interfaceReferenceSurface N)
    (sosPhysicalImageReference_monotone N)
  exact interfaceReference_bond_eq_of_common_diagonal_faces
    (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M) ψ hψ S
    (fun q hq hqS =>
      (interfaceReferenceFaces_agree_of_tiling_patch_after_shift M N S hS root K
        hchoice hroot q hqS).mp hq) g hg

/-- A common connected tiling patch transports the planar weight to the
reanchored target reference whenever the retained carriers lie over the patch. -/
theorem interfacePlanarSwap_weight_eq_of_tiling_patch_after_reanchor
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (keep : U.family.Label none → Prop)
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected) (root : S) :
    let m := physicalMatchingEquiv n a b M.1
    let m' := physicalMatchingEquiv n' a' b' N.1
    let k := diagonalTilingRootShift n a b M.1 M.2
    let k' := diagonalTilingRootShift n' a' b' N.1 N.2
    let K := matchingHeight m root.1.1 + k - (matchingHeight m' root.1.1 + k')
    let φ := planarHistory_reference (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M)
    let ψ := planarHistory_reference (sosMixedLiftTranslateReference K (interfaceReferenceSurface N))
      (sosMixedLiftTranslate_monotone K _ (sosPhysicalImageReference_monotone N))
    (∀ v ∈ S, m.val v = m'.val v) →
    (∀ x, keep x → U.projectedCarrier none x ⊆ S) →
    ∀ (P : Set OrientedReferenceFace) (hφP : P ⊆ orientedReferenceFaces φ.spin),
      (∀ q ∈ P, (plaquetteEdge q.1.1 q.1.2).1 ∈ S) →
    ∀ H : InterfacePlanarPatternHistory φ P,
      ∃ hψP : P ⊆ orientedReferenceFaces ψ.spin,
        interfacePerturbedPlanarHistoryWeight U β keep
          (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1 =
        interfacePerturbedPlanarHistoryWeight U β keep H.1 := by
  intro m m' k k' K φ ψ hchoice hcarrier P hφP hPS H
  have hroot : matchingHeight m root.1.1 + k = matchingHeight m' root.1.1 + (k' + K) := by
    dsimp only [K]
    omega
  have hψP : P ⊆ orientedReferenceFaces ψ.spin := fun q hq =>
    (interfaceReferenceFaces_agree_of_tiling_patch_after_shift M N S hS root K
      hchoice hroot q (hPS q hq)).mp (hφP hq)
  refine ⟨hψP, interfacePlanarSwap_weight_eq_of_reference_agreement U β keep φ ψ P
    hφP hψP H ?_⟩
  intro x hx p hp
  exact interfaceReference_bond_eq_of_tiling_patch_after_reanchor M N S hS root hchoice
    (U.family.planarPlaquetteEquiv p)
    (hcarrier x hx ⟨p, hp, by simp [projectedPlaquetteTriangles]⟩)

end TiltedIsing.Impl.Interface

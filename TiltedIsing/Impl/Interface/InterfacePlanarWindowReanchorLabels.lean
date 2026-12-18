-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarHistoryReanchorWeight
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowContactPatch

/-! # Contact closure under reanchoring

The diagonal shift changes the cube coordinates in the reference closure
and carrier, while their projected triangles remain fixed (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- A diagonal translation of a planar bond leaves its projected triangles fixed. -/
theorem projectedPlaquetteTriangles_diagonalTranslate (K : ℤ) (b : Bond) :
    projectedPlaquetteTriangles (interfaceTranslateBond (sosMixedLiftTranslation K) b) =
      projectedPlaquetteTriangles b := by
  apply Finset.coe_injective
  rw [projectedPlaquetteTriangles_translateBond, sosMixedLiftTranslation_diagProj]
  ext w
  have hzero (v : HexVertex) : translateHex 0 v = v := by
    rcases v with ⟨u, color⟩
    simp [translateHex]
  change (∃ v ∈ projectedPlaquetteTriangles b, w = translateHex 0 v) ↔ _
  simp only [hzero]
  exact ⟨fun ⟨v, hv, he⟩ => he.symm ▸ hv, fun hw => ⟨w, hw, rfl⟩⟩

/-- Diagonal reanchoring of a planar contact label leaves its triangle
support fixed. -/
theorem interfaceProjectedCarrier_diagonal_shift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : ℤ) (x : U.family.Label none) :
    U.projectedCarrier none (U.translation.shiftLabel none (sosMixedLiftTranslation K) x) =
      U.projectedCarrier none x := by
  let f := interfacePlaquetteTranslate U.family U.sectorEquiv U.auxiliaryPlaquetteEquiv
    none (sosMixedLiftTranslation K)
  have hf (p : U.family.Plaquette none) :
      projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv (f p)) =
        projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv p) := by
    dsimp only [f]
    simp only [interfacePlaquetteTranslate, Equiv.apply_symm_apply]
    exact projectedPlaquetteTriangles_diagonalTranslate K _
  ext v
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨q, hq, rfl⟩ := (U.translation.carrier_shift none _ x p).mp hp
    rw [hf q] at hv
    exact ⟨q, hq, hv⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨f p, (U.translation.carrier_shift none _ x _).mpr ⟨p, hp, rfl⟩, (hf p).symm ▸ hv⟩

/-- The planar test for the actual closed-contact cutoff uses the same
lozenges after shifting both face sets and the label. -/
theorem interfacePlanarContactRetained_diagonal_shift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (K : ℤ) (A F : Set OrientedReferenceFace) (x : U.family.Label none) :
    InterfacePlanarContactRetained U (sosMixedTranslateOrientedFace K '' A)
      (sosMixedTranslateOrientedFace K '' F)
      (U.translation.shiftLabel none (sosMixedLiftTranslation K) x) ↔
    InterfacePlanarContactRetained U A F x := by
  have proj (q : OrientedReferenceFace) :
      projectedPlaquetteTriangles (sosMixedTranslateOrientedFace K q).1 =
        projectedPlaquetteTriangles q.1 :=
    projectedPlaquetteTriangles_diagonalTranslate K q.1
  have hinj : Function.Injective (sosMixedTranslateOrientedFace K) := by
    intro q p he
    have hb : interfaceTranslateBond (sosMixedLiftTranslation K) q.1 =
        interfaceTranslateBond (sosMixedLiftTranslation K) p.1 := congrArg Prod.fst he
    have hs : (sosMixedTranslateOrientedFace K q).2 =
        (sosMixedTranslateOrientedFace K p).2 := congrArg Prod.snd he
    exact Prod.ext (interfaceTranslateBond_injective _ hb) hs
  unfold InterfacePlanarContactRetained
  rw [interfaceProjectedCarrier_diagonal_shift]
  constructor
  · intro h q hq hmeet
    have hm := h _ ⟨q, hq, rfl⟩ (by rwa [proj q])
    obtain ⟨p, hp, he⟩ := hm
    exact hinj he ▸ hp
  · rintro h _ ⟨q, hq, rfl⟩ hmeet
    exact ⟨q, h q hq (by rwa [proj q] at hmeet), rfl⟩

/-- Translation preserves the history weight with the closed-contact
and projected-carrier cutoffs used by the restricted ball kernel. -/
theorem interfacePerturbedPlanarHistoryWeight_diagonal_shift
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ) (K : ℤ)
    (Z : Set HexVertex) (A F : Set OrientedReferenceFace) :
    interfacePerturbedPlanarHistoryWeight U β
      (fun x => U.projectedCarrier none x ⊆ Z ∧
        InterfacePlanarContactRetained U (sosMixedTranslateOrientedFace K '' A)
          (sosMixedTranslateOrientedFace K '' F) x)
      (H.shift (-sosMixedLiftTranslation K)) =
    interfacePerturbedPlanarHistoryWeight U β
      (fun x => U.projectedCarrier none x ⊆ Z ∧ InterfacePlanarContactRetained U A F x) H := by
  apply interfacePerturbedPlanarHistoryWeight_shift_of_retained
  intro x
  rw [neg_neg, interfaceProjectedCarrier_diagonal_shift,
    interfacePlanarContactRetained_diagonal_shift]

/-- Swap on the aligned chart, then undo the diagonal shift on the target.
The retained planar weight agrees with the original weight, with each
contact closure evaluated in its own volume coordinates. -/
theorem interfacePlanarSwap_weight_eq_of_reanchored_contact_cutoff
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected) (root : S)
    (Z : Set HexVertex) (hZ : Z ⊆ S) :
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
    ∀ (A F : Set OrientedReferenceFace) (hφF : F ⊆ orientedReferenceFaces φ.spin),
      (∀ q ∈ F, (plaquetteEdge q.1.1 q.1.2).1 ∈ S) →
    ∀ H : InterfacePlanarPatternHistory φ F,
      ∃ hψF : F ⊆ orientedReferenceFaces ψ.spin,
        interfacePerturbedPlanarHistoryWeight U β (fun x => U.projectedCarrier none x ⊆ Z ∧
          InterfacePlanarContactRetained U (sosMixedTranslateOrientedFace (-K) '' A)
            (sosMixedTranslateOrientedFace (-K) '' F) x)
          (((interfacePlanarSwap_equiv φ ψ F hφF hψF H).1).shift
            (-sosMixedLiftTranslation (-K))) =
        interfacePerturbedPlanarHistoryWeight U β
          (fun x => U.projectedCarrier none x ⊆ Z ∧ InterfacePlanarContactRetained U A F x) H.1 := by
  intro m m' k k' K φ ψ hchoice A F hφF hFS H
  let keep := fun x => U.projectedCarrier none x ⊆ Z ∧ InterfacePlanarContactRetained U A F x
  obtain ⟨hψF, hw⟩ := interfacePlanarSwap_weight_eq_of_tiling_patch_after_reanchor
    U β keep M N S hS root hchoice (fun _ hx => hx.1.trans hZ) F hφF hFS H
  exact ⟨hψF, (interfacePerturbedPlanarHistoryWeight_diagonal_shift U β
    (interfacePlanarSwap_equiv φ ψ F hφF hψF H).1 (-K) Z A F).trans hw⟩

end
end TiltedIsing.Impl.Interface

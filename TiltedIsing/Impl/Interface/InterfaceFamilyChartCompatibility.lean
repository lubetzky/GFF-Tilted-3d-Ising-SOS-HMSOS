-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartCommonExpanded

/-! # Compatibility and expanded overlaps of paired atoms

Old-footprint disjointness and expanded-footprint overlap are read on the
shared planar faces of the actual paired atoms (§3.3.3 [`sec:interface-components`]; Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem chart_disjoint_image_iff
    {F Q : Type*} (q : F → Q) {P A B : Set F} (hi : Set.InjOn q P)
    (hA : A ⊆ P) (hB : B ⊆ P) :
    Disjoint (q '' A) (q '' B) ↔ Disjoint A B := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro hd x hx hy
    exact hd (Set.mem_image_of_mem q hx) (Set.mem_image_of_mem q hy)
  · rintro hd _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hd hx ((hi (hB hy) (hA hx) he) ▸ hy)

variable {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    {ch : InterfaceHistoryChart n a b} {ch' : InterfaceHistoryChart n' a' b'}
    {P : Set OrientedReferenceFace} {hψP : P ⊆ orientedReferenceFaces ψ.1}
    {o : DiagonalPoint} {r : ℝ}

/-- A compatible atom collection stays compatible after the actual chart
swap, provided the target face chart embeds the common patch. -/
theorem InterfaceAtomsCompatible.of_chart_swap
    {B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)}
    {B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)}
    (e : ↥B ≃ ↥B')
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (hi' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P)
    (hB : InterfaceAtomsCompatible B) :
    InterfaceAtomsCompatible B' := by
  intro x hx y hy hxy
  obtain ⟨z, hz⟩ := e.surjective ⟨x, hx⟩
  obtain ⟨w, hw⟩ := e.surjective ⟨y, hy⟩
  obtain ⟨A⟩ := paired z
  obtain ⟨D⟩ := paired w
  have hn : z.1 ≠ w.1 := fun he => hxy (by
    have h := congrArg (fun u : ↥B => (e u).1) (Subtype.ext he)
    simpa only [hz, hw] using h)
  have hsub (K : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
      (hL : ∀ d, K.lower.assignedFootprint d ⊆ P)
      (hV : ∀ d : ↥K.vertical, K.assignedFootprint (.inr d) ⊆ P) :
      (⋃ d, K.assignedFootprint d) ⊆ P := by
    apply Set.iUnion_subset
    intro d
    cases d with
    | inl C =>
      intro q hq
      obtain ⟨u, _, hu⟩ := Set.mem_iUnion₂.mp hq
      exact hL u hu
    | inr d => exact hV d
  obtain ⟨hAz, hAx⟩ := interfaceAtomChartSwap_old_orbits A
  obtain ⟨hDw, hDy⟩ := interfaceAtomChartSwap_old_orbits D
  have hdisj := hB z.1 z.2 w.1 w.2 hn
  rw [hAz, hDw, Set.disjoint_left] at hdisj
  have hd : Disjoint (⋃ d, A.history.assignedFootprint d) (⋃ d, D.history.assignedFootprint d) :=
    Set.disjoint_left.mpr (fun _ hf hg =>
      hdisj (Set.mem_image_of_mem _ hf) (Set.mem_image_of_mem _ hg))
  have ht := (chart_disjoint_image_iff _ hi' (hsub A.history A.lowerFootprint A.verticalFootprint)
    (hsub D.history D.lowerFootprint D.verticalFootprint)).mpr hd
  rw [← hAx, ← hDy, hz, hw] at ht
  exact ht

/-- The actual expanded footprints of two paired atoms have the same
overlap test in both embedded charts. -/
theorem interfaceAtomChartSwap_expanded_disjoint_iff
    {z w : @InterfaceProposedGroupHistory n a b φ hφ}
    {z' w' : @InterfaceProposedGroupHistory n' a' b' ψ hψ}
    (A : InterfaceAtomChartSwap ch ch' P hψP o r z z')
    (D : InterfaceAtomChartSwap ch ch' P hψP o r w w')
    (hA : interfacePlanarExpandedAtomFaces A.history ⊆ P)
    (hD : interfacePlanarExpandedAtomFaces D.history ⊆ P)
    (hi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P)
    (hi' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P) :
    Disjoint (interfacePerturbedExpandedPattern z) (interfacePerturbedExpandedPattern w) ↔
      Disjoint (interfacePerturbedExpandedPattern z') (interfacePerturbedExpandedPattern w') := by
  obtain ⟨hAz, hAz'⟩ := interfaceAtomChartSwap_expanded_orbits_of_common_faces A (hA.trans hψP)
  obtain ⟨hDw, hDw'⟩ := interfaceAtomChartSwap_expanded_orbits_of_common_faces D (hD.trans hψP)
  rw [← Finset.disjoint_coe, ← Finset.disjoint_coe, hAz, hAz', hDw, hDw']
  exact (chart_disjoint_image_iff _ hi hA hD).trans (chart_disjoint_image_iff _ hi' hA hD).symm

/-- The actual expanded overlap graphs of matched families are isomorphic. -/
theorem interfaceExpandedOverlapGraph_iso_of_chart_swap
    {B : Finset (@InterfaceProposedGroupHistory n a b φ hφ)}
    {B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)}
    (e : ↥B ≃ ↥B')
    (paired : ∀ z : ↥B, Nonempty (InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1))
    (hclosed : ∀ z : ↥B, ∀ A : InterfaceAtomChartSwap ch ch' P hψP o r z.1 (e z).1,
      interfacePlanarExpandedAtomFaces A.history ⊆ P)
    (hi : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) P)
    (hi' : Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) P) :
    ∃ g : ((overlapGraph (@interfacePerturbedExpandedPattern n a b φ hφ)).induce (B : Set _)) ≃g
      ((overlapGraph (@interfacePerturbedExpandedPattern n' a' b' ψ hψ)).induce (B' : Set _)),
      ∀ z, g z = e z := by
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, fun _ => rfl⟩
  intro z w
  obtain ⟨A⟩ := paired z
  obtain ⟨D⟩ := paired w
  change ((e z).1 ≠ (e w).1 ∧ ¬ Disjoint (interfacePerturbedExpandedPattern (e z).1)
      (interfacePerturbedExpandedPattern (e w).1)) ↔
    (z.1 ≠ w.1 ∧ ¬ Disjoint (interfacePerturbedExpandedPattern z.1)
      (interfacePerturbedExpandedPattern w.1))
  rw [← (interfaceAtomChartSwap_expanded_disjoint_iff A D (hclosed z A) (hclosed w D) hi hi')]
  exact and_congr
    (not_congr (Subtype.ext_iff.symm.trans (e.injective.eq_iff.trans Subtype.ext_iff))) Iff.rfl

end
end TiltedIsing.Impl.Interface

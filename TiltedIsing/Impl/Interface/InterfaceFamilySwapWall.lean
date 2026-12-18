-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyCopiedWall
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapAssembly

/-! # Vertical wall correspondence across a reference swap

The third-stage wall tests of corresponding copied defects agree on embedded
charts, including singleton incidences (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Corresponding vertical members of the two actual copied histories have
the same wall test wherever both endpoint neighborhoods embed. -/
theorem interfaceCopyHistory_swap_vertical_wall
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    {ψ : PeriodicTorusSurface n' a' b'} {hψ : IsMonotoneSurface ψ.1}
    (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, H.lower.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces (planarHistory_reference ψ hψ).spin)
    (hD : ∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ P)
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (hlow' : (interfacePlanarSwap_history H P hP hψP hD).lower.modificationWindow ⊆ ch'.W)
    (hvert' : ∀ d ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical,
      ∀ c, c ∉ ch'.W → d.1.1 c = (interfacePlanarSwap_history H P hP hψP hD).lower.finalState.1 c)
    (e : ↥H.vertical) (x : Square) (k : Fin 3)
    (hv : ∀ z ∈ ({x, verticalNeighbor x (kindWall k)} : Finset Square), ∀ y,
      sqStarDist z y ≤ 2 → y ∈ ch.V 2 ∩ ch'.V 2) :
    ∃ d ∈ (interfaceCopyHistory ch H hlow hvert).verticalDefects,
    ∃ d' ∈ (interfaceCopyHistory ch' (interfacePlanarSwap_history H P hP hψP hD)
        hlow' hvert').verticalDefects,
      (ThirdValid (axisDefectStackCoverSlots d) ((QuotientAddGroup.mk x : VSlot n a b), k) ↔
       ThirdValid (axisDefectStackCoverSlots d') ((QuotientAddGroup.mk x : VSlot n' a' b'), k)) := by
  let e' := interfacePlanarSwap_defect_of_commonFootprints H P hP hψP e (hD e)
  have he' : e' ∈ (interfacePlanarSwap_history H P hP hψP hD).vertical := by
    change e' ∈ interfacePlanarSwap_family H P hP hψP hD
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  obtain ⟨d, hd, hw⟩ := interfaceCopyHistory_vertical_wall ch H hlow hvert e.1 e.2 x k
    (fun z hz y hy => (hv z hz y hy).1)
  obtain ⟨d', hd', hw'⟩ := interfaceCopyHistory_vertical_wall ch'
    (interfacePlanarSwap_history H P hP hψP hD) hlow' hvert' e' he' x k
    (fun z hz y hy => (hv z hz y hy).2)
  refine ⟨d, hd, d', hd', hw.trans ?_⟩
  apply Iff.trans _ hw'.symm
  change _ ↔ (∃ y ∈ axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _), sqStarDist x y ≤ 2) ∧
    (k = 0 ∨ ∃ y ∈ axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _),
      sqStarDist (verticalNeighbor x (kindWall k)) y ≤ 2)
  simp only [show axisDefectSupport 2 e'.1.1 (H.lower.rebaseFinal _) =
    axisDefectSupport 2 e.1.1.1 H.lower.finalState.1 from
      interfacePlanarSwap_defect_support H P hP hψP e (hD e)]

end
end TiltedIsing.Impl.Interface

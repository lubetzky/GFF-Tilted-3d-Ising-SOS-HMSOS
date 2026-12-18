-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierTests
public import TiltedIsing.Impl.Sos.PlanarHistoryIncidenceEnlargement
public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceInvariants
import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse

/-! # Actual lower slices of two localized planar references

The finite planar reference swap preserves each owner, slot, normal and tile
set. Localizing either history for a periodic copy preserves the same data
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem chartSlice_localizeGraphIso
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (W : Finset Cube) (H : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W) :
    let h := planarHistory_localize φ W hφ H
    ∃ g : h.overlapGraph ≃g H.1.overlapGraph,
      ∀ d v j, H.1.sliceFaces (g d) v j = h.sliceFaces d v j := by
  let h := planarHistory_localize φ W hφ H
  change ∃ g : h.overlapGraph ≃g H.1.overlapGraph,
    ∀ d v j, H.1.sliceFaces (g d) v j = h.sliceFaces d v j
  have he : planarHistory_forget φ W hφ h = H.1 :=
    planarHistory_forget_localize φ W hφ H
  generalize h' : H.1 = F at he ⊢
  cases he
  exact ⟨planarHistory_forgetGraphIso φ W hφ h,
    planarHistory_forget_sliceFaces φ W hφ h⟩

/-- The actual localized incidence families on either side of the planar reference
swap have the same tile sets component by component, in both directions. -/
theorem planarHistory_localized_rebase_componentSliceTiles
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (W W' : Finset Cube)
    (H : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W)
    (P : Set OrientedReferenceFace) (hP : ∀ d, H.1.assignedFootprint d ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hconf : (H.1.rebase (planarHistory_reference ψ hψ) P hP hψP).modificationWindow ⊆ W') :
    let h := planarHistory_localize φ W hφ H
    let h' := planarHistory_localize ψ W' hψ ⟨H.1.rebase (planarHistory_reference ψ hψ) P hP hψP, hconf⟩
    ∃ g : h.overlapGraph ≃g h'.overlapGraph,
      ∀ C : h.overlapGraph.ConnectedComponent,
        let C' := g.connectedComponentEquiv C
        (∀ p : SosPlanarComponentSlice h C, ∃ p' : SosPlanarComponentSlice h' C',
          planarHistory_componentSliceTiles h' W'.finite_toSet p' =
            planarHistory_componentSliceTiles h W.finite_toSet p) ∧
        (∀ p' : SosPlanarComponentSlice h' C', ∃ p : SosPlanarComponentSlice h C,
          planarHistory_componentSliceTiles h' W'.finite_toSet p' =
            planarHistory_componentSliceTiles h W.finite_toSet p) := by
  let F := H.1.rebase (planarHistory_reference ψ hψ) P hP hψP
  let h := planarHistory_localize φ W hφ H
  let h' := planarHistory_localize ψ W' hψ ⟨F, hconf⟩
  obtain ⟨u, hu⟩ := chartSlice_localizeGraphIso φ hφ W H
  obtain ⟨v, hv⟩ := chartSlice_localizeGraphIso ψ hψ W' ⟨F, hconf⟩
  let e := H.1.rebaseGraphIso (planarHistory_reference ψ hψ) P hP hψP
  let g : h.overlapGraph ≃g h'.overlapGraph := (u.trans e).trans v.symm
  have hs (d : h.Defect) (s : Square) (j : Fin 3) :
      h'.sliceFaces (g d) s j = h.sliceFaces d s j := by
    have hg : v (g d) = e (u d) := v.apply_symm_apply (e (u d))
    rw [← hv (g d), hg]
    exact (H.1.rebase_sliceFaces (planarHistory_reference ψ hψ) P hP hψP (u d) s j).trans
      (hu d s j)
  have hf (d : h.Defect) (s : Square × Fin 3) :
      h'.sliceTiles W'.finite_toSet (g d) s = h.sliceTiles W.finite_toSet d s := by
    unfold SosLocalPlanarHistory.sliceTiles
    simp only [hs d s.1 s.2]
  refine ⟨g, ?_⟩
  intro C
  dsimp only
  constructor
  · intro p
    let d := planarHistory_componentSliceDefect h p
    let s := planarHistory_componentSliceSlot h p
    have hd : g d ∈ (g.connectedComponentEquiv C).supp :=
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr
        (planarHistory_componentSlice_mem h p)
    have hp := (h.mem_sliceSlots_iff d s.1 s.2).mp
      (planarHistory_componentSlice_slot_mem h C p)
    have hslot : s ∈ h'.sliceSlots (g d) :=
      (h'.mem_sliceSlots_iff (g d) s.1 s.2).mpr (by
        rw [hs d s.1 s.2]
        exact hp)
    obtain ⟨p', hd', hs'⟩ := planarHistory_componentSlice_exists h' _ (g d) s hd hslot
    refine ⟨p', ?_⟩
    change h'.sliceTiles W'.finite_toSet (planarHistory_componentSliceDefect h' p')
        (planarHistory_componentSliceSlot h' p') = h.sliceTiles W.finite_toSet d s
    rw [hd', hs']
    exact hf d s
  · intro p'
    let d' := planarHistory_componentSliceDefect h' p'
    let d := g.symm d'
    let s := planarHistory_componentSliceSlot h' p'
    have hd : d ∈ C.supp :=
      SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr
        (planarHistory_componentSlice_mem h' p')
    have hd' : g d = d' := g.apply_symm_apply d'
    have hp := (h'.mem_sliceSlots_iff d' s.1 s.2).mp
      (planarHistory_componentSlice_slot_mem h' _ p')
    have hn : (h.sliceFaces d s.1 s.2).Nonempty := by
      rw [← hs d s.1 s.2, hd']
      exact hp
    obtain ⟨p, hdp, hsp⟩ := planarHistory_componentSlice_exists h C d s hd
      ((h.mem_sliceSlots_iff d s.1 s.2).mpr hn)
    refine ⟨p, ?_⟩
    change h'.sliceTiles W'.finite_toSet d' s =
      h.sliceTiles W.finite_toSet (planarHistory_componentSliceDefect h p)
        (planarHistory_componentSliceSlot h p)
    rw [hdp, hsp, ← hd']
    exact hf d s

end
end TiltedIsing.Impl.Transfer

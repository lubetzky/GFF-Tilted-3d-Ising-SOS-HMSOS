-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeWindow

/-! # Reindexing physical site observations

The restricted law records complete geometric groups meeting each site
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); their site-relative records are used by the joint encoder
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A correspondence preserving site incidence, planarity and records preserves
all physical site observations. -/
theorem interfaceKernelLawPhysicalSites_eq_of_group_equiv
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (O : Finset (InterfaceGroupOf M)) (O' : Finset (InterfaceGroupOf M'))
    (A : Finset (ℤ × ℤ)) (e : ↥O ≃ ↥O')
    (hmeet : ∀ G : ↥O, ∀ x ∈ A,
      InterfaceGroupMeets enl G.1 x ↔ InterfaceGroupMeets enl' (e G).1 x)
    (hplanar : ∀ G : ↥O, ∀ x ∈ A,
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles enl G.1) x ↔
      PlanarAt (diagonalLattice n' a' b') (interfaceGroupTriangles enl' (e G).1) x)
    (hdata : ∀ G : ↥O, ∀ x ∈ A,
      interfaceGroupDatum enl G.1 x = interfaceGroupDatum enl' (e G).1 x) :
    interfaceKernelLawPhysicalSites enl O A = interfaceKernelLawPhysicalSites enl' O' A := by
  funext x
  have hp : (∀ G ∈ O.filter (fun G => InterfaceGroupMeets enl G x.1),
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles enl G) x.1) ↔
      (∀ G ∈ O'.filter (fun G => InterfaceGroupMeets enl' G x.1),
      PlanarAt (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G) x.1) := by
    constructor
    · intro h G hG
      let g : ↥O' := ⟨G, (Finset.mem_filter.mp hG).1⟩
      let f := e.symm g
      have hf : InterfaceGroupMeets enl f.1 x.1 :=
        (hmeet f x.1 x.2).2 (by simpa [f, g] using (Finset.mem_filter.mp hG).2)
      have hh := h f.1 (Finset.mem_filter.mpr ⟨f.2, hf⟩)
      simpa [f, g] using (hplanar f x.1 x.2).1 hh
    · intro h G hG
      let g : ↥O := ⟨G, (Finset.mem_filter.mp hG).1⟩
      have hg : InterfaceGroupMeets enl' (e g).1 x.1 :=
        (hmeet g x.1 x.2).1 (Finset.mem_filter.mp hG).2
      exact (hplanar g x.1 x.2).2 (h (e g).1 (Finset.mem_filter.mpr ⟨(e g).2, hg⟩))
  have hi : ((O.filter fun G => InterfaceGroupMeets enl G x.1).image
      fun G => interfaceGroupDatum enl G x.1) =
      ((O'.filter fun G => InterfaceGroupMeets enl' G x.1).image
      fun G => interfaceGroupDatum enl' G x.1) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨G, ⟨hG, hm⟩, hv⟩
      let g : ↥O := ⟨G, hG⟩
      exact ⟨(e g).1, ⟨(e g).2, (hmeet g x.1 x.2).1 hm⟩,
        (hdata g x.1 x.2).symm.trans hv⟩
    · rintro ⟨G, ⟨hG, hm⟩, hv⟩
      let g : ↥O' := ⟨G, hG⟩
      let f := e.symm g
      refine ⟨f.1, ⟨f.2, (hmeet f x.1 x.2).2 ?_⟩, ?_⟩
      · simpa [f, g] using hm
      · exact (hdata f x.1 x.2).trans (by simpa [f, g] using hv)
  simp only [interfaceKernelLawPhysicalSites, interfaceSurfaceDatum]
  by_cases h : ∀ G ∈ O.filter (fun G => InterfaceGroupMeets enl G x.1),
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles enl G) x.1
  · rw [if_pos h, if_pos (hp.mp h), hi]
  · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]

/-- A correspondence of the window-visible groups preserving their site data
identifies the corresponding restrictions of the physical joint encoders. -/
theorem interfaceJointEncode_window_eq_of_group_equiv
    {C C' : ℕ} (U : InterfacePerturbation C) (V : InterfacePerturbation C') (β : ℝ)
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b')
    (X : InterfaceHistoryOf M) (X' : InterfaceHistoryOf M') (A : Finset (ℤ × ℤ)) :
    let enl := interfaceWitnessEnlargement U β M
    let enl' := interfaceWitnessEnlargement V β M'
    let O := interfacePerturbedCompleteObservation enl
      (interfacePerturbedWindowVisible (A.image fun x => quotientHex (diagonalLattice n a b) (blackVertex x))) X
    let O' := interfacePerturbedCompleteObservation enl'
      (interfacePerturbedWindowVisible (A.image fun x => quotientHex (diagonalLattice n' a' b') (blackVertex x))) X'
    ∀ (e : ↥O ≃ ↥O'),
    (∀ G : ↥O, ∀ x ∈ A,
      planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G.1) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' (e G).1) (blackVertex x)) →
    (∀ G : ↥O, ∀ x ∈ A, interfaceGroupDatum enl G.1 x = interfaceGroupDatum enl' (e G).1 x) →
    (fun x : A => (interfaceJointEncode U β M X).1 x.1) =
      (fun x : A => (interfaceJointEncode V β M' X').1 x.1) := by
  intro enl enl' O O' e hc hd
  have hm : ∀ G : ↥O, ∀ x ∈ A,
      InterfaceGroupMeets enl G.1 x ↔ InterfaceGroupMeets enl' (e G).1 x := by
    intro G x hx
    unfold InterfaceGroupMeets
    constructor <;> intro h
    · apply mem_planarPreimage_of_mem_planarComponent
      rw [← hc G x hx]
      exact self_mem_planarComponent h
    · apply mem_planarPreimage_of_mem_planarComponent
      rw [hc G x hx]
      exact self_mem_planarComponent h
  have hp : ∀ G : ↥O, ∀ x ∈ A,
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles enl G.1) x ↔
      PlanarAt (diagonalLattice n' a' b') (interfaceGroupTriangles enl' (e G).1) x := by
    intro G x hx
    unfold PlanarAt
    rw [hc G x hx]
  rw [← interfaceKernelLawPhysicalSites_window_eq_encoder U β M X A,
      ← interfaceKernelLawPhysicalSites_window_eq_encoder V β M' X' A]
  exact interfaceKernelLawPhysicalSites_eq_of_group_equiv enl enl' O O' A e hm hp hd

end
end TiltedIsing.Impl.Interface

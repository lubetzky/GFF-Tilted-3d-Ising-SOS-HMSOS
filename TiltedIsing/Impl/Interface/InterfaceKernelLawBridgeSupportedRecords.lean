-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSupportComparison
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSiteComparison

/-! # Site-record comparison on supported chart codes

The chart-coded restricted laws at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] determine the site
observations at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] when corresponding supported groups have equal
planar components and site records. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A group correspondence for every matching supported code identifies the
restricted site laws. Component equality supplies incidence and planarity. -/
theorem interfaceKernelLawRealizationLaw_eq_of_supported_group_records {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q q' : InterfaceKernelLawRealization U β margin A r b)
    (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
    (root root' : Cube)
    (hcode : (interfaceKernelLawRealizationGroups q).map
        (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) =
      (interfaceKernelLawRealizationGroups q').map
        (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch'))
    (hgroup : ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
      ∀ G' ∈ (interfaceKernelLawRealizationGroups q').support,
      interfaceChartObservationRelative root (interfaceChartObservationCode ch G) =
        interfaceChartObservationRelative root' (interfaceChartObservationCode ch' G') →
      ∃ e : ↥G ≃ ↥G',
        (∀ g : ↥G, ∀ x ∈ A,
          planarComponent (diagonalLattice q.n q.a q.c)
            (interfaceGroupTriangles (interfaceWitnessEnlargement U β q.M) g.1) (blackVertex x) =
          planarComponent (diagonalLattice q'.n q'.a q'.c)
            (interfaceGroupTriangles (interfaceWitnessEnlargement U β q'.M) (e g).1) (blackVertex x)) ∧
        (∀ g : ↥G, ∀ x ∈ A,
          interfaceGroupDatum (interfaceWitnessEnlargement U β q.M) g.1 x =
          interfaceGroupDatum (interfaceWitnessEnlargement U β q'.M) (e g).1 x)) :
    interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  apply interfaceKernelLawRealizationLaw_eq_of_supported_codes q q' ch ch' root root' hcode
  intro G hG G' hG' heq
  obtain ⟨e, hc, hd⟩ := hgroup G hG G' hG' heq
  apply interfaceKernelLawPhysicalSites_eq_of_group_equiv _ _ G G' A e
  · intro g x hx
    unfold InterfaceGroupMeets
    constructor <;> intro h
    · apply mem_planarPreimage_of_mem_planarComponent
      rw [← hc g x hx]
      exact self_mem_planarComponent h
    · apply mem_planarPreimage_of_mem_planarComponent
      rw [hc g x hx]
      exact self_mem_planarComponent h
  · intro g x hx
    unfold PlanarAt
    rw [hc g x hx]
  · exact hd

end
end TiltedIsing.Impl.Interface

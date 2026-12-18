-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeGroups
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSiteFactor

/-! # Comparison on supported chart codes

The restricted site laws at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] agree
when matching supported chart codes give the same site records. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The restricted group law underlying a realization's site observation. -/
def interfaceKernelLawRealizationGroups {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b) :=
  interfacePerturbedRestrictedKernelOfFiniteSum U β q.hn q.M.1 q.M.2
    (interfacePerturbedRetainClosedContactInWindow U q.hn q.M.1 q.M.2 (interfaceReferenceSurface q.M)
      (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
    (interfaceWitnessEnlargement U β q.M)
    (interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
      (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
    (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))))
    q.finite_sum

/-- Matching observations on pairs with equal supported codes induce equal laws.
The decoder is selected only on the support of the first code law. -/
theorem interfaceKernelLaw_pmf_map_eq_of_matching_codes {α α' γ δ : Type*}
    (p : PMF α) (p' : PMF α') (f : α → γ) (f' : α' → γ)
    (g : α → δ) (g' : α' → δ)
    (hc : p.map f = p'.map f')
    (h : ∀ x ∈ p.support, ∀ y ∈ p'.support, f x = f' y → g x = g' y) :
    p.map g = p'.map g' := by
  let decode (z : γ) : δ :=
    if hz : ∃ x ∈ p.support, f x = z then g (Classical.choose hz)
    else g (Classical.choose p.support_nonempty)
  have hleft : ∀ x ∈ p.support, g x = decode (f x) := by
    intro x hx
    have hz : ∃ t ∈ p.support, f t = f x := ⟨x, hx, rfl⟩
    have hy : f x ∈ (p'.map f').support := by
      rw [← hc]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hs := Classical.choose_spec hz
    have h1 := h x hx y hy heq.symm
    have h2 := h (Classical.choose hz) hs.1 y hy (hs.2.trans heq.symm)
    dsimp only [decode]
    rw [dif_pos hz]
    exact h1.trans h2.symm
  have hright : ∀ y ∈ p'.support, g' y = decode (f' y) := by
    intro y hy
    have hz : ∃ x ∈ p.support, f x = f' y := by
      have hm : f' y ∈ (p.map f).support := by
        rw [hc]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
      exact (PMF.mem_support_map_iff _ _ _).mp hm
    have hs := Classical.choose_spec hz
    dsimp only [decode]
    rw [dif_pos hz]
    exact (h (Classical.choose hz) hs.1 y hy hs.2).symm
  calc
    _ = (p.map f).map decode := by
        simpa only [PMF.map_comp, Function.comp_def] using
          interfaceKernelLaw_pmf_map_eq_of_support p g (decode ∘ f) hleft
    _ = (p'.map f').map decode := by rw [hc]
    _ = _ := by
        simpa only [PMF.map_comp, Function.comp_def] using
          (interfaceKernelLaw_pmf_map_eq_of_support p' g' (decode ∘ f') hright).symm

/-- Equal supported codes and equal records on each matching pair suffice for
comparison; no decoder agreement is required outside the supported codes. -/
theorem interfaceKernelLawRealizationLaw_eq_of_supported_codes {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q q' : InterfaceKernelLawRealization U β margin A r b)
    (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
    (root root' : Cube)
    (hcode : (interfaceKernelLawRealizationGroups q).map
        (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) =
      (interfaceKernelLawRealizationGroups q').map
        (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch'))
    (hrecords : ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
      ∀ G' ∈ (interfaceKernelLawRealizationGroups q').support,
      interfaceChartObservationRelative root (interfaceChartObservationCode ch G) =
        interfaceChartObservationRelative root' (interfaceChartObservationCode ch' G') →
      interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q.M) G A =
        interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q'.M) G' A) :
    interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  unfold interfaceKernelLawRealizationLaw interfaceKernelLawRestrictedSites
  exact interfaceKernelLaw_pmf_map_eq_of_matching_codes
    (interfaceKernelLawRealizationGroups q) (interfaceKernelLawRealizationGroups q')
    (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch)
    (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch')
    (fun G => interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q.M) G A)
    (fun G => interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q'.M) G A)
    hcode hrecords

end
end TiltedIsing.Impl.Interface

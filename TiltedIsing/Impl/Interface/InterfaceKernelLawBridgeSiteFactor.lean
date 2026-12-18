-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeMarginComparison

/-! # Site observation factorization for the kernel-law comparison

The restricted law records complete groups (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]); the joint
encoder reads their site-relative records (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The remaining
factorization premise below says precisely that the physical site observation
is recovered from the anchor-relative chart code on the support of each
restricted law. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Maps that agree on the support induce the same probability law. -/
theorem interfaceKernelLaw_pmf_map_eq_of_support {α γ : Type*} (p : PMF α)
    (f g : α → γ) (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  ext y
  simp only [PMF.map_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · have hz : p x = 0 := not_ne_iff.mp hx
    simp [hz]

/-- A common decoder transfers the chart-code law equality to the restricted
site laws when the factorizations hold on the respective supports. -/
theorem interfaceKernelLawRealizationLaw_eq_of_chart_factorization {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q q' : InterfaceKernelLawRealization U β margin A r b)
    (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
    (root root' : Cube)
    (decode : Finset (Finset (Finset (Finset Cube))) → A → InterfaceKernelLawW)
    (hcode :
      (interfacePerturbedRestrictedKernelOfFiniteSum U β q.hn q.M.1 q.M.2
        (interfacePerturbedRetainClosedContactInWindow U q.hn q.M.1 q.M.2 (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfaceWitnessEnlargement U β q.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))))
        q.finite_sum).map (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β q'.hn q'.M.1 q'.M.2
        (interfacePerturbedRetainClosedContactInWindow U q'.hn q'.M.1 q'.M.2 (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfaceWitnessEnlargement U β q'.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q'.n q'.a q'.c) (blackVertex x))))
        q'.finite_sum).map (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch'))
    (hfactor : ∀ groups ∈ (interfacePerturbedRestrictedKernelOfFiniteSum U β q.hn q.M.1 q.M.2
        (interfacePerturbedRetainClosedContactInWindow U q.hn q.M.1 q.M.2 (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfaceWitnessEnlargement U β q.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))))
        q.finite_sum).support,
      interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q.M) groups A =
      decode (interfaceChartObservationRelative root (interfaceChartObservationCode ch groups)))
    (hfactor' : ∀ groups ∈ (interfacePerturbedRestrictedKernelOfFiniteSum U β q'.hn q'.M.1 q'.M.2
        (interfacePerturbedRetainClosedContactInWindow U q'.hn q'.M.1 q'.M.2 (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfaceWitnessEnlargement U β q'.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q'.n q'.a q'.c) (blackVertex x))))
        q'.finite_sum).support,
      interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β q'.M) groups A =
      decode (interfaceChartObservationRelative root' (interfaceChartObservationCode ch' groups))) :
    interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  unfold interfaceKernelLawRealizationLaw interfaceKernelLawRestrictedSites
  calc
    _ = (interfacePerturbedRestrictedKernelOfFiniteSum U β q.hn q.M.1 q.M.2
        (interfacePerturbedRetainClosedContactInWindow U q.hn q.M.1 q.M.2 (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfaceWitnessEnlargement U β q.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
          (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q.n q.a q.c) (blackVertex x))))
        q.finite_sum).map (decode ∘ interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) :=
      interfaceKernelLaw_pmf_map_eq_of_support _ _ _ hfactor
    _ = (interfacePerturbedRestrictedKernelOfFiniteSum U β q'.hn q'.M.1 q'.M.2
        (interfacePerturbedRetainClosedContactInWindow U q'.hn q'.M.1 q'.M.2 (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfaceWitnessEnlargement U β q'.M)
        (interfacePerturbedWindowFaces (interfaceReferenceSurface q'.M)
          (sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r))
        (interfacePerturbedWindowVisible (A.image (fun x => quotientHex (diagonalLattice q'.n q'.a q'.c) (blackVertex x))))
        q'.finite_sum).map (decode ∘ interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch') := by
      simpa only [PMF.map_comp, Function.comp_def] using congrArg (fun p => p.map decode) hcode
    _ = _ := (interfaceKernelLaw_pmf_map_eq_of_support _ _ _ hfactor').symm

end
end TiltedIsing.Impl.Interface

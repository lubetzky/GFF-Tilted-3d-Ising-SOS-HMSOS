-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePatchMargin

/-! # Rooted law comparison using an encoded margin

For §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], this combines the actual
patch construction and the rooted kernel comparison. The stated period,
aspect and radius-dependent margin conditions remain explicit. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- Sufficient encoded margin and the rooted comparison regime give equal
chart-coded restricted laws for realizations of the same patch. -/
theorem interfaceKernelLaw_rootedComparison_of_margin {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℕ),
      ∃ (n₀ m : ℕ), ∀ {margin : ℕ} {A : Finset (ℤ × ℤ)}
        {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
        (q q' : InterfaceKernelLawRealization U β margin A r b),
      n₀ ≤ (q.n : ℕ) → n₀ ≤ (q'.n : ℕ) →
      c * (q.n : ℝ) ≤ q.a → c * (q.n : ℝ) ≤ q.c →
      c * (q'.n : ℝ) ≤ q'.a → c * (q'.n : ℝ) ≤ q'.c →
      m ≤ margin →
      ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ (r : ℝ) / 2) →
      ∃ (S : Finset HexVertex) (root : ↥S),
      let height := matchingHeight (physicalMatchingEquiv q.n q.a q.c q.M.1) root.1.1 +
        diagonalTilingRootShift q.n q.a q.c q.M.1 q.M.2
      let height' := matchingHeight (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1) root.1.1 +
        diagonalTilingRootShift q'.n q'.a q'.c q'.M.1 q'.M.2
      let hn := q.hn
      let hn' := q'.hn
      let T := sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r
      let T' := sosTriangleBall q'.n q'.a q'.c (flatTorusProjection q'.n q'.a q'.c 0) r
      let W := interfacePerturbedWindowFaces (interfaceReferenceSurface q.M) T
      let W' := interfacePerturbedWindowFaces (interfaceReferenceSurface q'.M) T'
      let keep := interfacePerturbedRetainClosedContactInWindow U hn q.M.1 q.M.2 (interfaceReferenceSurface q.M) T
      let keep' := interfacePerturbedRetainClosedContactInWindow U hn' q'.M.1 q'.M.2 (interfaceReferenceSurface q'.M) T'
      let vis := interfacePerturbedWindowVisible (A₀.image (quotientHex (diagonalLattice q.n q.a q.c)))
      let vis' := interfacePerturbedWindowVisible (A₀.image (quotientHex (diagonalLattice q'.n q'.a q'.c)))
      ∃ (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
        (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone q.M)
          U β hn q.M.1 q.M.2 keep W ≠ ⊤)
        (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone q'.M)
          U β hn' q'.M.1 q'.M.2 keep' W' ≠ ⊤),
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn q.M.1 q.M.2 keep
          (interfaceWitnessEnlargement U β q.M) W vis hf).map
          (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn' q'.M.1 q'.M.2 keep'
          (interfaceWitnessEnlargement U β q'.M) W' vis' hf').map
          (interfaceChartObservationRelative (sosMixedLiftTranslation height') ∘ interfaceChartObservationCode ch') := by
  obtain ⟨β₀, hcompare⟩ := interfaceKernelLaw_rootedComparison_of_patch_neighbors U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, hn₀⟩ := hcompare β hβ c hc hc1 r
  obtain ⟨m, hm⟩ := interfaceKernelLaw_rootedPatch_of_margin β r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin A₀ hA₀
  obtain ⟨S, root, hconn, hcover, hblack, hwhite⟩ := hm margin hmargin A
  exact ⟨S, root, hn₀ q q' hq hq' ha hb ha' hb' S root hconn hcover hblack hwhite A₀ hA₀⟩

end
end TiltedIsing.Impl.Interface

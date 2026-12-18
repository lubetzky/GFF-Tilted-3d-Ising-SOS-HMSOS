-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePatch
public import TiltedIsing.Impl.Interface.InterfaceReanchoredRootedKernel

/-! # Rooted comparison for encoded realizations

The base patch records the matching data used in the rooted comparison
at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. This conditional bridge makes
explicit the period, aspect-ratio and patch-containment requirements.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- Equal encoded patches give the rooted theorem's matching agreement, hence
its chart-coded restricted laws agree when the stated geometric regime holds. -/
theorem interfaceKernelLaw_rootedComparison_of_patch_neighbors {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℕ),
      ∃ (n₀ : ℕ), ∀ {margin : ℕ} {A : Finset (ℤ × ℤ)}
        {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
        (q q' : InterfaceKernelLawRealization U β margin A r b),
      n₀ ≤ (q.n : ℕ) → n₀ ≤ (q'.n : ℕ) →
      c * (q.n : ℝ) ≤ q.a → c * (q.n : ℝ) ≤ q.c →
      c * (q'.n : ℝ) ≤ q'.a → c * (q'.n : ℝ) ≤ q'.c →
      ∀ (S : Finset HexVertex) (root : ↥S),
      (honeycomb.induce (S : Set HexVertex)).Connected →
      (∀ v, periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤
        (r : ℝ) + historyRadius β + 9 → v ∈ S) →
      (∀ v ∈ S, v.2 = true → v.1 ∈ interfaceKernelLawPatch margin A r) →
      (∀ v ∈ S, v.2 = false → ∀ i : Fin 3,
        honeycombWhiteNeighborCoord v.1 i ∈ interfaceKernelLawPatch margin A r) →
      ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ (r : ℝ) / 2) →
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
  obtain ⟨β₀, h⟩ := interfaceRestrictedBallKernel_eq_of_rooted_patch U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, hn₀, hcompare⟩ := h β hβ c hc hc1 r (Nat.cast_nonneg r)
  refine ⟨n₀, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' S root hS hcover hblack hwhite A₀ hA₀
  exact hcompare hq hq' q.M q'.M ha hb ha' hb' 0 S root hS hcover
    (interfaceKernelLaw_matching_eq_of_patch_neighbors q q' S hblack hwhite) A₀ hA₀

end
end TiltedIsing.Impl.Interface

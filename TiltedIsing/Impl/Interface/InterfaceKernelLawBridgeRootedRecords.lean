-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeSupportedRecords

/-! # Rooted comparison of site records

The rooted comparison of the restricted group law at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
transfers to the site records of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] when matching supported
chart codes have corresponding group records. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- The sites lie in the inner half of the geometric triangle window.  The
coordinate good-window condition is retained for the realization bounds. -/
def interfaceKernelLawRootedGood (A : Finset (ℤ × ℤ)) (r : ℕ) : Prop :=
  interfaceKernelLawGood A r ∧
    ∀ x ∈ A, periodDistance true (triangleCenter (blackVertex x))
      (0 : DiagonalPoint) ≤ (r : ℝ) / 2

/-- Every finite site set eventually fits in the geometric inner window,
including the offset between sites and triangle centers. -/
theorem interfaceKernelLawRootedGood_eventually (A : Finset (ℤ × ℤ)) :
    ∀ᶠ r in Filter.atTop, interfaceKernelLawRootedGood A r := by
  have h : ∀ x : A, ∀ᶠ r : ℕ in Filter.atTop,
      periodDistance true (triangleCenter (blackVertex x.1)) (0 : DiagonalPoint) ≤ (r : ℝ) / 2 := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt
      (2 * periodDistance true (triangleCenter (blackVertex x.1)) (0 : DiagonalPoint))
    filter_upwards [Filter.eventually_ge_atTop N] with r hr
    have hr' : (N : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  filter_upwards [interfaceKernelLawGood_eventually A, Filter.eventually_all.mpr h] with r hg hr
  exact ⟨hg, fun x hx => hr ⟨x, hx⟩⟩

/-- The rooted comparison reduces equality of the restricted site laws to
localization and matching group records on the chosen charts. -/
theorem interfaceKernelLawRealizationLaw_eq_of_rooted_records {C₀ : ℕ}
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
      interfaceKernelLawRootedGood A r →
      (∀ (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c)
          (root root' : Cube),
        (interfaceKernelLawRealizationGroups q).map
          (interfaceChartObservationRelative root ∘ interfaceChartObservationCode ch) =
        (interfaceKernelLawRealizationGroups q').map
          (interfaceChartObservationRelative root' ∘ interfaceChartObservationCode ch') →
        (∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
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
              interfaceGroupDatum (interfaceWitnessEnlargement U β q'.M) (e g).1 x))) →
      interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q' := by
  obtain ⟨β₀, h⟩ := interfaceKernelLaw_rootedComparison_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, hcompare⟩ := h β hβ c hc hc1 r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hn hn' ha hb ha' hb' hm hA hrecords
  obtain ⟨S, root, ch, ch', hf, hf', hcode⟩ :=
    hcompare q q' hn hn' ha hb ha' hb' hm (A.image blackVertex) (by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact hA.2 x hx)
  let height := matchingHeight (physicalMatchingEquiv q.n q.a q.c q.M.1) root.1.1 +
    diagonalTilingRootShift q.n q.a q.c q.M.1 q.M.2
  let height' := matchingHeight (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1) root.1.1 +
    diagonalTilingRootShift q'.n q'.a q'.c q'.M.1 q'.M.2
  have hcodelaw : (interfaceKernelLawRealizationGroups q).map
      (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
      (interfaceKernelLawRealizationGroups q').map
      (interfaceChartObservationRelative (sosMixedLiftTranslation height') ∘ interfaceChartObservationCode ch') := by
    simpa only [interfaceKernelLawRealizationGroups, Finset.image_image, Function.comp_def] using hcode
  have hgroup := hrecords ch ch' _ _ hcodelaw
  exact interfaceKernelLawRealizationLaw_eq_of_supported_group_records q q' ch ch' _ _ hcodelaw hgroup

end
end TiltedIsing.Impl.Interface

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCodeEquiv
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWindowLocalization
public import TiltedIsing.Impl.Interface.InterfaceBallBox

/-! # Localization on the actual restricted-law support

The window histories underlying the restricted law at §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
have all their observed atoms localized on the common window box chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Every atom in a supported actual restricted observation is localized on
its window box chart, when the box embeds. -/
theorem interfaceKernelLawRealizationGroups_localized_box {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (q.n : ℝ) ≤ q.a) (hb : c * (q.n : ℝ) ≤ q.c)
    (L R : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, R j - L j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (q.n : ℝ))
    (hWbox : ∀ f ∈ interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
        (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r),
      ∃ v ∈ orientedReferenceFaces (interfaceReferenceSurface q.M).1,
        v.1.1 ∈ planarHistory_cubeBox L R ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier q.n q.a q.c) v = f) :
    ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
      ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history
        (interfaceWindowBoxChart q.n q.a q.c c hc hc1 ha hb L R ω hω0 hω hn) := by
  intro G hG
  change G ∈ ((PMF.normalize (interfacePerturbedWindowWeight U β q.hn q.M.1 q.M.2 _ _ _)
    (interfacePerturbedWindowWeight_normalizer_ne_zero U β q.hn q.M.1 q.M.2 _ _ _)
    (ne_top_of_le_ne_top q.finite_sum (interfacePerturbedWindowWeight_sum_le U β q.hn q.M.1 q.M.2 _ _ _))).map
      (interfacePerturbedWindowObservation _ _)).support at hG
  obtain ⟨S, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hG
  intro g hg d hd z hz
  have hg' : g ∈ interfacePerturbedRegroupedComponents S.1.1 (interfaceWitnessEnlargement U β q.M) :=
    (Finset.mem_filter.mp hg).1
  have hzS : z ∈ S.1.1 := by
    rw [← interfacePerturbedRegroupedComponents_flatten S.1.1 (interfaceWitnessEnlargement U β q.M)]
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_biUnion.mpr ⟨g, hg', hd⟩, hz⟩
  apply interfaceWindowHistory_atoms_localized_box c hc hc1 ha hb L R ω hω0 hω hn
    (interfaceWitnessEnlargement U β q.M) _ _ hWbox S z hzS
  intro B
  exact interfaceWitnessEnlargement_cover U β q.M B

/-- The actual ball window admits a chart localizing every supported atom
in the large-period, bounded-slope regime. -/
theorem interfaceKernelLawRealizationGroups_exists_localized_chart {C₀ : ℕ}
    {U : InterfacePerturbation C₀} {β : ℝ} {margin : ℕ} {A : Finset (ℤ × ℤ)}
    {r : ℕ} {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
    (q : InterfaceKernelLawRealization U β margin A r b)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (ha : c * (q.n : ℝ) ≤ q.a) (hb : c * (q.n : ℝ) ≤ q.c)
    (hn : 4 * ((8 * (⌈3 * (r : ℝ)⌉ + 6) : ℤ) : ℝ) + 16 < c * (q.n : ℝ)) :
    ∃ ch : InterfaceHistoryChart q.n q.a q.c,
      ∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
        ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch := by
  obtain ⟨cs, _, hrep⟩ := interfaceWindow_center (interfaceReferenceSurface q.M)
    (sosPhysicalImageReference_monotone q.M) 0 r (by positivity)
  let m : ℤ := 4 * (⌈3 * (r : ℝ)⌉ + 6)
  let ω : ℤ := 8 * (⌈3 * (r : ℝ)⌉ + 6)
  let L : Fin 3 → ℤ := fun j => cubeCoord cs j - m
  let R : Fin 3 → ℤ := fun j => cubeCoord cs j + m
  have hρ : 0 ≤ ⌈3 * (r : ℝ)⌉ := Int.ceil_nonneg (by positivity)
  have hω0 : 0 ≤ ω := by dsimp [ω]; omega
  have hω : ∀ j, R j - L j ≤ ω := by intro j; dsimp [R, L, m, ω]; omega
  have hn' : 4 * (ω : ℝ) + 16 < c * (q.n : ℝ) := hn
  have hbox : ∀ f ∈ interfacePerturbedWindowFaces (interfaceReferenceSurface q.M)
      (sosTriangleBall q.n q.a q.c (flatTorusProjection q.n q.a q.c 0) r),
      ∃ v ∈ orientedReferenceFaces (interfaceReferenceSurface q.M).1,
        v.1.1 ∈ planarHistory_cubeBox L R ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier q.n q.a q.c) v = f := by
    intro f hf
    obtain ⟨v, hv, he, hvbox⟩ := hrep f hf
    refine ⟨v, hv, (planarHistory_mem_cubeBox _ _ _).mpr (fun j => ?_), he⟩
    have hh := abs_le.mp (hvbox j)
    dsimp [L, R, m]
    constructor <;> omega
  exact ⟨interfaceWindowBoxChart q.n q.a q.c c hc hc1 ha hb L R ω hω0 hω hn',
    interfaceKernelLawRealizationGroups_localized_box q c hc hc1 ha hb L R ω hω0 hω hn' hbox⟩

end
end TiltedIsing.Impl.Interface

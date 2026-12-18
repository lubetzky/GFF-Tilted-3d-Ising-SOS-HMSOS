-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePatchMargin
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedRecords
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeReferenceCube
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeLocalization
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea

/-! # Common enlargement faces in realized restricted laws -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG
open scoped Classical ENNReal
noncomputable section

private theorem rooted_supported_groups_common_faces
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℝ), 0 ≤ r →
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀), ∀ {n a b n' a' b' : ℕ+}
      (hlarge : n₀ ≤ (n : ℕ)) (hlarge' : n₀ ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b'),
      ∀ (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
        (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b'),
    ∀ (o : DiagonalPoint),
    let hn₃ := hn₀.trans hlarge
    let hn₃' := hn₀.trans hlarge'
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (S : Finset HexVertex) (root : ↥S),
      (honeycomb.induce (S : Set HexVertex)).Connected →
      (∀ v, periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 9 → v ∈ S) →
      (∀ v ∈ S, (physicalMatchingEquiv n a b M.1).val v =
        (physicalMatchingEquiv n' a' b' M'.1).val v) →
    let height := matchingHeight (physicalMatchingEquiv n a b M.1) root.1.1 +
      diagonalTilingRootShift n a b M.1 M.2
    let height' := matchingHeight (physicalMatchingEquiv n' a' b' M'.1) root.1.1 +
      diagonalTilingRootShift n' a' b' M'.1 M'.2
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    let ω : ℤ := 8 * (⌈3 * r⌉ + 6)
    let J := height - height'
    ∃ (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ))
      (L B L' B' : Fin 3 → ℤ) (hω0 : 0 ≤ ω)
      (hω : ∀ j, B j - L j ≤ ω) (hω' : ∀ j, B' j - L' j ≤ ω)
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      let ch := interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn
      let ch' := interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' hn'
      (∀ f ∈ W, ∃ q : OrientedReferenceFace, q ∈ orientedReferenceFaces φ.1 ∧
        q.1.1 ∈ planarHistory_cubeBox L B ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) q = f) ∧
      (∀ f ∈ W', ∃ q : OrientedReferenceFace, q ∈ orientedReferenceFaces ψ.1 ∧
        q.1.1 ∈ planarHistory_cubeBox L' B' ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') q = f) ∧
      ((interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
       (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J) ∘ interfaceChartObservationCode ch')) ∧
      InterfaceReanchoredGroupLifts E E' ch ch' J (sosMixedLiftTranslation height) o r (r + historyRadius β + 10)
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf)
        (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf') := by
  obtain ⟨β₀, compare⟩ := interfaceRestrictedBallKernel_supported_groups_common_faces_of_reanchored_common_ball U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r hr
  let K : ℤ := ⌈3 * r⌉ + 6
  let ω : ℤ := 8 * K
  let D : ℤ := 49 * K + 8
  let B₁ : ℝ := (4 * (ω : ℝ) + 16) / c
  let B₂ : ℝ := 6 * ((D : ℝ) + 8)
  let B₃ : ℝ := 6 * (r + historyRadius β + 10)
  let B₄ : ℝ := 3 * historyRadius β / interfaceCoverc
  let B : ℝ := max 3 (max B₁ (max B₂ (max B₃ B₄)))
  obtain ⟨n₀, hlarge₀⟩ := exists_nat_gt B
  have h3 : (3 : ℝ) < n₀ := (le_max_left _ _).trans_lt hlarge₀
  have hn₀ : 3 ≤ n₀ := by exact_mod_cast h3.le
  refine ⟨n₀, hn₀, ?_⟩
  intro n a b n' a' b' hlarge hlarge' M M' ha hb ha' hb' o hn₃ hn₃' φ ψ
    S root hS hcover hchoice height height' A₀ hA₀
  have small {m x y : ℕ+} (hm : n₀ ≤ (m : ℕ)) :
      4 * (ω : ℝ) + 16 < c * (m : ℝ) ∧ B₂ < (m : ℝ) ∧ B₃ < (m : ℝ) ∧
      historyRadius β ≤ interfaceCoverc * flatTorusSystole m x y := by
    have hm' : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ht : B < (m : ℝ) := hlarge₀.trans_le hm'
    have h₁ : B₁ < (m : ℝ) := (le_max_left B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have hmid := (le_max_right B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have h₂ : B₂ < (m : ℝ) := (le_max_left B₂ _).trans_lt hmid
    have hlast := (le_max_right B₂ _).trans_lt hmid
    have h₃ : B₃ < (m : ℝ) := (le_max_left B₃ _).trans_lt hlast
    have h₄ : B₄ < (m : ℝ) := (le_max_right B₃ _).trans_lt hlast
    have hpos := interfaceCover_spec.2.1
    have hR : 3 * historyRadius β < (m : ℝ) * interfaceCoverc := (div_lt_iff₀ hpos).mp h₄
    have hl : historyRadius β ≤ interfaceCoverc * ((m : ℝ) / 3) := by
      rw [← mul_div_assoc, mul_comm interfaceCoverc]
      linarith
    exact ⟨by simpa only [mul_comm] using (div_lt_iff₀ hc).mp h₁, h₂, h₃,
      hl.trans (mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third m x y) hpos.le)⟩
  obtain ⟨hn, hnD, ht, hs⟩ := small (x := a) (y := b) hlarge
  obtain ⟨hn', hnD', ht', hs'⟩ := small (x := a') (y := b') hlarge'
  let J := height - height'
  refine ⟨hn, hn', ?_⟩
  refine compare β hβ hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr hn hn' hnD hnD'
    ht ht' hs hs' J (sosMixedLiftTranslation height) (fun q h => ?_) A₀ hA₀
  exact interfaceReferenceFaces_agree_of_tiling_patch_after_shift M M' S hS root J hchoice
    (by dsimp only [J, height, height']; omega) q (hcover _ h)

/-- Realizations of one encoded patch admit matching supported physical group
lists. For each matched group the same planar enlargement projects to both
actual enlarged patterns, with the second projection using the root-height
offset. The same translation aligns the reference cubes at the observed
sites (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_supported_groups_common_faces_referenceCubes_of_margin {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℕ),
      ∃ (n₀ m : ℕ), ∀ {margin : ℕ} {A : Finset (ℤ × ℤ)}
        {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
        (q q' : InterfaceKernelLawRealization U β margin A r b),
      n₀ ≤ (q.n : ℕ) → n₀ ≤ (q'.n : ℕ) →
      ∀ (ha : c * (q.n : ℝ) ≤ q.a) (hb : c * (q.n : ℝ) ≤ q.c)
        (ha' : c * (q'.n : ℝ) ≤ q'.a) (hb' : c * (q'.n : ℝ) ≤ q'.c),
      m ≤ margin →
      interfaceKernelLawRootedGood A r →
      ∃ (S : Finset HexVertex) (root : ↥S)
        (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c),
      let height := matchingHeight (physicalMatchingEquiv q.n q.a q.c q.M.1) root.1.1 +
        diagonalTilingRootShift q.n q.a q.c q.M.1 q.M.2
      let height' := matchingHeight (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1) root.1.1 +
        diagonalTilingRootShift q'.n q'.a q'.c q'.M.1 q'.M.2
      let J := height - height'
      ((interfaceKernelLawRealizationGroups q).map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
       (interfaceKernelLawRealizationGroups q').map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J) ∘
          interfaceChartObservationCode ch')) ∧
      (∀ G ∈ (interfaceKernelLawRealizationGroups q).support,
        ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch) ∧
      (∀ G ∈ (interfaceKernelLawRealizationGroups q').support,
        ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch') ∧
      InterfaceReanchoredGroupLifts (interfaceWitnessEnlargement U β q.M)
          (interfaceWitnessEnlargement U β q'.M) ch ch' J (sosMixedLiftTranslation height) 0 r
          (r + historyRadius β + 10)
          (interfaceKernelLawRealizationGroups q) (interfaceKernelLawRealizationGroups q') ∧
        ∀ x ∈ A, referenceCube (interfaceReferenceSurface q.M).1 x =
          referenceCube (interfaceReferenceSurface q'.M).1 x + sosMixedLiftTranslation J := by
  obtain ⟨β₀, compare⟩ := rooted_supported_groups_common_faces U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, hn₀, hn⟩ := compare β hβ c hc hc1 r (Nat.cast_nonneg r)
  obtain ⟨m, hm⟩ := interfaceKernelLaw_matching_rootedPatch_of_margin U β r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin hA
  obtain ⟨S, root, hS, hcover, hchoice⟩ := hm margin hmargin A b q q'
  obtain ⟨hnbox, hnbox', L, B, L', B', hω0, hω, hω', hf, hf', hbox, hbox', hcode, hmatch⟩ :=
    hn hq hq' q.M q'.M ha hb ha' hb' 0 S root hS hcover
      hchoice (A.image blackVertex)
      (by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact hA.2 x hx)
  refine ⟨S, root, interfaceWindowBoxChart q.n q.a q.c c hc hc1 ha hb L B _ hω0 hω hnbox,
    interfaceWindowBoxChart q'.n q'.a q'.c c hc hc1 ha' hb' L' B' _ hω0 hω' hnbox', ?_⟩
  intro height height' J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [interfaceKernelLawRealizationGroups, Finset.image_image, Function.comp_def] using hcode
  · exact interfaceKernelLawRealizationGroups_localized_box q c hc hc1 ha hb L B _ hω0 hω hnbox hbox
  · exact interfaceKernelLawRealizationGroups_localized_box q' c hc hc1 ha' hb' L' B' _ hω0 hω' hnbox' hbox'
  · simpa only [interfaceKernelLawRealizationGroups, Finset.image_image, Function.comp_def] using hmatch
  · intro x hx
    have hxS : blackVertex x ∈ S := by
      apply hcover
      have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
      linarith [hA.2 x hx, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact interfaceReferenceCube_eq_add_of_rooted_patch q.M q'.M S hS hchoice root J
      (by dsimp only [J, height, height']; omega) x hxS

/-- Realizations of one encoded patch admit matching supported physical group
lists. For each matched group the same planar enlargement projects to both
actual enlarged patterns, with the second projection using the root-height
offset (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_supported_groups_common_faces_of_margin {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℕ),
      ∃ (n₀ m : ℕ), ∀ {margin : ℕ} {A : Finset (ℤ × ℤ)}
        {b : interfaceKernelLawPatch margin A r → InterfaceKernelLawV}
        (q q' : InterfaceKernelLawRealization U β margin A r b),
      n₀ ≤ (q.n : ℕ) → n₀ ≤ (q'.n : ℕ) →
      ∀ (ha : c * (q.n : ℝ) ≤ q.a) (hb : c * (q.n : ℝ) ≤ q.c)
        (ha' : c * (q'.n : ℝ) ≤ q'.a) (hb' : c * (q'.n : ℝ) ≤ q'.c),
      m ≤ margin →
      interfaceKernelLawRootedGood A r →
      ∃ (S : Finset HexVertex) (root : ↥S)
        (ch : InterfaceHistoryChart q.n q.a q.c) (ch' : InterfaceHistoryChart q'.n q'.a q'.c),
      let height := matchingHeight (physicalMatchingEquiv q.n q.a q.c q.M.1) root.1.1 +
        diagonalTilingRootShift q.n q.a q.c q.M.1 q.M.2
      let height' := matchingHeight (physicalMatchingEquiv q'.n q'.a q'.c q'.M.1) root.1.1 +
        diagonalTilingRootShift q'.n q'.a q'.c q'.M.1 q'.M.2
      let J := height - height'
      InterfaceReanchoredGroupLifts (interfaceWitnessEnlargement U β q.M)
          (interfaceWitnessEnlargement U β q'.M) ch ch' J (sosMixedLiftTranslation height) 0 r
          (r + historyRadius β + 10)
          (interfaceKernelLawRealizationGroups q) (interfaceKernelLawRealizationGroups q') := by
  obtain ⟨β₀, compare⟩ := interfaceKernelLaw_supported_groups_common_faces_referenceCubes_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, compareAtRadius⟩ := compare β hβ c hc hc1 r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin hA
  obtain ⟨S, root, ch, ch', _, _, _, hgroups, _⟩ :=
    compareAtRadius q q' hq hq' ha hb ha' hb' hmargin hA
  exact ⟨S, root, ch, ch', hgroups⟩

end
end TiltedIsing.Impl.Interface

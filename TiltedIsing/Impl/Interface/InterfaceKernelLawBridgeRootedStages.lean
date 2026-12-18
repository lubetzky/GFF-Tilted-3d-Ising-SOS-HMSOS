-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeFaceComponent
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedEnlargement
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeExcess
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeLowerStages
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRootedColumnRecords

/-! # Stage records of reanchored groups

Statement for the partial kernel-law bridge (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For each fixed radius, sufficiently large periods and a sufficient patch margin,
the theorem compares actual supported groups of two realizations of the same patch.
The group pairing preserves the chart codes and planar components, and the root-height
difference aligns the reference cubes. Over the common chart neighbourhood the first two
stage-change predicates agree after that shift. The embedded triangle patch also
identifies the actual changed representatives over each component. On the same
matching the common vertical footprint identifies the selected support columns,
so all three reference-relative stage records agree.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

private theorem rooted_change_mem_sheet_of_diagonal_inj
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (H : CompleteInterfaceHistory n a b φ hφ)
    (hloc : InterfaceHistoryLocalized H ch) (T : Set HexVertex)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) T)
    (hW : ∀ w ∈ ch.W, blackVertex (diagProj w) ∈ T)
    (u : Cube) (hu : blackVertex (diagProj u) ∈ T)
    (h : H.lower.intermediate u ≠ φ.1 u ∨ H.lower.finalSurface u ≠ H.lower.intermediate u) :
    u ∈ ch.W := by
  by_contra hnot
  have hq : (QuotientAddGroup.mk u : Cube ⧸ physicalLattice n a b) ∉
      QuotientAddGroup.mk '' (ch.W : Set Cube) := by
    rintro ⟨w, hw, he⟩
    have hp : w - u ∈ physicalLattice n a b := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hπ : quotientHex (diagonalLattice n a b) (blackVertex (diagProj w)) =
        quotientHex (diagonalLattice n a b) (blackVertex (diagProj u)) := by
      apply (quotientHex_eq_iff _ _ _).mpr
      refine ⟨?_, rfl⟩
      rw [diagonalLattice_eq_map]
      exact ⟨w - u, hp, diagonalProjection.map_sub w u⟩
    have hproj := congrArg Prod.fst (hi (hW w hw) hu hπ)
    have hwu : w = u := by
      apply sub_eq_zero.mp
      apply diagonalProjection_injOn n a b hp (zero_mem _)
      rw [map_sub, map_zero]
      exact sub_eq_zero.mpr hproj
    exact hnot (hwu ▸ hw)
  have hs := hloc.lower u hq
  exact h.elim (fun h₁ => h₁ hs.1) (fun h₂ => h₂ (hs.2.trans hs.1.symm))

/-- On the common injective chart neighbourhood, the actual atom pairing compares
both lower-stage predicates after aligning the right reference. -/
private theorem rooted_lowerChanges_of_atom_swap
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (g : InterfaceGroupOf M) (g' : InterfaceGroupOf M')
    (ch : InterfaceHistoryChart n a b) (cha : InterfaceHistoryChart n' a' b')
    (J : ℤ) (hW : ch.W = cha.W)
    (F : Set OrientedReferenceFace)
    (hF : F ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J (interfaceReferenceSurface M')).1)
    (o : DiagonalPoint) (r : ℝ)
    (f : ↥(interfaceGroupAtoms g) ≃ ↥(interfaceGroupAtoms g'))
    (hf : ∀ z, Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1 ((f z).1.diagonalTranslate J)))
    (T : Set HexVertex)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) T)
    (hia : Set.InjOn (quotientHex (diagonalLattice n' a' b')) T)
    (hbound : ∀ u ∈ ch.W, blackVertex (diagProj u) ∈ T)
    (u : Cube) (hu : blackVertex (diagProj u) ∈ T) :
    (u ∈ interfaceGroupFirstStageSet g ↔
      u - sosMixedLiftTranslation J ∈ interfaceGroupFirstStageSet g') ∧
    (u ∈ interfaceGroupSecondStageSet g ↔
      u - sosMixedLiftTranslation J ∈ interfaceGroupSecondStageSet g') := by
  have hpair (z : ↥(interfaceGroupAtoms g)) :
      (z.1.history.lower.intermediate u ≠ (interfaceReferenceSurface M).1 u ↔
        (f z).1.history.lower.intermediate (u - sosMixedLiftTranslation J) ≠
          (interfaceReferenceSurface M').1 (u - sosMixedLiftTranslation J)) ∧
      (z.1.history.lower.finalSurface u ≠ z.1.history.lower.intermediate u ↔
        (f z).1.history.lower.finalSurface (u - sosMixedLiftTranslation J) ≠
          (f z).1.history.lower.intermediate (u - sosMixedLiftTranslation J)) := by
    obtain ⟨S⟩ := hf z
    have onSheets :
        (z.1.history.lower.intermediate u ≠ (interfaceReferenceSurface M).1 u ↔
          ((f z).1.diagonalTranslate J).history.lower.intermediate u ≠
            (sosMixedLiftTranslateReference J (interfaceReferenceSurface M')).1 u) ∧
        (z.1.history.lower.finalSurface u ≠ z.1.history.lower.intermediate u ↔
          ((f z).1.diagonalTranslate J).history.lower.finalSurface u ≠
            ((f z).1.diagonalTranslate J).history.lower.intermediate u) := by
      by_cases h : u ∈ ch.W
      · exact interfaceAtomChartSwap_lowerChanges_on_sheets S u h (hW ▸ h)
      · have hleft : InterfaceHistoryLocalized z.1.history ch := by
          rw [S.leftCopy]
          exact interfaceCopyHistory_localized ch S.history S.lowerConfined S.verticalConfined
        have hright : InterfaceHistoryLocalized ((f z).1.diagonalTranslate J).history cha := by
          rw [S.rightCopy]
          exact interfaceCopyHistory_localized cha _ S.lowerConfined' S.verticalConfined'
        have hl := fun hchg => h
          (rooted_change_mem_sheet_of_diagonal_inj ch _ hleft T hi hbound u hu hchg)
        have hr := fun hchg => h (hW.symm ▸
          rooted_change_mem_sheet_of_diagonal_inj cha _ hright T hia
            (fun w hw => hbound w (hW.symm ▸ hw)) u hu hchg)
        exact ⟨iff_of_false (fun hchg => hl (Or.inl hchg)) (fun hchg => hr (Or.inl hchg)),
          iff_of_false (fun hchg => hl (Or.inr hchg)) (fun hchg => hr (Or.inr hchg))⟩
    change (_ ↔ sosMixedLiftTranslateConfiguration J (f z).1.history.lower.intermediate u ≠
        sosMixedLiftTranslateConfiguration J (interfaceReferenceSurface M').1 u) ∧
      (_ ↔ sosMixedLiftTranslateConfiguration J (f z).1.history.lower.finalSurface u ≠
        sosMixedLiftTranslateConfiguration J (f z).1.history.lower.intermediate u) at onSheets
    simpa only [sosMixedLiftTranslateConfiguration_apply] using onSheets
  constructor
  · change (∃ z ∈ interfaceGroupAtoms g, _) ↔ (∃ z ∈ interfaceGroupAtoms g', _)
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2, (hpair ⟨z, hz⟩).1.mp h⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨w, hw⟩ := f.surjective ⟨z, hz⟩
      exact ⟨w.1, w.2, (hpair w).1.mpr (by simpa only [hw] using h)⟩
  · change (∃ z ∈ interfaceGroupAtoms g, _) ↔ (∃ z ∈ interfaceGroupAtoms g', _)
    constructor
    · rintro ⟨z, hz, h⟩
      exact ⟨(f ⟨z, hz⟩).1, (f ⟨z, hz⟩).2, (hpair ⟨z, hz⟩).2.mp h⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨w, hw⟩ := f.surjective ⟨z, hz⟩
      exact ⟨w.1, w.2, (hpair w).2.mpr (by simpa only [hw] using h)⟩

private theorem rooted_lowerStageRecords_eq_of_aligned_changes
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (E : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (E' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (g : InterfaceGroupOf M) (g' : InterfaceGroupOf M') (x : ℤ × ℤ) (J : ℤ) :
    let S := planarComponent (diagonalLattice n a b) (interfaceGroupTriangles E g) (blackVertex x)
    let S' := planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles E' g') (blackVertex x)
    let d := sosMixedLiftTranslation J
    S = S' →
    referenceCube (interfaceReferenceSurface M).1 x =
      referenceCube (interfaceReferenceSurface M').1 x + d →
    (∀ u, CubeOver S u →
      (u ∈ interfaceGroupFirstStageSet g ↔ u - d ∈ interfaceGroupFirstStageSet g') ∧
      (u ∈ interfaceGroupSecondStageSet g ↔ u - d ∈ interfaceGroupSecondStageSet g')) →
    (interfaceGroupDatum E g x).firstStageChanges = (interfaceGroupDatum E' g' x).firstStageChanges ∧
    (interfaceGroupDatum E g x).secondStageChanges = (interfaceGroupDatum E' g' x).secondStageChanges := by
  intro S S' d hS href hchanges
  have hsets (C C' : Set Cube) (h : ∀ u, CubeOver S u → (u ∈ C ↔ u - d ∈ C')) :
      planarRelativeCubeFinset (diagonalLattice n a b) (interfaceGroupTriangles E g)
        C x (referenceCube (interfaceReferenceSurface M).1 x) =
      planarRelativeCubeFinset (diagonalLattice n' a' b') (interfaceGroupTriangles E' g')
        C' x (referenceCube (interfaceReferenceSurface M').1 x) := by
    have he :
        planarRelativeCubes (diagonalLattice n a b) (interfaceGroupTriangles E g)
          C x (referenceCube (interfaceReferenceSurface M).1 x) =
        planarRelativeCubes (diagonalLattice n' a' b') (interfaceGroupTriangles E' g')
          C' x (referenceCube (interfaceReferenceSurface M').1 x) := by
      ext v
      let u := referenceCube (interfaceReferenceSurface M).1 x + v
      have hu : referenceCube (interfaceReferenceSurface M').1 x + v = u - d := by
        dsimp only [u]
        rw [href]
        abel
      have hproj : diagProj (-d) = 0 := by
        change diagonalProjection (-d) = 0
        rw [map_neg]
        exact neg_eq_zero.mpr (sosMixedLiftTranslation_diagProj J)
      have hover : CubeOver S (u - d) ↔ CubeOver S u := by
        unfold CubeOver
        simp only [sub_eq_add_neg, hexTri_vertical u (-d) hproj]
      change u ∈ C ∧ CubeOver S u ↔
        _ + v ∈ C' ∧ CubeOver S' (_ + v)
      rw [← hS, hu, hover]
      exact and_congr_left fun hc => h u hc
    unfold planarRelativeCubeFinset
    rw [he]
  exact ⟨hsets _ _ (fun u hu => (hchanges u hu).1), hsets _ _ (fun u hu => (hchanges u hu).2)⟩

/-- The atom pairing from the reanchored comparison preserves the sum of
the natural excesses recorded by the group encoder. -/
private theorem rooted_group_excess_eq_of_atom_swap
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (g : InterfaceGroupOf M) (g' : InterfaceGroupOf M')
    (ch : InterfaceHistoryChart n a b) (cha : InterfaceHistoryChart n' a' b')
    (J : ℤ) (F : Set OrientedReferenceFace)
    (hF : F ⊆ orientedReferenceFaces (sosMixedLiftTranslateReference J (interfaceReferenceSurface M')).1)
    (o : DiagonalPoint) (r : ℝ)
    (f : ↥(interfaceGroupAtoms g) ≃ ↥(interfaceGroupAtoms g'))
    (hf : ∀ z, Nonempty (InterfaceAtomChartSwap ch cha F hF o r z.1 ((f z).1.diagonalTranslate J)))
    (E : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (E' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (x : ℤ × ℤ) :
    (interfaceGroupDatum E g x).excess = (interfaceGroupDatum E' g' x).excess := by
  change (∑ z ∈ interfaceGroupAtoms g, ⌊z.history.excess⌋₊) =
    ∑ z ∈ interfaceGroupAtoms g', ⌊z.history.excess⌋₊
  rw [← Finset.sum_coe_sort (interfaceGroupAtoms g), ← Finset.sum_coe_sort (interfaceGroupAtoms g')]
  rw [← f.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨H⟩ := hf z
  let w := (f z).1
  have hex := interfaceKernelLawAtomExcess_eq_of_chart_swap H
  have hshift : (w.diagonalTranslate J).history.excess = w.history.excess := by
    obtain ⟨k, hk, _⟩ := w.history.interfaceAdmissible
    obtain ⟨l, hl⟩ := (interfaceReferenceSurface M').2
    change (TiltedIsing.isingEnergy n' (sosMixedLiftTranslateConfiguration J w.history.interface) : ℝ) -
      TiltedIsing.isingEnergy n' (sosMixedLiftTranslateConfiguration J (interfaceReferenceSurface M').1) =
      w.history.excess
    rw [sosMixedLiftTranslate_isingEnergy k _ hk J, sosMixedLiftTranslate_isingEnergy l _ hl J]
    rfl
  exact hex.trans (congrArg Nat.floor hshift)

/-- Actual supported groups of two realizations of the same patch have matching
chart codes, planar components, reference cubes up to the root shift, all three
stage records, and excess. The same atom pairing supplies the stage and excess
comparisons (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_supported_groups_stageRecords_excess_of_margin {C₀ : ℕ}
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
      let E := interfaceWitnessEnlargement U β q.M
      let E' := interfaceWitnessEnlargement U β q'.M
      let p := interfaceKernelLawRealizationGroups q
      let p' := interfaceKernelLawRealizationGroups q'
      (p.map (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
       p'.map (interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J) ∘
          interfaceChartObservationCode ch')) ∧
      (∀ G ∈ p.support, ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch) ∧
      (∀ G ∈ p'.support, ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch') ∧
      (∀ x ∈ A, referenceCube (interfaceReferenceSurface q.M).1 x =
        referenceCube (interfaceReferenceSurface q'.M).1 x + sosMixedLiftTranslation J) ∧
      ∀ G ∈ p.support, ∃ G' ∈ p'.support, ∃ K : ↥G ≃ ↥G',
        ∀ g : ↥G,
          interfaceChartObservationRelative (sosMixedLiftTranslation height)
            (interfaceChartObservationCode ch {g.1}) =
          interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J)
            (interfaceChartObservationCode ch' {(K g).1}) ∧
          ∀ x ∈ A,
            planarComponent (diagonalLattice q.n q.a q.c) (interfaceGroupTriangles E g.1)
                (blackVertex x) =
              planarComponent (diagonalLattice q'.n q'.a q'.c) (interfaceGroupTriangles E' (K g).1)
                (blackVertex x) ∧
            (interfaceGroupDatum E g.1 x).firstStageChanges =
              (interfaceGroupDatum E' (K g).1 x).firstStageChanges ∧
            (interfaceGroupDatum E g.1 x).secondStageChanges =
              (interfaceGroupDatum E' (K g).1 x).secondStageChanges ∧
            interfaceGroupThirdStageSet E g.1 x = interfaceGroupThirdStageSet E' (K g).1 x ∧
            (interfaceGroupDatum E g.1 x).excess =
              (interfaceGroupDatum E' (K g).1 x).excess := by
  obtain ⟨β₀, compare⟩ :=
    interfaceKernelLaw_supported_groups_common_faces_referenceCubes_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, hmatch⟩ := compare β hβ c hc hc1 r
  let ρ : ℝ := r + historyRadius β + 10
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (6 * (ρ + 1))
  refine ⟨max n₀ n₁, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin hA
  obtain ⟨S, root, ch, ch', hcodeLaw, hloc, hloc', hlifts, href⟩ :=
    hmatch q q' ((le_max_left _ _).trans hq) ((le_max_left _ _).trans hq')
      ha hb ha' hb' hmargin hA
  refine ⟨S, root, ch, ch', ?_⟩
  intro height height' J E E' p p'
  refine ⟨hcodeLaw, hloc, hloc', href, ?_⟩
  intro G hG
  obtain ⟨G', hG', P, K, _, _, hP, hK⟩ := hlifts G hG
  refine ⟨G', hG', K, ?_⟩
  intro g
  obtain ⟨hcode, ⟨F, hF, f, cha, R, _, hW, hFbound, ⟨hRlarge, hnR, hnR', hbound⟩, hf⟩,
    Q, hQP, hQ, hQ'⟩ := hK g
  refine ⟨hcode, fun x hx => ?_⟩
  let Astar : Set HexVertex :=
    {v | periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ ρ + 1}
  have hsmall {n : ℕ+} (hn : max n₀ n₁ ≤ (n : ℕ)) : 6 * (ρ + 1) < (n : ℕ) := by
    exact hn₁.trans_le (by exact_mod_cast (le_max_right n₀ n₁).trans hn)
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have hxstar : blackVertex x ∈ Astar := by
    change periodDistance true (triangleCenter (blackVertex x)) 0 ≤ ρ + 1
    dsimp only [ρ]
    linarith [hA.2 x hx, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hQbound (v : HexVertex) (hv : v ∈ projectedFootprintTriangleSupport Q) :
      periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ ρ := by
    obtain ⟨f, hf, hv⟩ := hv
    exact hP v ⟨f, hQP hf, hv⟩
  have hT : projectedFootprintTriangleSupport Q ⊆ Astar := by
    intro v hv
    exact (hQbound v hv).trans (by linarith)
  have hstar u (hu : u ∈ projectedFootprintTriangleSupport Q) v (huv : honeycomb.Adj u v) :
      v ∈ Astar := by
    change periodDistance true (triangleCenter v) 0 ≤ ρ + 1
    linarith [hQbound u hu, honeycomb_triangleCenter_step huv,
      periodDistance_diagonal_triangle (triangleCenter v) (triangleCenter u) (0 : DiagonalPoint)]
  have hi := quotientHex_injOn_centerBall (Θ₁ := q.a) (Θ₂ := q.c) 0 _ (hsmall hq)
  have hi' := quotientHex_injOn_centerBall (Θ₁ := q'.a) (Θ₂ := q'.c) 0 _ (hsmall hq')
  have hc := interfaceGroup_planarComponent_eq_of_reanchored_faces E E' g.1 (K g).1
    Astar Q x J hxstar hT hstar hi hi' hQ hQ'
  have hcomp := interfaceGroup_planarComponent_subset_of_embedded_faces
    E g.1 Astar Q x hxstar hT hstar hi hQ
  let T := {v | periodDistance true (triangleCenter v) (0 : DiagonalPoint) ≤ R}
  have hiR : Set.InjOn (quotientHex (diagonalLattice q.n q.a q.c)) T :=
    quotientHex_injOn_centerBall 0 R hnR
  have hiR' : Set.InjOn (quotientHex (diagonalLattice q'.n q'.a q'.c)) T :=
    quotientHex_injOn_centerBall 0 R hnR'
  have hcR : planarComponent (diagonalLattice q.n q.a q.c)
      (interfaceGroupTriangles E g.1) (blackVertex x) ⊆ T :=
    fun v hv => (hQbound v (hcomp hv)).trans hRlarge
  have hchanges : ∀ u, CubeOver (planarComponent (diagonalLattice q.n q.a q.c)
      (interfaceGroupTriangles E g.1) (blackVertex x)) u →
      (u ∈ interfaceGroupFirstStageSet g.1 ↔
        u - sosMixedLiftTranslation J ∈ interfaceGroupFirstStageSet (K g).1) ∧
      (u ∈ interfaceGroupSecondStageSet g.1 ↔
        u - sosMixedLiftTranslation J ∈ interfaceGroupSecondStageSet (K g).1) := by
    intro u hu
    exact rooted_lowerChanges_of_atom_swap g.1 (K g).1 ch cha J hW F hF 0 r f hf
      T hiR hiR' hbound u (hcR (hu 0))
  obtain ⟨hfirst, hsecond⟩ :=
    rooted_lowerStageRecords_eq_of_aligned_changes E E' g.1 (K g).1 x J hc (href x hx) hchanges
  have hFR : projectedFootprintTriangleSupport F ⊆ T := by
    intro v hv
    have hrρ : (r : ℝ) ≤ ρ := by
      change (r : ℝ) ≤ r + historyRadius β + 10
      linarith
    exact (hFbound v hv).trans (hrρ.trans hRlarge)
  exact ⟨hc, hfirst, hsecond,
    interfaceGroupThirdStageSet_eq_of_reanchored_atom_swap E E' g.1 (K g).1 ch cha J F hF
      0 r f hf T x hiR hiR' hFR hc hcR (href x hx),
    rooted_group_excess_eq_of_atom_swap g.1 (K g).1 ch cha J F hF 0 r f hf E E' x⟩

/-- Matched actual supported groups have equal planar components and all three
reference-relative stage records (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_supported_groups_stageRecords_of_margin {C₀ : ℕ}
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
      let E := interfaceWitnessEnlargement U β q.M
      let E' := interfaceWitnessEnlargement U β q'.M
      let p := interfaceKernelLawRealizationGroups q
      let p' := interfaceKernelLawRealizationGroups q'
      (∀ x ∈ A, referenceCube (interfaceReferenceSurface q.M).1 x =
        referenceCube (interfaceReferenceSurface q'.M).1 x + sosMixedLiftTranslation J) ∧
      ∀ G ∈ p.support, ∃ G' ∈ p'.support, ∃ K : ↥G ≃ ↥G',
        ∀ g : ↥G,
          interfaceChartObservationRelative (sosMixedLiftTranslation height)
            (interfaceChartObservationCode ch {g.1}) =
          interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J)
            (interfaceChartObservationCode ch' {(K g).1}) ∧
          ∀ x ∈ A,
            planarComponent (diagonalLattice q.n q.a q.c) (interfaceGroupTriangles E g.1)
                (blackVertex x) =
              planarComponent (diagonalLattice q'.n q'.a q'.c) (interfaceGroupTriangles E' (K g).1)
                (blackVertex x) ∧
            (interfaceGroupDatum E g.1 x).firstStageChanges =
              (interfaceGroupDatum E' (K g).1 x).firstStageChanges ∧
            (interfaceGroupDatum E g.1 x).secondStageChanges =
              (interfaceGroupDatum E' (K g).1 x).secondStageChanges ∧
            interfaceGroupThirdStageSet E g.1 x = interfaceGroupThirdStageSet E' (K g).1 x := by
  obtain ⟨β₀, compare⟩ := interfaceKernelLaw_supported_groups_stageRecords_excess_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, hmatch⟩ := compare β hβ c hc hc1 r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin hA
  obtain ⟨S, root, ch, ch', _, _, _, href, hlists⟩ :=
    hmatch q q' hq hq' ha hb ha' hb' hmargin hA
  refine ⟨S, root, ch, ch', href, ?_⟩
  intro G hG
  obtain ⟨G', hG', K, hK⟩ := hlists G hG
  refine ⟨G', hG', K, fun g => ⟨(hK g).1, ?_⟩⟩
  intro x hx
  obtain ⟨hc, hfirst, hsecond, hthird, _⟩ := (hK g).2 x hx
  exact ⟨hc, hfirst, hsecond, hthird⟩

/-- Actual supported group lists of two realizations of the same patch can
be matched with equal relative chart codes and equal planar components at
each observed site. Their physical lower-stage predicates agree on the common
injective chart neighbourhood after aligning the reference cubes (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceKernelLaw_supported_groups_lowerStages_of_margin {C₀ : ℕ}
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
      let E := interfaceWitnessEnlargement U β q.M
      let E' := interfaceWitnessEnlargement U β q'.M
      let p := interfaceKernelLawRealizationGroups q
      let p' := interfaceKernelLawRealizationGroups q'
      (∀ x ∈ A, referenceCube (interfaceReferenceSurface q.M).1 x =
        referenceCube (interfaceReferenceSurface q'.M).1 x + sosMixedLiftTranslation J) ∧
      ∀ G ∈ p.support, ∃ G' ∈ p'.support, ∃ K : ↥G ≃ ↥G',
        ∀ g : ↥G,
          interfaceChartObservationRelative (sosMixedLiftTranslation height)
            (interfaceChartObservationCode ch {g.1}) =
          interfaceChartObservationRelative (sosMixedLiftTranslation height - sosMixedLiftTranslation J)
            (interfaceChartObservationCode ch' {(K g).1}) ∧
          ∀ x ∈ A,
            planarComponent (diagonalLattice q.n q.a q.c) (interfaceGroupTriangles E g.1)
                (blackVertex x) =
              planarComponent (diagonalLattice q'.n q'.a q'.c) (interfaceGroupTriangles E' (K g).1)
                (blackVertex x) ∧
            (interfaceGroupDatum E g.1 x).firstStageChanges =
              (interfaceGroupDatum E' (K g).1 x).firstStageChanges ∧
            (interfaceGroupDatum E g.1 x).secondStageChanges =
              (interfaceGroupDatum E' (K g).1 x).secondStageChanges := by
  obtain ⟨β₀, compare⟩ := interfaceKernelLaw_supported_groups_stageRecords_of_margin U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r
  obtain ⟨n₀, m, hmatch⟩ := compare β hβ c hc hc1 r
  refine ⟨n₀, m, ?_⟩
  intro margin A b q q' hq hq' ha hb ha' hb' hmargin hA
  obtain ⟨S, root, ch, ch', href, hlists⟩ :=
    hmatch q q' hq hq' ha hb ha' hb' hmargin hA
  refine ⟨S, root, ch, ch', href, ?_⟩
  intro G hG
  obtain ⟨G', hG', K, hK⟩ := hlists G hG
  refine ⟨G', hG', K, fun g => ⟨(hK g).1, ?_⟩⟩
  intro x hx
  obtain ⟨hc, hfirst, hsecond, _⟩ := (hK g).2 x hx
  exact ⟨hc, hfirst, hsecond⟩

end
end TiltedIsing.Impl.Interface

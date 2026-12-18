-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSorting
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarHistory
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPeriodize
import TiltedIsing.Impl.Sos.SmallLocalityStateEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Tetris.CompatibleFamily
import TiltedIsing.Impl.Tetris.PolymerDeletion
import TiltedIsing.Impl.Tetris.QuotientInjectivity
import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarVerticalFamily

/-! # Actual separated defect families on the lift-first planar lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
  TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def planarColumns (i : Fin 3) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) : Finset Square :=
  ((axisDefectSupport_eq_changedCube_image i σ.val τ).symm ▸
    σ.property.image (axisPlanePoint i) : (axisDefectSupport i σ.val τ).Finite).toFinset

private theorem mem_planarColumns (i : Fin 3) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (x : Square) :
    x ∈ planarColumns i σ ↔ x ∈ axisDefectSupport i σ.val τ :=
  Set.Finite.mem_toFinset _

private def planarColumnPatch (i : Fin 3) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (D : Finset Square) : SosFinitePlanarState τ :=
  ⟨fun c => if axisPlanePoint i c ∈ D then σ.val c else τ c,
    σ.property.subset (by
      intro c hc
      change (if axisPlanePoint i c ∈ D then σ.val c else τ c) ≠ τ c at hc
      change σ.val c ≠ τ c
      by_cases h : axisPlanePoint i c ∈ D
      · simpa only [ite_eq_left h] using hc
      · exact (hc (ite_eq_right h)).elim)⟩

private theorem planarColumnPatch_support (i : Fin 3) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) {D : Finset Square} (hD : D ⊆ planarColumns i σ) :
    axisDefectSupport i (planarColumnPatch i σ D).val τ = (D : Set Square) := by
  rw [axisDefectSupport_eq_changedCube_image]
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    by_contra h
    exact hc (ite_eq_right h)
  · intro hx
    have h := (mem_planarColumns i σ x).mp (hD hx)
    rw [axisDefectSupport_eq_changedCube_image] at h
    obtain ⟨c, hc, rfl⟩ := h
    refine ⟨c, ?_, rfl⟩
    change (if axisPlanePoint i c ∈ D then σ.val c else τ c) ≠ τ c
    rw [ite_eq_left (Finset.mem_coe.mp hx)]
    exact hc

private theorem planarColumnPatch_sort (i : Fin 3) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (D : Finset Square) (hτ : tetris i τ = τ)
    (hσ : tetris i σ.val = τ) :
    tetris i (planarColumnPatch i σ D).val = τ := by
  funext c
  change sorted (fiber i (planarColumnPatch i σ D).val c) (cubeCoord c i) = τ c
  by_cases hc : axisPlanePoint i c ∈ D
  · have hf : fiber i (planarColumnPatch i σ D).val c = fiber i σ.val c := by
      funext z
      simp [fiber, planarColumnPatch, axisPlanePoint_setCubeCoord, hc]
    rw [hf]
    exact congrFun hσ c
  · have hf : fiber i (planarColumnPatch i σ D).val c = fiber i τ c := by
      funext z
      simp [fiber, planarColumnPatch, axisPlanePoint_setCubeCoord, hc]
    rw [hf]
    exact congrFun hτ c

private theorem planarColumnPatch_antitone (i : Fin 3) (hi : i ≠ 2) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (D : Finset Square)
    (hD : D ∈ supportComponentFamily (planarColumns i σ))
    (hτ : AntitoneIn 2 τ) (hσ : AntitoneIn 2 σ.val) :
    AntitoneIn 2 (planarColumnPatch i σ D).val := by
  intro c
  let x := axisPlanePoint i c
  let y := axisPlanePoint i (stepCube c 2)
  have ha : SqStarAdj x y := by
    dsimp only [x, y]
    fin_cases i
    · simp only [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]
      constructor
      · intro he
        have h := congrArg Prod.snd he
        omega
      · norm_num
    · simp only [SqStarAdj, axisPlanePoint, stepCube, setCubeCoord, cubeCoord]
      constructor
      · intro he
        have h := congrArg Prod.snd he
        omega
      · norm_num
    · exact (hi rfl).elim
  have off {a b : Cube} (ha : axisPlanePoint i a ∈ D) (hb : axisPlanePoint i b ∉ D)
      (hab : SqStarAdj (axisPlanePoint i a) (axisPlanePoint i b)) : σ.val b = τ b := by
    by_contra hn
    have hm : axisPlanePoint i b ∈ planarColumns i σ := (mem_planarColumns i σ _).mpr
      ((axisDefectSupport_eq_changedCube_image i σ.val τ).symm ▸ ⟨b, hn, rfl⟩)
    rw [← supportComponentFamily_union (planarColumns i σ)] at hm
    exact hb (adjacent_mem_support_of_union _ (supportComponentFinset_pairwiseSeparated _)
      hD ha hm hab)
  change (if y ∈ D then σ.val (stepCube c 2) else τ (stepCube c 2)) ≤
    (if x ∈ D then σ.val c else τ c)
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · simpa only [ite_eq_left hx, ite_eq_left hy] using hσ c
  · rw [ite_eq_left hx, ite_eq_right hy, ← off hx hy ha]
    exact hσ c
  · rw [ite_eq_right hx, ite_eq_left hy, ← off hy hx (SimpleGraph.Adj.symm (G := sqStarGraph) ha)]
    exact hσ c
  · simpa only [ite_eq_right hx, ite_eq_right hy] using hτ c

private theorem planarComponent_subset {U D : Finset Square}
    (hD : D ∈ supportComponentFamily U) : D ⊆ U := by
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hD
  exact supportComponentFinset_subset U C

private theorem planarComponent_nonempty {U D : Finset Square}
    (hD : D ∈ supportComponentFamily U) : (D : Set Square).Nonempty := by
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hD
  exact supportComponentFinset_nonempty U C

private theorem planarComponent_eq_ref_off {i : Fin 3} {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) (c : Cube)
    (hc : ∀ D ∈ supportComponentFamily (planarColumns i σ), axisPlanePoint i c ∉ D) :
    σ.val c = τ c := by
  by_contra hn
  have hm : axisPlanePoint i c ∈ planarColumns i σ := (mem_planarColumns i σ _).mpr
    ((axisDefectSupport_eq_changedCube_image i σ.val τ).symm ▸ ⟨c, hn, rfl⟩)
  rw [← supportComponentFamily_union (planarColumns i σ)] at hm
  obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.mp hm
  exact hc D hD h

private theorem isolatedLowerDefects {τ : Cube → Bool} (i : Fin 3) (hi : i ≠ 2)
    (σ : SosFinitePlanarState τ) (hτ : tetris i τ = τ) (hσ : tetris i σ.val = τ)
    (aτ : AntitoneIn 2 τ) (aσ : AntitoneIn 2 σ.val) :
    ∃ F : Finset (SosFinitePlanarDefect i τ),
      SosFinitePlanarSeparated F ∧ SosFinitePlanarRealizes F σ.val := by
  let U := planarColumns i σ
  let A := supportComponentFamily U
  let d (D : ↥A) : SosFinitePlanarDefect i τ :=
    ⟨planarColumnPatch i σ D.val, planarColumnPatch_sort i σ D.val hτ hσ,
      planarColumnPatch_antitone i hi σ D.val D.property aτ aσ,
      by rw [planarColumnPatch_support i σ (planarComponent_subset D.property)]
         exact planarComponent_nonempty D.property,
      by rw [planarColumnPatch_support i σ (planarComponent_subset D.property)]
         exact supportComponentFamily_member_connected U D.val D.property⟩
  refine ⟨A.attach.image d, ?_, ?_, ?_⟩
  · intro b hb e he hne x hx y hy
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp he
    have hDE : D.val ≠ E.val := fun h => hne (congrArg d (Subtype.ext h))
    change x ∈ axisDefectSupport i (planarColumnPatch i σ D.val).val τ at hx
    change y ∈ axisDefectSupport i (planarColumnPatch i σ E.val).val τ at hy
    rw [planarColumnPatch_support i σ (planarComponent_subset D.property)] at hx
    rw [planarColumnPatch_support i σ (planarComponent_subset E.property)] at hy
    exact not_or.mpr (supportComponentFinset_pairwiseSeparated U _ D.property _ E.property hDE x hx y hy)
  · intro b hb c hc
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hb
    change axisPlanePoint i c ∈ axisDefectSupport i (planarColumnPatch i σ D.val).val τ at hc
    rw [planarColumnPatch_support i σ (planarComponent_subset D.property)] at hc
    exact (ite_eq_left hc).symm
  · intro c hc
    apply planarComponent_eq_ref_off σ c
    intro D hD h
    apply hc (d ⟨D, hD⟩) (Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩)
    change axisPlanePoint i c ∈ axisDefectSupport i (planarColumnPatch i σ D).val τ
    rw [planarColumnPatch_support i σ (planarComponent_subset hD)]
    exact h

private theorem isolatedVerticalDefects {τ : Cube → Bool} (σ : SosFinitePlanarState τ)
    (ends : HasFiberEnds 2 τ) (mono : AntitoneIn 2 τ) (sort : tetris 2 σ.val = τ)
    (bubble : PlaneNoBubble σ.val) :
    ∃ F : Finset (InterfaceFinitePlanarVerticalDefect τ),
      (∀ d ∈ F, ∀ e ∈ F, d ≠ e →
        ∀ x ∈ axisDefectSupport 2 d.val.val τ, ∀ y ∈ axisDefectSupport 2 e.val.val τ,
          ¬ (x = y ∨ SqStarAdj x y)) ∧
      (∀ d ∈ F, ∀ c, axisPlanePoint 2 c ∈ axisDefectSupport 2 d.val.val τ →
        σ.val c = d.val.val c) ∧
      (∀ c, (∀ d ∈ F, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.val.val τ) → σ.val c = τ c) := by
  obtain ⟨h, rfl⟩ := interface_exists_sosSpin_of_antitone τ ends mono
  let U := planarColumns 2 σ
  let A := supportComponentFamily U
  let D := supportFamilyEnum A
  have hUnion : PlaneDiffSupport σ.val h = ⋃ j, (D j : Set Square) := by
    ext x
    change x ∈ axisDefectSupport 2 σ.val (sosSpin h) ↔ x ∈ ⋃ j, (D j : Set Square)
    rw [← mem_planarColumns, supportFamilyEnum_union_coe, supportComponentFamily_union]
    rfl
  have hSep := supportFamilyEnum_pairwiseSeparated A (supportComponentFinset_pairwiseSeparated U)
  let d (j : Fin (Fintype.card ↥A)) : InterfaceFinitePlanarVerticalDefect (sosSpin h) :=
    ⟨planarColumnPatch 2 σ (D j),
      planarColumnPatch_sort 2 σ (D j) (tetris_eq_self_of_antitone 2 _ ends mono) sort,
      by
        have hNB := isolatePatch_planeNoBubble h D σ.val hSep bubble hUnion j
        refine (admissibleOneStep_iff_planeNoBubble _).mpr ⟨hNB, ?_⟩
        exact quotientPlaneNoBubble_surfaceConnected _ hNB,
      by rw [planarColumnPatch_support 2 σ (planarComponent_subset (supportFamilyEnum_mem A j))]
         exact planarComponent_nonempty (supportFamilyEnum_mem A j),
      by rw [planarColumnPatch_support 2 σ (planarComponent_subset (supportFamilyEnum_mem A j))]
         exact supportComponentFamily_member_connected U _ (supportFamilyEnum_mem A j)⟩
  have supp (j) : axisDefectSupport 2 (d j).val.val (sosSpin h) = (D j : Set Square) :=
    planarColumnPatch_support 2 σ (planarComponent_subset (supportFamilyEnum_mem A j))
  refine ⟨Finset.univ.image d, ?_, ?_, ?_⟩
  · intro a ha b hb hab x hx y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    rw [supp j] at hx
    rw [supp k] at hy
    exact hSep j k (fun he => hab (congrArg d he)) x hx y hy
  · intro a ha c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    rw [supp j] at hc
    exact (ite_eq_left hc).symm
  · intro c hc
    by_contra hn
    have hm : axisPlanePoint 2 c ∈ axisDefectSupport 2 σ.val (sosSpin h) :=
      (axisDefectSupport_eq_changedCube_image 2 σ.val (sosSpin h)).symm ▸ ⟨c, hn, rfl⟩
    change axisPlanePoint 2 c ∈ PlaneDiffSupport σ.val h at hm
    rw [hUnion] at hm
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
    exact hc (d j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) ((supp j).symm ▸ hj)

private theorem stageRelativeFinite {φ : Cube → Bool} (σ τ : SosFinitePlanarState φ) :
    {c | σ.val c ≠ τ.val c}.Finite :=
  (σ.property.union τ.property).subset (by
    intro c hc
    by_cases h : σ.val c = φ c
    · exact Or.inr (fun e => hc (h.trans e.symm))
    · exact Or.inl h)

/-- The finite planar state trace assembles into the physical history carrier.
The two lower patch equations and all vertical no-bubble tests hold globally. -/
theorem auxiliaryLiftFirst_exists_planarHistory_of_stageTrace
    (φ : PlanarFootprintReference) (T F I : SosFinitePlanarState φ.spin)
    (h : SosLocalHistorySpinConstraints φ.spin T.val F.val)
    (sort : tetris 2 I.val = F.val) (bubble : PlaneNoBubble I.val) :
    ∃ H : InterfaceFinitePlanarHistory φ,
      H.lower.intermediate.val = T.val ∧ H.lower.finalState.val = F.val ∧ H.interface.val = I.val := by
  have ends (σ : SosFinitePlanarState φ.spin) (i : Fin 3) : HasFiberEnds i σ.val :=
    sosSmallLocality_finiteChange_hasFiberEnds φ.spin σ.val
      {c | σ.val c ≠ φ.spin c} σ.property (fun c hc => not_ne_iff.mp hc) i (φ.ends i)
  obtain ⟨A, hA, pA⟩ := isolatedLowerDefects 0 (by decide) T
    (tetris_eq_self_of_antitone 0 _ (φ.ends 0)
      (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 0))
    h.1 (antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) 2) h.2.2.2.1
  obtain ⟨B, hB, pB⟩ := isolatedLowerDefects 1 (by decide)
    ⟨F.val, stageRelativeFinite F T⟩ (tetris_eq_self_of_antitone 1 _ (ends T 1) h.2.2.1)
    h.2.1 h.2.2.2.1 h.2.2.2.2
  let lower : SosFinitePlanarHistory φ :=
    ⟨T, F, h, A, hA, pA, B, hB, pB⟩
  obtain ⟨C, hC, pC⟩ := isolatedVerticalDefects ⟨I.val, stageRelativeFinite I F⟩
    (ends F 2) h.2.2.2.2 sort bubble
  exact ⟨⟨lower, C, hC, ⟨I.val, stageRelativeFinite I F⟩,
    (admissibleOneStep_iff_planeNoBubble _).mpr ⟨bubble, quotientPlaneNoBubble_surfaceConnected _ bubble⟩,
    pC, sort⟩, rfl, rfl, rfl⟩

open TiltedIsing.Impl.Ising

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- The hypotheses locate an actual auxiliary history inside an embedded lift.
-- The target is a proper planar reference and a finite physical history,
-- with full agreement of the reference and each stage over that lift.
theorem auxiliaryLiftFirst_exists_planarHistory_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∃ H : InterfaceFinitePlanarHistory φ,
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      {c | H.lower.intermediate.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.intermediate c ≠ auxiliaryReference S c} ∧
      {c | H.lower.finalState.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.finalSurface c ≠ auxiliaryReference S c} ∧
      {c | H.interface.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.interface c ≠ auxiliaryReference S c} := by
  obtain ⟨T, F, I, hTrace, sT, sF, sI, h, sort, bubble⟩ :=
    auxiliaryLiftFirst_planarStageTrace_sorts_of_reference_agreement X h₃ P hP root htrivial hW φ hφ
  obtain ⟨H, hT, hF, hI⟩ := auxiliaryLiftFirst_exists_planarHistory_of_stageTrace φ T F I h sort bubble
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simpa only [hT, hF, hI] using hTrace c hc
  · rw [hT]
    exact sT
  · rw [hF]
    exact sF
  · rw [hI]
    exact sI

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). With an embedded pattern and an
-- actual cylindrical history, a proper planar continuation exists. Its
-- assembled history has precisely the retained stage spin changes.
theorem auxiliaryLiftFirst_exists_planarHistory {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      {c | H.lower.intermediate.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.intermediate c ≠ auxiliaryReference S c} ∧
      {c | H.lower.finalState.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.lower.finalSurface c ≠ auxiliaryReference S c} ∧
      {c | H.interface.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ X.history.interface c ≠ auxiliaryReference S c} := by
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root htrivial
  obtain ⟨H, trace⟩ := auxiliaryLiftFirst_exists_planarHistory_of_reference_agreement
    X h₃ P hP root htrivial hW φ hφ
  exact ⟨φ, H, trace⟩

/-- The chosen planar history retains exactly the stage changes supported
on its diagonal sheet, measured against the proper planar reference. -/
def AuxiliaryLiftFirstPlanarHistorySupport {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (W : Set HexVertex)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ) : Prop :=
  {c | H.lower.intermediate.val c ≠ φ.spin c} =
    {c | IsWCube W c ∧ X.history.lower.intermediate c ≠ auxiliaryReference S c} ∧
  {c | H.lower.finalState.val c ≠ φ.spin c} =
    {c | IsWCube W c ∧ X.history.lower.finalSurface c ≠ auxiliaryReference S c} ∧
  {c | H.interface.val c ≠ φ.spin c} =
    {c | IsWCube W c ∧ X.history.interface c ≠ auxiliaryReference S c}

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The planar lower and upper stages
-- are a single complete planar history. Applying its finite differences
-- on every sheet returns the three original cylindrical stage spins.
theorem auxiliaryLiftFirst_exists_planarHistory_periodizes {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ (φ : PlanarFootprintReference) (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      auxiliaryLiftFirstPeriodizeStage (auxiliaryPeriodMap S) (auxiliaryReference S) φ.spin
        H.lower.intermediate = X.history.lower.intermediate ∧
      auxiliaryLiftFirstPeriodizeStage (auxiliaryPeriodMap S) (auxiliaryReference S) φ.spin
        H.lower.finalState = X.history.lower.finalSurface ∧
      auxiliaryLiftFirstPeriodizeStage (auxiliaryPeriodMap S) (auxiliaryReference S) φ.spin
        ⟨H.interface.val, H.interface_relative_finite⟩ = X.history.interface := by
  obtain ⟨φ, H, trace, sT, sF, sI⟩ :=
    auxiliaryLiftFirst_exists_planarHistory X h₃ P hP root htrivial hW
  have periodize (σ : Cube → Bool) (τ : SosFinitePlanarState φ.spin)
      (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
      (hs : {c | τ.val c ≠ φ.spin c} =
        {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}) :
      auxiliaryLiftFirstPeriodizeStage (auxiliaryPeriodMap S) (auxiliaryReference S) φ.spin τ = σ :=
    auxiliaryLiftFirst_periodizeStage_eq_of_exact_support X h₃ P hP root htrivial hW σ hσ τ hs
  exact ⟨φ, H, trace, periodize _ _ (Or.inl rfl) sT,
    periodize _ _ (Or.inr (Or.inl rfl)) sF, periodize _ _ (Or.inr (Or.inr rfl)) sI⟩

end
end TiltedIsing.Impl.RG

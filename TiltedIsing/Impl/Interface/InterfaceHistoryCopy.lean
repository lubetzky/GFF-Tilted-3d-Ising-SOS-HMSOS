-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceVerticalCopy
public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLift
public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLiftInjective
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryEquiv

/-! # Copying a confined planar interface history to a complete periodic history

`lem:interface-perturbed-anchored-lifting` parts 2--3, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: the copy of a
finite planar three-stage history, confined to the sheet of a chart, to the periodic carrier
`CompleteInterfaceHistory`.  The lower two stages are the SOS copy `sosSmallLocality_copyHistory` of the
localized lower history; the vertical defects are copied by `interfaceCopyVerticalDefect`; the interface is the
copy of the planar interface, bubble-free by `interfaceCopy_isBubbleFree`.  This module constructs the
copy; the next one proves that lifting it recovers the planar history.

PROVEN here: `interfaceCopyHistory`, the localization of the copy on the chart sheet, and the identification
of its lower stages, vertical defects and interface with the copies of the planar data.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- **A planar three-stage history is confined to a window** when the changed cubes of its two lower stages lie
in the window and every vertical defect differs from the final lower state only inside the window (the
interface then differs from the reference only inside the window, by the patch equation). -/
def InterfaceFinitePlanarHistory.ConfinedTo {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) (W : Finset Cube) : Prop :=
  H.lower.modificationWindow ⊆ W ∧
    ∀ d ∈ H.vertical, ∀ c, c ∉ W → d.1.1 c = H.lower.finalState.1 c

/-- The lower stages of a confined planar history, copied to the periodic two-step carrier. -/
def interfaceCopyLower (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W) :
    SosEmbeddedHistory φ hφ (ch.W : Set Cube) :=
  sosSmallLocality_copyHistory φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset ch.inj
    ch.neighbors (fun j => ch.V (j.castAdd 1)) (fun j => ch.squares (j.castAdd 1))
    (fun j => ch.star (j.castAdd 1)) (fun j => ch.transverse_inj (j.castAdd 1))
    (planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩)

/-- The localized final state of the lower stages. -/
def interfaceLocalFinal (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W) :
    LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) (ch.W : Set Cube) :=
  (planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩).finalState

theorem interfaceLocalFinal_val (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W) :
    (interfaceLocalFinal ch H hlow).1 = H.lower.finalState.1 := rfl

/-- The final surface of the copied lower history is the copy of the localized final state. -/
theorem interfaceCopyLower_finalSurface (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W) :
    (interfaceCopyLower ch H hlow).1.finalSurface =
      fun c => (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)).1 (qCube c) :=
  rfl

section Vertical

variable (ch : InterfaceHistoryChart n Θ₁ Θ₂)
  (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
  (hlow : H.lower.modificationWindow ⊆ ch.W)
  (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)

/-- A planar vertical defect of a confined history, over the localized final state. -/
def interfaceLocalVerticalOf (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1)
    (hd : d ∈ H.vertical) :
    InterfaceLocalVerticalDefect φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow) :=
  ⟨⟨d.1.1, fun c hc => (hvert d hd c hc).trans ((interfaceLocalFinal ch H hlow).2 c hc)⟩,
    d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2⟩

/-- The localized planar vertical family of a confined history. -/
def interfaceLocalVerticalFamily :
    Finset (InterfaceLocalVerticalDefect φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)) :=
  H.vertical.attach.image (fun d => interfaceLocalVerticalOf ch H hlow hvert d.1 d.2)

theorem mem_interfaceLocalVerticalFamily
    (e : InterfaceLocalVerticalDefect φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)) :
    e ∈ interfaceLocalVerticalFamily ch H hlow hvert ↔
      ∃ d, ∃ hd : d ∈ H.vertical, interfaceLocalVerticalOf ch H hlow hvert d hd = e := by
  unfold interfaceLocalVerticalFamily
  constructor
  · intro he
    obtain ⟨⟨d, hd⟩, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨d, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩

include hlow hvert in
/-- The planar interface of a confined history is the reference off the window. -/
theorem interface_off_window (c : Cube) (hc : c ∉ ch.W) :
    H.interface.1 c = sosSmallLocality_surfaceSpin φ (QuotientAddGroup.mk c) := by
  have hF := (interfaceLocalFinal ch H hlow).2 c hc
  by_cases h : ∀ d ∈ H.vertical, axisPlanePoint 2 c ∉ axisDefectSupport 2 d.1.1 H.lower.finalState.1
  · exact (H.patch.2 c h).trans hF
  · push Not at h
    obtain ⟨d, hd, hdc⟩ := h
    exact ((H.patch.1 d hd c hdc).trans (hvert d hd c hc)).trans hF

/-- The planar interface of a confined history, as a state over the reference on the sheet. -/
def interfaceLocalInterface :
    LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) (ch.W : Set Cube) :=
  ⟨H.interface.1, fun c hc => interface_off_window ch H hlow hvert c hc⟩

theorem interfaceLocalVerticalFamily_separated :
    InterfaceLocalVerticalFamilySeparated φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) := by
  intro a ha b hb hab x hx y hy
  obtain ⟨d, hd, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert a).mp ha
  obtain ⟨e, he, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert b).mp hb
  exact H.separated d hd e he (fun h => hab (by subst h; rfl)) x hx y hy

theorem interfaceLocalVerticalFamily_realizes :
    InterfaceLocalVerticalFamilyRealizes φ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) (interfaceLocalInterface ch H hlow hvert) := by
  refine ⟨fun a ha c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert a).mp ha
    exact H.patch.1 d hd c hc
  · apply H.patch.2 c
    intro d hd hdc
    exact hc (interfaceLocalVerticalOf ch H hlow hvert d hd)
      ((mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨d, hd, rfl⟩) hdc

end Vertical

section History

variable (ch : InterfaceHistoryChart n Θ₁ Θ₂)
  (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
  (hlow : H.lower.modificationWindow ⊆ ch.W)
  (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)

/-- The final lower state of a planar history is vertically monotone. -/
theorem interfaceLocalFinal_antitone :
    AntitoneIn 2 (interfaceLocalFinal ch H hlow).1 :=
  H.lower.spinConstraints.2.2.2.2

/-- The copied vertical family of a confined planar history. -/
def interfaceCopiedFamily :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (qCube c))) :=
  interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset
    ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalFamily ch H hlow hvert)

theorem interfaceCopiedFamily_separated :
    AxisDefectFamilySeparated (interfaceCopiedFamily ch H hlow hvert) :=
  interfaceCopiedVerticalFamily_separated φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
    (interfaceLocalVerticalFamily ch H hlow hvert)
    (interfaceLocalVerticalFamily_separated ch H hlow hvert)

theorem interfaceCopiedFamily_patch :
    combineAxisDefectFamily n Θ₁ Θ₂ 2
      (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalFinal ch H hlow)).1
        (qCube c)) (interfaceCopiedFamily ch H hlow hvert)
      (interfaceCopiedFamily_separated ch H hlow hvert) =
    fun c => (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalInterface ch H hlow hvert)).1
      (qCube c) :=
  interfaceCopiedVerticalFamily_patch φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset
    ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalFamily ch H hlow hvert)
    (interfaceLocalVerticalFamily_separated ch H hlow hvert) (interfaceLocalInterface ch H hlow hvert)
    (interfaceLocalVerticalFamily_realizes ch H hlow hvert)

/-- **The copy of a confined planar three-stage history** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): the lower stages are the SOS copy
of the localized lower history, the vertical defects the copies of the planar ones, the interface the copy of the
planar interface (bubble-free by `interfaceCopy_isBubbleFree`). -/
def interfaceCopyHistory : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ where
  lower := (interfaceCopyLower ch H hlow).1
  verticalDefects := interfaceCopiedFamily ch H hlow hvert
  verticalNonempty := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨x, hx⟩ := a.2.2.2.1
    exact ⟨_, x, hx, rfl⟩
  verticalSeparated := interfaceCopiedFamily_separated ch H hlow hvert
  interface := fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
    (interfaceLocalInterface ch H hlow hvert)).1 (qCube c)
  interfaceAdmissible := by
    let σ := interfaceLocalInterface ch H hlow hvert
    refine ⟨Classical.choose (sosSmallLocality_quotientState_periodic φ (ch.W : Set Cube)
      ch.W.finite_toSet (LocalCopy.copy _ _ (ch.W : Set Cube) σ)),
      Classical.choose_spec (sosSmallLocality_quotientState_periodic φ (ch.W : Set Cube)
        ch.W.finite_toSet (LocalCopy.copy _ _ (ch.W : Set Cube) σ)), ?_⟩
    exact interfaceCopy_isBubbleFree _ φ hφ.2.2 (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
      (ch.V 2) (ch.transverse_inj 2) (ch.squares 2) (ch.star 2) σ (interfaceLocalFinal ch H hlow)
      ((admissibleOneStep_iff_planeNoBubble _).mp H.admissible).1
      (interfaceLocalFinal_antitone ch H hlow)
  interfaceIsPatch := (interfaceCopiedFamily_patch ch H hlow hvert).symm
  verticalTetris := by
    have hends : HasFiberEnds 2 φ.1 :=
      hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 2
    exact (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ 2 (sosSmallLocality_surfaceSpin φ)
      (ch.W : Set Cube) (ch.V 2) (ch.squares 2) (ch.transverse_inj 2)
      (interfaceLocalInterface ch H hlow hvert) (interfaceLocalFinal ch H hlow) hends
      (sosSmallLocality_finiteChange_hasFiberEnds _ _ (ch.W : Set Cube) ch.W.finite_toSet
        (interfaceLocalInterface ch H hlow hvert).2 2 hends)
      (tetris_eq_self_of_antitone 2 φ.1 hends hφ.2.2)).mpr H.sorted

end History

section RoundTrip

variable (ch : InterfaceHistoryChart n Θ₁ Θ₂)
  (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
  (hlow : H.lower.modificationWindow ⊆ ch.W)
  (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)

/-- Lifting the copy of a state over the reference recovers the state. -/
theorem interfaceLiftSpin_copy (S : Set Cube)
    (hS : Set.InjOn qCube S)
    (σ : LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) S) :
    interfaceLiftSpin φ.1 (fun c => (LocalCopy.copy _ _ S σ).1 (qCube c)) S = σ.1 := by
  funext c
  by_cases hc : c ∈ S
  · rw [interfaceLiftSpin_of_mem hc]
    exact LocalCopy.copy_on_patch _ _ S hS σ hc
  · rw [interfaceLiftSpin_of_notMem hc]
    exact (σ.2 c hc).symm

/-- A planar three-stage history is determined by its lower stages, its set of vertical defect states and its
interface. -/
theorem interfaceFinitePlanarHistory_ext {ψ : PlanarFootprintReference}
    (A B : InterfaceFinitePlanarHistory ψ) (hl : A.lower = B.lower)
    (hv : A.vertical.image (fun d => d.1.1) = B.vertical.image (fun d => d.1.1))
    (hi : A.interface.1 = B.interface.1) : A = B := by
  rcases A with ⟨lA, vA, sA, iA, aA, pA, tA⟩
  rcases B with ⟨lB, vB, sB, iB, aB, pB, tB⟩
  dsimp only at hl hv hi
  subst hl
  have hinj : Function.Injective
      (fun d : InterfaceFinitePlanarVerticalDefect lA.finalState.1 => d.1.1) :=
    fun d e h => Subtype.ext (Subtype.ext h)
  have hv' : vA = vB := Finset.image_injective hinj hv
  subst hv'
  have hi' : iA = iB := Subtype.ext hi
  subst hi'
  rfl

/-- **The copy of a confined planar history is localized on the chart sheet.** -/
theorem interfaceCopyHistory_localized :
    InterfaceHistoryLocalized (interfaceCopyHistory ch H hlow hvert) ch := by
  refine ⟨fun c hc => (interfaceCopyLower ch H hlow).2 c hc, fun c hc => ?_⟩
  change (LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalInterface ch H hlow hvert)).1
    (qCube c) = φ.1 c
  rw [(LocalCopy.copy _ _ (ch.W : Set Cube) (interfaceLocalInterface ch H hlow hvert)).2 _ hc]
  rfl

/-- **Round trip: lifting the copy of a confined planar history recovers the history** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: the
correspondence of the copy and the lift are inverse).  Hence the planar lift is onto the confined planar
histories. -/
theorem interfacePlanarHistoryLift_interfaceCopyHistory :
    interfacePlanarHistoryLift (interfaceCopyHistory ch H hlow hvert) ch
      (interfaceCopyHistory_localized ch H hlow hvert) = H := by
  apply interfaceFinitePlanarHistory_ext
  · -- the lower stages
    have hL : sosSmallLocality_liftHistory φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
        ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
        (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
        (fun j => ch.transverse_inj (j.castAdd 1)) (interfaceCopyLower ch H hlow) =
        planarHistory_localize φ ch.W hφ ⟨H.lower, hlow⟩ := by
      rw [← sosSmallLocality_historyEquiv_symm]
      exact Equiv.symm_apply_apply _ _
    change planarHistory_forget φ ch.W hφ (sosSmallLocality_liftHistory φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1))
        (fun j => ch.squares (j.castAdd 1)) (fun j => ch.star (j.castAdd 1))
        (fun j => ch.transverse_inj (j.castAdd 1)) (interfaceCopyLower ch H hlow)) = H.lower
    rw [hL]
    exact planarHistory_forget_localize φ ch.W hφ ⟨H.lower, hlow⟩
  · -- the vertical defect states
    ext s
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨b, hb, hba⟩ := (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2)
        (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalFamily ch H hlow hvert)
        a.1).mp a.2
      obtain ⟨e, he, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert b).mp hb
      refine ⟨e, he, ?_⟩
      change e.1.1 = interfaceLiftSpin φ.1 a.1.configuration (ch.W : Set Cube)
      rw [← hba]
      exact (interfaceLiftSpin_copy (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
        (interfaceLocalVerticalOf ch H hlow hvert e he).1).symm
    · rintro ⟨e, he, rfl⟩
      have hmem : interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
          ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
          (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
          (interfaceLocalVerticalOf ch H hlow hvert e he) ∈
          interfaceCopiedFamily ch H hlow hvert :=
        (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
          ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
          (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
          (interfaceLocalVerticalFamily ch H hlow hvert) _).mpr
          ⟨_, (mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨e, he, rfl⟩, rfl⟩
      refine ⟨_, Finset.mem_map.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      change interfaceLiftSpin φ.1 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
        (interfaceLocalVerticalOf ch H hlow hvert e he).1).1 (qCube c)) (ch.W : Set Cube) = e.1.1
      exact interfaceLiftSpin_copy (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
        (interfaceLocalVerticalOf ch H hlow hvert e he).1
  · -- the interface
    exact interfaceLiftSpin_copy (ch.W : Set Cube) (ch.inj.mono ch.sheet_subset)
      (interfaceLocalInterface ch H hlow hvert)

end RoundTrip

section Equiv

variable (ch : InterfaceHistoryChart n Θ₁ Θ₂)

/-- **The planar lift of a localized periodic history is confined to the sheet** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem interfacePlanarHistoryLift_confined (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hK : InterfaceHistoryLocalized K ch) :
    (interfacePlanarHistoryLift K ch hK).ConfinedTo ch.W := by
  refine ⟨planarHistory_forget_confined φ ch.W hφ _, fun d hd c hc => ?_⟩
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hd
  change interfaceLiftSpin φ.1 a.1.configuration (ch.W : Set Cube) c =
    interfaceLiftSpin φ.1 K.lower.finalSurface (ch.W : Set Cube) c
  rw [interfaceLiftSpin_of_notMem hc, interfaceLiftSpin_of_notMem hc]

/-- Lifting respects equality of the periodic history (the proof of localization is irrelevant). -/
theorem interfacePlanarHistoryLift_congr {K K' : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ}
    (h : K = K') (hK : InterfaceHistoryLocalized K ch) (hK' : InterfaceHistoryLocalized K' ch) :
    interfacePlanarHistoryLift K ch hK = interfacePlanarHistoryLift K' ch hK' := by
  subst h
  rfl

/-- **Surjectivity of the planar lift onto the confined planar histories** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], "These operations
are inverse to one another"): every planar three-stage history over the planar reference that is confined to the
sheet of the chart is the planar lift of a complete periodic history localized on the chart. -/
theorem interfacePlanarHistoryLift_surjective_confined
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) (hH : H.ConfinedTo ch.W) :
    ∃ (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (hK : InterfaceHistoryLocalized K ch),
      interfacePlanarHistoryLift K ch hK = H :=
  ⟨interfaceCopyHistory ch H hH.1 hH.2, interfaceCopyHistory_localized ch H hH.1 hH.2,
    interfacePlanarHistoryLift_interfaceCopyHistory ch H hH.1 hH.2⟩

/-- **The bijection of the localized periodic histories with the confined planar histories**, the interface
analogue of the SOS history equivalence `PlanarHistoryBoxCopyGeometry.historyEquiv`. -/
def interfaceHistoryLiftEquiv :
    {K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ // InterfaceHistoryLocalized K ch} ≃
      {H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) // H.ConfinedTo ch.W} :=
  Equiv.ofBijective
    (fun K => ⟨interfacePlanarHistoryLift K.1 ch K.2, interfacePlanarHistoryLift_confined ch K.1 K.2⟩)
    ⟨fun K K' h => Subtype.ext (interfacePlanarHistoryLift_injective K.2 K'.2
        (congrArg Subtype.val h)),
      fun H => by
        obtain ⟨K, hK, hKH⟩ := interfacePlanarHistoryLift_surjective_confined ch H.1 H.2
        exact ⟨⟨K, hK⟩, Subtype.ext hKH⟩⟩

/-- The copy is the inverse of the lift on localized histories. -/
theorem interfaceCopyHistory_lift (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hK : InterfaceHistoryLocalized K ch) :
    interfaceCopyHistory ch (interfacePlanarHistoryLift K ch hK)
      (interfacePlanarHistoryLift_confined ch K hK).1
      (interfacePlanarHistoryLift_confined ch K hK).2 = K := by
  apply interfacePlanarHistoryLift_injective (ch := ch)
    (interfaceCopyHistory_localized ch _ _ _) hK
  exact interfacePlanarHistoryLift_interfaceCopyHistory ch _ _ _

end Equiv

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceCopyHistory`, `interfacePlanarHistoryLift_interfaceCopyHistory`, `interfaceHistoryLiftEquiv`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] "These operations are inverse to one another").
`InterfaceFinitePlanarHistory.ConfinedTo H W`: the changed cubes of the two lower stages of `H` lie in the finite window `W`
(`H.lower.modificationWindow ⊆ W`) and every vertical defect state of `H` equals the final lower state off `W`.
`interfaceCopyHistory ch H hlow hvert : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ` (chart `ch : InterfaceHistoryChart`, planar
history `H` over `planarHistory_reference φ hφ`, `hlow`, `hvert` the two clauses of `ConfinedTo ch.W`): lower stages =
`sosSmallLocality_copyHistory` of the localized lower history; vertical defects = `interfaceCopyVerticalDefect`; interface =
copy of the planar interface (bubble-free by `interfaceCopy_isBubbleFree`).
`interfaceCopyHistory_localized`: the copy is `InterfaceHistoryLocalized` on `ch`.
`interfacePlanarHistoryLift_interfaceCopyHistory`: `interfacePlanarHistoryLift (interfaceCopyHistory ..) ch _ = H`.
`interfacePlanarHistoryLift_confined`: the lift of a localized periodic history is `ConfinedTo ch.W`.
`interfaceHistoryLiftEquiv ch`: `{K // InterfaceHistoryLocalized K ch} ≃ {H // H.ConfinedTo ch.W}` (injectivity:
`interfacePlanarHistoryLift_injective`, surjectivity: the copy); `interfaceCopyHistory_lift`: the copy inverts the lift.
Quantifier order: `ch`, `H`, `hlow`, `hvert`.  Constants: none; the chart data are those of the two-step lift.  No premise is a
source premise.  This is the interface analogue of the SOS
equivalence `PlanarHistoryBoxCopyGeometry.historyEquiv` (confined planar histories versus localized periodic histories).
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLift
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv

/-! # The planar three-stage lift of localized complete histories is injective

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], end of part 3 ("These
operations are inverse to one another", the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): on one chart the map
`K ↦ interfacePlanarHistoryLift K ch` from localized complete periodic histories to finite planar
three-stage histories is injective. Proof: the lower two-step histories are recovered from the lifted
states (`sosSmallLocality_historyLiftStates_injective`), the interface from the copy through the chart
(`interfacePlanarHistoryLift_interface_injective`), and the unordered vertical families from their lifted
states (a defect is determined by its configuration, and a localized configuration by its lift).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- A localized periodic configuration is determined by its lift to the sheet. -/
theorem interface_config_eq_of_lift_eq (S : Set Cube) (hS : Set.InjOn qCube S)
    (X Y : PeriodicTorusSurface n Θ₁ Θ₂)
    (hX : ∀ c : Cube, qCube c ∉ qCube '' S → X.1 c = φ.1 c)
    (hY : ∀ c : Cube, qCube c ∉ qCube '' S → Y.1 c = φ.1 c)
    (h : interfaceLiftSpin φ.1 X.1 S = interfaceLiftSpin φ.1 Y.1 S) : X.1 = Y.1 := by
  let sx := sosSmallLocality_localizedSurfaceState φ X S hX
  let sy := sosSmallLocality_localizedSurfaceState φ Y S hY
  have hl : LocalCopy.lift qCube (sosSmallLocality_surfaceSpin φ) S sx =
      LocalCopy.lift qCube (sosSmallLocality_surfaceSpin φ) S sy := Subtype.ext h
  have hs : sx = sy := (LocalCopy.equiv qCube (sosSmallLocality_surfaceSpin φ) S hS).symm.injective
    (by simpa [LocalCopy.equiv] using hl)
  funext c
  exact congrFun (congrArg Subtype.val hs) (QuotientAddGroup.mk c)

/-- The vertical planar defect states of a planar three-stage history (a non-dependent view of its
unordered third-stage family). -/
def interfacePlanarVerticalStates {ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory ψ) :
    Set (Cube → Bool) := {σ | ∃ d ∈ H.vertical, d.1.1 = σ}

theorem mem_interfacePlanarVerticalStates_lift {K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ}
    {ch : InterfaceHistoryChart n Θ₁ Θ₂} (hK : InterfaceHistoryLocalized K ch) (σ : Cube → Bool) :
    σ ∈ interfacePlanarVerticalStates (interfacePlanarHistoryLift K ch hK) ↔
      ∃ d ∈ K.verticalDefects, interfaceVerticalDefectState K ch.vertical d = σ := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨d', -, rfl⟩ := Finset.mem_map.mp hd
    exact ⟨d'.1, d'.2, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, Finset.mem_map.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- **Injectivity of the planar lift on one chart.** Two localized complete histories with the same
planar lift are equal. -/
theorem interfacePlanarHistoryLift_injective {K K' : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ}
    {ch : InterfaceHistoryChart n Θ₁ Θ₂} (hK : InterfaceHistoryLocalized K ch)
    (hK' : InterfaceHistoryLocalized K' ch)
    (h : interfacePlanarHistoryLift K ch hK = interfacePlanarHistoryLift K' ch hK') : K = K' := by
  have hsheet : Set.InjOn qCube (ch.W : Set Cube) := ch.inj.mono ch.sheet_subset
  have hInt : K.interface = K'.interface :=
    interfacePlanarHistoryLift_interface_injective K ch hK K' hK'
      (congrArg (fun H => H.interface.1) h)
  have hinter : (interfacePlanarLower K ch hK).intermediate.1 =
      (interfacePlanarLower K' ch hK').intermediate.1 :=
    congrArg (fun H => H.lower.intermediate.1) h
  have hfinal : (interfacePlanarLower K ch hK).finalState.1 =
      (interfacePlanarLower K' ch hK').finalState.1 :=
    congrArg (fun H => H.lower.finalState.1) h
  have hpair : sosSmallLocality_historyLiftStates (hK.embedded K ch) =
      sosSmallLocality_historyLiftStates (hK'.embedded K' ch) :=
    Prod.ext (Subtype.ext hinter) (Subtype.ext hfinal)
  have hemb := sosSmallLocality_historyLiftStates_injective (φ := φ) (hφ := hφ)
    (S := (ch.W : Set Cube)) hsheet hpair
  have hLower : K.lower = K'.lower := congrArg Subtype.val hemb
  have hStates := congrArg interfacePlanarVerticalStates h
  refine interfaceBudgetCompleteHistory_ext K K' hLower ?_ hInt
  -- the unordered vertical families coincide
  have hvert : ∀ (L L' : twoStepHistory n Θ₁ Θ₂ φ hφ) (hL : L = L')
      (A : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface))
      (A' : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 L'.finalSurface)),
      (∀ d ∈ A, ∃ d' ∈ A', d.configuration = d'.configuration) →
      (∀ d' ∈ A', ∃ d ∈ A, d.configuration = d'.configuration) → HEq A A' := by
    intro L L' hL A A' h1 h2
    subst hL
    apply heq_of_eq
    ext d
    constructor
    · intro hd
      obtain ⟨d', hd', hc⟩ := h1 d hd
      exact (sosSmallLocality_axisDefect_eq_of_configuration_eq d d' hc) ▸ hd'
    · intro hd
      obtain ⟨d', hd', hc⟩ := h2 d hd
      exact (sosSmallLocality_axisDefect_eq_of_configuration_eq d' d hc) ▸ hd'
  have hcfg : ∀ {L L' : twoStepHistory n Θ₁ Θ₂ φ hφ}
      (d : AxisTorusDefect n Θ₁ Θ₂ 2 L.finalSurface)
      (d' : AxisTorusDefect n Θ₁ Θ₂ 2 L'.finalSurface),
      (∀ c : Cube, qCube c ∉ qCube '' (ch.W : Set Cube) → d.configuration c = φ.1 c) →
      (∀ c : Cube, qCube c ∉ qCube '' (ch.W : Set Cube) → d'.configuration c = φ.1 c) →
      interfaceLiftSpin φ.1 d.configuration (ch.W : Set Cube) =
        interfaceLiftSpin φ.1 d'.configuration (ch.W : Set Cube) →
      d.configuration = d'.configuration := fun d d' hd hd' hl =>
    interface_config_eq_of_lift_eq (ch.W : Set Cube) hsheet (sosSmallLocality_axisDefectSurface d)
      (sosSmallLocality_axisDefectSurface d') hd hd' hl
  refine hvert K.lower K'.lower hLower K.verticalDefects K'.verticalDefects ?_ ?_
  · intro d hd
    have hmem : interfaceVerticalDefectState K ch.vertical d ∈
        interfacePlanarVerticalStates (interfacePlanarHistoryLift K ch hK) :=
      (mem_interfacePlanarVerticalStates_lift hK _).mpr ⟨d, hd, rfl⟩
    rw [hStates] at hmem
    obtain ⟨d', hd', he⟩ := (mem_interfacePlanarVerticalStates_lift hK' _).mp hmem
    exact ⟨d', hd', hcfg d d' (interfaceVerticalDefect_localized K ch.vertical (hK.toVertical K ch) d hd)
      (interfaceVerticalDefect_localized K' ch.vertical (hK'.toVertical K' ch) d' hd') he.symm⟩
  · intro d' hd'
    have hmem : interfaceVerticalDefectState K' ch.vertical d' ∈
        interfacePlanarVerticalStates (interfacePlanarHistoryLift K' ch hK') :=
      (mem_interfacePlanarVerticalStates_lift hK' _).mpr ⟨d', hd', rfl⟩
    rw [← hStates] at hmem
    obtain ⟨d, hd, he⟩ := (mem_interfacePlanarVerticalStates_lift hK _).mp hmem
    exact ⟨d, hd, hcfg d d' (interfaceVerticalDefect_localized K ch.vertical (hK.toVertical K ch) d hd)
      (interfaceVerticalDefect_localized K' ch.vertical (hK'.toVertical K' ch) d' hd') he⟩

end

end TiltedIsing.Impl.Interface

/-!
## Statement — `interfacePlanarHistoryLift_injective`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ("These operations are inverse to one another"), injectivity half. Lean: for one chart `ch`,
two complete periodic histories localized on `ch` with equal planar lifts are equal. PROVEN, no hypothesis
beyond the chart and the localization. The surjectivity half
(every finite planar history over the chart comes from a periodic one; this needs the plane-to-torus no-bubble
transfer) is NOT proved.
-/

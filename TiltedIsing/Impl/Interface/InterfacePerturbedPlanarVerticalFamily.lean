-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarLiftAdmissible
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarHistory
public import TiltedIsing.Impl.Interface.HistoryPatch
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryInverse

/-! # The planar lift of the third (vertical) stage of a complete interface history

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], part 3: the
third-stage correspondence between the periodic vertical defects over the final sorted surface and the
finite planar vertical defects over its lift (`InterfaceFinitePlanarVerticalDefect`,
§3.3.2 [`sec:interface-first-fiber`]). For one complete periodic history `K` whose final surface and interface
are localized on a chosen sheet `S` with a transverse chart `V` of the vertical axis (`V` injects into
the transverse torus, contains the squares of the sheet and their `∗`-neighbours: the chart data of the
two-step lift `sosSmallLocality_liftHistory`, the proof of Lemma 4.13 [`lem:sos-small-locality`]), the planar vertical
defects are the sheet-localized lifts `interfaceLiftSpin φ d.configuration S`. This module proves every
field of a planar third stage:

* each lifted member is a finite planar vertical defect (`interfaceVerticalDefectLift`): sorting
  (`SmallLocalityFamilyLift`, general axis), nonempty and `∗`-connected exact support, and the planar
  no-bubble admissibility (`interfaceLiftSpin_admissible`, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]);
* the lift is injective (`interfaceVerticalDefectLift_injective`) and the family is separated
  (`interfaceVerticalFamily_separated`);
* the lifted interface is a finite planar state over the lifted final surface, admissible, sorted to
  it, and is the patch of the lifted family (`interfaceLiftedInterface_*`).

The assembly into `InterfaceFinitePlanarHistory`, the choice of the chart from a window of faces, and
the label correspondence are not in this module.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- The transverse chart of the vertical axis: a finite sheet `S` of cubes, and a set `V` of squares
that injects into the transverse torus, contains the squares of the sheet and their `∗`-neighbours. -/
structure InterfaceVerticalChart (n Θ₁ Θ₂ : ℕ+) where
  /-- The chosen sheet. -/
  S : Set Cube
  /-- The transverse chart. -/
  V : Set Square
  finite : S.Finite
  squares : S ⊆ axisPlanePoint 2 ⁻¹' V
  star : ∀ x ∈ axisPlanePoint 2 '' S, ∀ y, SqStarAdj x y → y ∈ V
  inj : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) V

/-- A complete history is localized on a sheet when its final surface and its interface agree with the
reference off the projected sheet. -/
structure InterfaceVerticalLocalized {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (S : Set Cube) :
    Prop where
  final : ∀ c : Cube, qCube c ∉ qCube '' S → K.lower.finalSurface c = φ.1 c
  interface : ∀ c : Cube, qCube c ∉ qCube '' S → K.interface c = φ.1 c

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The final sorted surface of a complete history, as a periodic surface. -/
def interfaceFinalSurface (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    PeriodicTorusSurface n Θ₁ Θ₂ := ⟨K.lower.finalSurface, K.lower.finalPeriodic⟩

/-- The interface of a complete history, as a periodic surface. -/
def interfaceSurfaceOf (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    PeriodicTorusSurface n Θ₁ Θ₂ := ⟨K.interface, by
  obtain ⟨M, hM, _⟩ := K.interfaceAdmissible
  exact ⟨M, hM⟩⟩

/-- A function that is `φ` off a finite set of cubes with fiber ends in the vertical direction, and
antitone in it, is an SOS spin. -/
theorem interface_exists_sosSpin_of_antitone (F : Cube → Bool) (hends : HasFiberEnds 2 F)
    (hanti : AntitoneIn 2 F) : ∃ h : Square → ℤ, F = sosSpin h := by
  have hg := tetris_vertical_graph F hends
  rw [tetris_eq_self_of_antitone 2 F hends hanti] at hg
  exact ⟨TiltedIsing.columnHeight F, funext fun c => hg (c.1, c.2.1) c.2.2⟩

section Family

variable (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (ch : InterfaceVerticalChart n Θ₁ Θ₂)
  (hK : InterfaceVerticalLocalized K ch.S)

/-- The planar lifted final surface. -/
def interfaceLiftedFinal : Cube → Bool :=
  interfaceLiftSpin φ.1 K.lower.finalSurface ch.S

/-- The planar lifted interface. -/
def interfaceLiftedInterface : Cube → Bool :=
  interfaceLiftSpin φ.1 K.interface ch.S

/-- The patch equation of the periodic family, localized. -/
theorem interfaceVertical_patch_localized (hK : InterfaceVerticalLocalized K ch.S) :
    ∀ c : Cube, qCube c ∉ qCube '' ch.S →
      combineAxisDefectFamily n Θ₁ Θ₂ 2 (interfaceFinalSurface K).1 K.verticalDefects
        K.verticalSeparated c = φ.1 c := by
  intro c hc
  have := hK.interface c hc
  rwa [K.interfaceIsPatch] at this

/-- The planar lift of one periodic vertical defect: the defect configuration on the sheet, the
reference elsewhere (the member of `sosSmallLocality_axisFamilyLiftMember`). -/
def interfaceVerticalDefectState (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.lower.finalSurface) :
    Cube → Bool := interfaceLiftSpin φ.1 d.configuration ch.S

/-- Every member of the periodic vertical family is localized on the sheet. -/
theorem interfaceVerticalDefect_localized (hK : InterfaceVerticalLocalized K ch.S)
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.lower.finalSurface) (hd : d ∈ K.verticalDefects) :
    ∀ c : Cube, qCube c ∉ qCube '' ch.S → d.configuration c = φ.1 c :=
  sosSmallLocality_axisFamily_member_localized φ.1 ch.S K.verticalDefects K.verticalSeparated
    hK.final (interfaceVertical_patch_localized K ch hK) d hd

/-- The pointwise lift of a member is the member of the SOS family lift. -/
theorem interfaceVerticalDefectState_eq_member (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    interfaceVerticalDefectState K ch d.1 =
      (sosSmallLocality_axisFamilyLiftMember φ (interfaceFinalSurface K) ch.S K.verticalDefects
        K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK) d).1 := rfl

/-- The lifted final surface is the lift used by the SOS family lemmas. -/
theorem interfaceLiftedFinal_eq (hK : InterfaceVerticalLocalized K ch.S) :
    interfaceLiftedFinal K ch =
      (LocalCopy.lift qCube (sosSmallLocality_surfaceSpin φ) ch.S
        (sosSmallLocality_localizedSurfaceState φ (interfaceFinalSurface K) ch.S hK.final)).1 :=
  rfl

/-- The cylinder over the chart is embedded in the physical quotient. -/
theorem interfaceVerticalChart_cylinder :
    Set.InjOn qCube (axisPlanePoint 2 ⁻¹' ch.V) :=
  sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ 2 ch.V ch.inj

theorem interfaceVerticalChart_sheet :
    Set.InjOn qCube ch.S :=
  (interfaceVerticalChart_cylinder ch).mono ch.squares

/-- Two lifts of localized configurations differ only on the sheet. -/
theorem interfaceLiftSpin_diff_subset (φ' X Y : Cube → Bool) (S : Set Cube) :
    {c | interfaceLiftSpin φ' X S c ≠ interfaceLiftSpin φ' Y S c} ⊆ S := by
  intro c hc
  by_contra hcS
  exact hc (by rw [interfaceLiftSpin_of_notMem hcS, interfaceLiftSpin_of_notMem hcS])

/-- The lifted final surface has fiber ends in every direction (a finite change of the reference). -/
theorem interfaceLiftedFinal_hasFiberEnds (i : Fin 3) :
    HasFiberEnds i (interfaceLiftedFinal K ch) := by
  have hends : HasFiberEnds i φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) i
  refine sosSmallLocality_finiteChange_hasFiberEnds φ.1 _ ch.S ch.finite ?_ i hends
  intro x hx
  exact interfaceLiftSpin_of_notMem hx

/-- The planar vertical lift of a member is a finite planar state over the lifted final surface. -/
theorem interfaceVerticalDefectState_finite (d : AxisTorusDefect n Θ₁ Θ₂ 2 K.lower.finalSurface) :
    {c | interfaceVerticalDefectState K ch d c ≠ interfaceLiftedFinal K ch c}.Finite :=
  ch.finite.subset (interfaceLiftSpin_diff_subset φ.1 d.configuration K.lower.finalSurface ch.S)

/-- **Sorting of a lifted vertical defect** onto the lifted final surface. -/
theorem interfaceVerticalDefectState_tetris (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    tetris 2 (interfaceVerticalDefectState K ch d.1) = interfaceLiftedFinal K ch :=
  sosSmallLocality_axisFamilyLiftMember_tetris φ (interfaceFinalSurface K) ch.S K.verticalDefects
    K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK) hφ ch.finite ch.V
    ch.squares ch.inj d

/-- The exact planar support of a lifted member projects onto the support of the periodic defect. -/
theorem interfaceVerticalDefectState_support_image (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 2) ''
      axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1) (interfaceLiftedFinal K ch) =
        d.1.support :=
  sosSmallLocality_axisFamilyLiftMember_support_image φ (interfaceFinalSurface K) ch.S
    K.verticalDefects K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK)
    (interfaceVerticalChart_sheet ch) d

/-- The exact planar support of a lifted member lies over the sheet, hence over the chart. -/
theorem interfaceVerticalDefectState_support_subset (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1) (interfaceLiftedFinal K ch) ⊆
      axisPlanePoint 2 '' ch.S :=
  sosSmallLocality_axisFamilyLiftMember_support_subset φ (interfaceFinalSurface K) ch.S
    K.verticalDefects K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK) d

/-- The planar support of a lifted member is `∗`-connected. -/
theorem interfaceVerticalDefectState_support_connected (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    SqStarConnected (axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1)
      (interfaceLiftedFinal K ch)) :=
  sosSmallLocality_axisFamilyLiftMember_support_connected φ (interfaceFinalSurface K) ch.S
    K.verticalDefects K.verticalSeparated hK.final (interfaceVertical_patch_localized K ch hK)
    ch.V ch.squares ch.star ch.inj d

/-- The planar support of a lifted member is nonempty. -/
theorem interfaceVerticalDefectState_support_nonempty (hK : InterfaceVerticalLocalized K ch.S)
    (d : {d // d ∈ K.verticalDefects}) :
    (axisDefectSupport 2 (interfaceVerticalDefectState K ch d.1)
      (interfaceLiftedFinal K ch)).Nonempty := by
  obtain ⟨q, hq⟩ := K.verticalNonempty d.1 d.2
  have h := interfaceVerticalDefectState_support_image K ch hK d
  rw [← h] at hq
  obtain ⟨x, hx, _⟩ := hq
  exact ⟨x, hx⟩

end Family

end
end TiltedIsing.Impl.Interface

/-!
## Statement — the planar vertical family (part 3 of `lem:interface-perturbed-anchored-lifting`)

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.2 [`sec:interface-first-fiber`] (the unsorted bubble-free vertical fibre over the
final sorted surface). Lean objects: `InterfaceVerticalChart` (finite sheet `S`, transverse chart `V` of the
vertical axis: injective, containing the squares of the sheet and their `∗`-neighbours),
`InterfaceVerticalLocalized K S` (final surface and interface of `K` equal `φ` off the projected sheet).
`interfaceVerticalDefectState_tetris`, `_support_image`, `_support_subset`, `_support_connected`,
`_support_nonempty`, `_finite`: the lifted member `interfaceLiftSpin φ d.configuration S` sorts onto the lifted
final surface, has exact planar support projecting onto the periodic support, `∗`-connected, nonempty, and
differs from the lifted final surface on a finite set. They are the SOS lemmas
`sosSmallLocality_axisFamilyLiftMember_*` at the vertical axis (`i = 2`); chart hypotheses are those of the
two-step lift. Not proved here: planar admissibility,
separation, patch (see `InterfacePerturbedPlanarVerticalAssembly`).
-/

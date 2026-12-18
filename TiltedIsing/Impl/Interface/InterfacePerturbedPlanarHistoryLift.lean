-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarVerticalAssembly
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierEquiv

/-! # The planar three-stage lift of a complete interface history on a chart

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], parts 2--3: given
chart data (a finite sheet `W` of cubes, an injective neighbourhood `T`, and transverse charts `V j` of
the three axes: the data of the two-step lift `sosSmallLocality_liftHistory`) and a complete periodic
history `K` localized on the sheet, `interfacePlanarHistoryLift K ch` is the finite planar
three-stage history `InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)` whose lower stages
are the two-step lift (`SmallLocalityHistoryInverse`, `planarHistory_forget`) and whose third stage is
the lift of `InterfacePerturbedPlanarVerticalAssembly`.

PROVEN here (no hypothesis beyond the chart data and the localization of `K`): the carrier
`InterfaceFinitePlanarHistory` is inhabited by this lift with its interface equal to the lifted
interface (`interfacePlanarHistoryLift_interface`), and copying the lifted interface through the chart
recovers the periodic interface (`interfacePlanarHistoryLift_copy`, the clause
`K.interface = copy ...` of `InterfacePerturbedPlanarAnchoredHistoryIdentification`).

NOT here: the choice of the chart from a window of faces (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], the anchoring of every
changed cube in the lifted expanded footprint), injectivity of `K ↦ lift K` on window histories, the
observation clause, and the label equivalence (part 4, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- Chart data for the planar lift of a complete history: the data of `sosSmallLocality_liftHistory`
(sheet `↑W`, injective neighbourhood `T`, transverse charts `V j` of the three axes). -/
structure InterfaceHistoryChart (n Θ₁ Θ₂ : ℕ+) where
  /-- The chosen sheet of cubes (`S = ↑W`). -/
  W : Finset Cube
  /-- A neighbourhood of the sheet on which the physical projection is injective. -/
  T : Set Cube
  /-- The transverse chart of each axis. -/
  V : Fin 3 → Set Square
  sheet_subset : (W : Set Cube) ⊆ T
  inj : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T
  neighbors : ∀ j : Fin 3, ∀ c ∈ (W : Set Cube),
    c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T
  squares : ∀ j : Fin 3, (W : Set Cube) ⊆ axisPlanePoint j ⁻¹' V j
  star : ∀ j : Fin 3, ∀ x ∈ axisPlanePoint j '' (W : Set Cube), ∀ y, SqStarAdj x y → y ∈ V j
  transverse_inj : ∀ j : Fin 3,
    Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ j) (V j)

namespace InterfaceHistoryChart

/-- The vertical-axis chart of a history chart. -/
def vertical (ch : InterfaceHistoryChart n Θ₁ Θ₂) : InterfaceVerticalChart n Θ₁ Θ₂ where
  S := (ch.W : Set Cube)
  V := ch.V 2
  finite := ch.W.finite_toSet
  squares := ch.squares 2
  star := ch.star 2
  inj := ch.transverse_inj 2

end InterfaceHistoryChart

/-- A complete history is localized on the sheet of a chart: its intermediate and final surfaces and
its interface agree with the reference off the projected sheet. -/
structure InterfaceHistoryLocalized (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (ch : InterfaceHistoryChart n Θ₁ Θ₂) : Prop where
  lower : ∀ c : Cube, qCube c ∉ qCube '' (ch.W : Set Cube) →
    K.lower.intermediate c = φ.1 c ∧ K.lower.finalSurface c = φ.1 c
  interface : ∀ c : Cube, qCube c ∉ qCube '' (ch.W : Set Cube) → K.interface c = φ.1 c

section Lift

variable (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (ch : InterfaceHistoryChart n Θ₁ Θ₂)
  (hK : InterfaceHistoryLocalized K ch)

theorem InterfaceHistoryLocalized.toVertical (hK : InterfaceHistoryLocalized K ch) :
    InterfaceVerticalLocalized K ch.vertical.S :=
  ⟨fun c hc => (hK.lower c hc).2, hK.interface⟩

/-- The two-step part of a localized complete history, as an embedded history of the SOS lift. -/
def InterfaceHistoryLocalized.embedded (hK : InterfaceHistoryLocalized K ch) :
    SosEmbeddedHistory φ hφ (ch.W : Set Cube) := ⟨K.lower, hK.lower⟩

/-- The two lower planar stages (the proof of Lemma 4.13 [`lem:sos-small-locality`], `sosSmallLocality_liftHistory`, window forgotten). -/
def interfacePlanarLower (hK : InterfaceHistoryLocalized K ch) :
    SosFinitePlanarHistory (planarHistory_reference φ hφ) :=
  planarHistory_forget φ ch.W hφ
    (sosSmallLocality_liftHistory φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset
      ch.inj ch.neighbors (fun j => ch.V (j.castAdd 1)) (fun j => ch.squares (j.castAdd 1))
      (fun j => ch.star (j.castAdd 1)) (fun j => ch.transverse_inj (j.castAdd 1))
      (hK.embedded K ch))

/-- The lifted final state of the lower stages is the pointwise lift of the final surface. -/
theorem interfacePlanarLower_final (hK : InterfaceHistoryLocalized K ch) :
    (interfacePlanarLower K ch hK).finalState.1 = interfaceLiftedFinal K ch.vertical := rfl

/-- The lifted final surface is an SOS spin: the vertical order is a retained order of the lifted
two-step history (`sosSmallLocality_historyLiftStates_spinConstraints`). -/
theorem interfaceLiftedFinal_isSosSpin (hK : InterfaceHistoryLocalized K ch) :
    ∃ h : Square → ℤ, interfaceLiftedFinal K ch.vertical = sosSpin h := by
  have hc := sosSmallLocality_historyLiftStates_spinConstraints (φ := φ) (hφ := hφ)
    (ch.W : Set Cube) ch.T ch.W.finite_toSet ch.sheet_subset ch.inj
    (fun j => ch.V (j.castAdd 1)) (fun j => ch.squares (j.castAdd 1))
    (fun j => ch.transverse_inj (j.castAdd 1)) ch.neighbors (hK.embedded K ch)
  exact interface_exists_sosSpin_of_antitone _ (interfaceLiftedFinal_hasFiberEnds K ch.vertical 2)
    hc.2.2.2.2

/-- **The planar three-stage lift of a localized complete history.** Lower stages: the lift of the
two-step history; third stage: the lifted vertical defects (`interfaceVerticalFamilyLift`); interface:
the pointwise lift of the periodic interface. -/
def interfacePlanarHistoryLift (hK : InterfaceHistoryLocalized K ch) :
    InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) where
  lower := interfacePlanarLower K ch hK
  vertical := interfaceVerticalFamilyLift K ch.vertical (hK.toVertical K ch)
    (interfaceLiftedFinal_isSosSpin K ch hK)
  separated := by
    intro d hd e he hde x hx y hy
    obtain ⟨d', -, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨e', -, rfl⟩ := Finset.mem_map.mp he
    exact interfaceVerticalFamily_separated K ch.vertical (hK.toVertical K ch) d' e'
      (fun h => hde (congrArg _ h)) x hx y hy
  interface := ⟨interfaceLiftedInterface K ch.vertical,
    interfaceLiftedInterface_finite K ch.vertical⟩
  admissible := interfaceLiftedInterface_admissible K ch.vertical (hK.toVertical K ch)
    (interfaceLiftedFinal_isSosSpin K ch hK)
  patch := by
    refine ⟨?_, ?_⟩
    · intro d hd c hc
      obtain ⟨d', -, rfl⟩ := Finset.mem_map.mp hd
      exact interfaceLiftedInterface_patch_support K ch.vertical (hK.toVertical K ch) d' c hc
    · intro c hc
      exact interfaceLiftedInterface_patch_off K ch.vertical (hK.toVertical K ch) c
        (fun d => hc _ (Finset.mem_map.mpr ⟨_, Finset.mem_attach _ _, rfl⟩))
  sorted := interfaceLiftedInterface_tetris K ch.vertical (hK.toVertical K ch)

/-- The interface of the planar lift is the pointwise lift of the periodic interface. -/
theorem interfacePlanarHistoryLift_interface (hK : InterfaceHistoryLocalized K ch) :
    (interfacePlanarHistoryLift K ch hK).interface.1 = interfaceLiftedInterface K ch.vertical :=
  rfl

/-- **Copying the lifted interface through the chart recovers the periodic interface.** This is the
clause `K.interface = fun c => (LocalCopy.copy _ _ S lifted).1 (qCube c)` of
`InterfacePerturbedPlanarAnchoredHistoryIdentification`, with `S = ↑ch.W`. -/
theorem interfacePlanarHistoryLift_copy (hK : InterfaceHistoryLocalized K ch)
    (hs : ∀ c, c ∉ (ch.W : Set Cube) →
      (interfacePlanarHistoryLift K ch hK).interface.1 c =
        (planarHistory_reference φ hφ).spin c) :
    let lifted : LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) (ch.W : Set Cube) :=
      ⟨(interfacePlanarHistoryLift K ch hK).interface.1, fun c hc => (hs c hc).trans rfl⟩
    K.interface = fun c => (LocalCopy.copy _ _ (ch.W : Set Cube) lifted).1 (qCube c) := by
  intro lifted
  let sd := sosSmallLocality_localizedSurfaceState φ (interfaceSurfaceOf K) (ch.W : Set Cube)
    hK.interface
  have hlift : lifted = LocalCopy.lift qCube (sosSmallLocality_surfaceSpin φ)
      (ch.W : Set Cube) sd := Subtype.ext rfl
  have hinj : Set.InjOn qCube (ch.W : Set Cube) := ch.inj.mono ch.sheet_subset
  have := (LocalCopy.equiv qCube (sosSmallLocality_surfaceSpin φ) (ch.W : Set Cube)
    hinj).apply_symm_apply sd
  change LocalCopy.copy qCube _ (ch.W : Set Cube) (LocalCopy.lift qCube _ (ch.W : Set Cube) sd) =
    sd at this
  funext c
  rw [hlift, this]
  rfl

/-- The planar lift forgets nothing about the periodic interface: it determines the interface of `K`. -/
theorem interfacePlanarHistoryLift_interface_injective (K' : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hK' : InterfaceHistoryLocalized K' ch)
    (h : (interfacePlanarHistoryLift K ch hK).interface.1 =
      (interfacePlanarHistoryLift K' ch hK').interface.1) :
    K.interface = K'.interface := by
  have hs : ∀ (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (hK : InterfaceHistoryLocalized K ch)
      c, c ∉ (ch.W : Set Cube) → (interfacePlanarHistoryLift K ch hK).interface.1 c =
        (planarHistory_reference φ hφ).spin c := by
    intro K hK c hc
    exact interfaceLiftSpin_of_notMem hc
  have e1 := interfacePlanarHistoryLift_copy K ch hK (hs K hK)
  have e2 := interfacePlanarHistoryLift_copy K' ch hK' (hs K' hK')
  refine e1.trans (Eq.trans ?_ e2.symm)
  funext c
  simp only [h]

end Lift

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfacePlanarHistoryLift`, `interfacePlanarHistoryLift_copy`

Source: `lem:interface-perturbed-anchored-lifting` parts 2--3 (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) and the copy-chart clause of
the history identification (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). `InterfaceHistoryChart` (sheet `↑W`, neighbourhood `T`, transverse
charts `V j`: the data of `sosSmallLocality_liftHistory`), `InterfaceHistoryLocalized K ch` (intermediate and
final surfaces and interface equal `φ` off the projected sheet). `interfacePlanarHistoryLift K ch hK :
InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)`: lower stages = the two-step lift with the window
forgotten, third stage and interface as in `InterfacePerturbedPlanarVerticalAssembly`. `interfacePlanarHistoryLift_copy`:
`K.interface = copy` of the lifted interface through the chart (given `hs`, the lifted interface equals the
reference off the sheet, which `interfaceLiftSpin_of_notMem` supplies). `interfacePlanarHistoryLift_interface_injective`:
the lifted interface determines `K.interface`. PROVEN for every chart and every localized `K`; no hypothesis
beyond the chart data and the localization. Not proved: that
every window history is localized on a chart (the anchoring of the changed cubes in the lifted expanded
footprint, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

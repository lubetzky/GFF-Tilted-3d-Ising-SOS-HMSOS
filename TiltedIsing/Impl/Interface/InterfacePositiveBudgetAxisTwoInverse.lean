-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryCarriers
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion
public import TiltedIsing.Impl.Sos.ActualLayerQuotientInverse
public import TiltedIsing.Impl.Sos.ActualLayerQuotientBridge

/-! # Direction-two inverse for binary-column quotient codes

The third inverse step uses binary column states, with no transverse monotonicity assumption.
The quotient state already supplies plane no-bubble; together with its finite tilted carrier this
gives the full torus bubble-free condition needed by `AxisTorusDefect`
(§3.3.2 [`sec:interface-first-fiber`]; the proof of Lemma 3.24 [`lem:interface-components`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A fixed-reference direction-two quotient code consists of the actual binary-column state,
its exact disagreement support, connectedness of that support, and a finite tilted-cylinder
witness. The two fields beyond the quotient fiber are precisely what is needed to recover an
actual connected `AxisTorusDefect`; there is no transverse monotonicity field. -/
structure InterfaceAxisTwoQuotientCode
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)) where
  state : QuotientOneStepFiber (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2) h
  support : Set (TransverseQuotientSites (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
  support_eq : quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)
    h state = support
  supportNonempty : support.Nonempty
  supportConnected : ((quotientSupportGraph
    (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)).induce support).Connected
  finiteCarrier : ∃ M : ℕ,
    axisUnrotatedConfig 2 state.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M

/-- The support/value code is an exact quotient modification of the fixed SOS reference. -/
theorem interfaceAxisTwoQuotientCode_modification
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (c : InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h) :
    IsQuotientModification (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)
      c.state.1 h c.support := by
  refine ⟨c.state.2.1, c.state.2.2.1, c.state.2.2.2, ?_⟩
  have hLift := quotientFiberDefectSupport_lift
    (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2) h c.state
  rw [quotientFiberDefectSupportFinset_coe_eq _ h c.state] at hLift
  rw [c.support_eq] at hLift
  exact hLift

/-- Reconstruct the actual direction-two torus defect from its quotient code over a fixed
reference. The configuration is the code's binary-column state; the support is transported across
the definitional axis-square/quotient identification. -/
noncomputable def interfaceAxisTwoQuotientCodeToDefect
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (href : axisRotatedConfig 2 φ = sosSpin h.1)
    (c : InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h) :
    AxisTorusDefect n Θ₁ Θ₂ 2 φ := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let D := c.support
  let raw := axisUnrotatedConfig 2 c.state.1
  let support : Set (AxisSquareTorus n Θ₁ Θ₂ 2) :=
    {q | cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q ∈ D}
  let M := Classical.choose c.finiteCarrier
  have hcarrier : raw ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    exact Classical.choose_spec c.finiteCarrier
  have hmod := interfaceAxisTwoQuotientCode_modification h c
  have hrawEq : raw = c.state.1 := by
    funext cube
    simp [raw, axisUnrotatedConfig, axisRotateCube, axisPlanePoint, cubeCoord]
  have hPlaneRaw : PlaneNoBubble raw := by
    rw [hrawEq]
    exact hmod.2.1
  have hBubble : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M raw :=
    interfacePlaneNoBubble_to_isBubbleFree hcarrier hPlaneRaw
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M raw hcarrier 2
  have hrawRot : axisRotatedConfig 2 raw = c.state.1 := by
    change axisRotatedConfig 2 (axisUnrotatedConfig 2 c.state.1) = c.state.1
    exact axisRotatedConfig_axisUnrotatedConfig 2 c.state.1
  have hgraph : tetris 2 raw = sosSpin h.1 := by
    funext cube
    rw [tetris_apply 2 raw hends cube]
    have hcharge : charge (fiber 2 raw cube) = h.1 (squareOfCube cube) := by
      rw [hrawEq]
      have hfiber : fiber 2 c.state.1 cube =
          fiber 2 c.state.1 (cube.1, cube.2.1, 0) := by
        funext z
        rfl
      rw [hfiber]
      simpa [column, squareOfCube] using hmod.2.2.1 (squareOfCube cube)
    rw [hcharge]
    rfl
  have hreference : φ = sosSpin h.1 := by
    have hrot : axisRotatedConfig 2 φ = φ := by
      funext cube
      rfl
    rw [hrot] at href
    exact href
  have hTetris : tetris 2 raw = φ := hgraph.trans hreference.symm
  have hs : axisSetToQuotient 2 support = D := by
    ext q
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q) ∈ D) ↔
      q ∈ D
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
    rfl
  have hconnected : AxisQuotientSqStarConnected 2 support := by
    have h := axisSqStarConnected_of_quotientGraph D c.supportConnected
    change AxisQuotientSqStarConnected 2 (axisSetToQuotient 2 support)
    rw [hs]
    exact h
  have hsupportLift : axisDefectSupport 2 raw φ = axisSupportLift 2 support := by
    have hplane : PlaneDiffSupport c.state.1 h.1 = quotientSupportLift Q D :=
      hmod.2.2.2
    have hphi : φ = sosSpin h.1 := hreference
    have hdiff : PlaneDiffSupport raw h.1 = quotientSupportLift Q D := by
      rw [hrawEq]
      exact hplane
    have haxis : axisDefectSupport 2 raw φ = PlaneDiffSupport raw h.1 := by
      ext v
      simp [axisDefectSupport, axisDefectSupport.axisFiber,
        axisDefectSupport.axisFiberBase, axisSortingFiberBase, fiber, setCubeCoord,
        column, PlaneDiffSupport, hphi]
    have haxisSupport : axisSupportLift 2 support = quotientSupportLift Q D := by
      ext v
      change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
          (QuotientAddGroup.mk v : TransverseQuotientSites Q) ∈ D) ↔
        (QuotientAddGroup.mk v ∈ D)
      cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
      rfl
    exact haxis.trans hdiff |>.trans haxisSupport.symm
  exact
    { configuration := raw
      support := support
      periodicBubbleFree := ⟨M, hcarrier, hBubble⟩
      tetrisImage := hTetris
      supportLiftEq := hsupportLift
      connected := hconnected }

/-- The inverse defect has exactly the coded configuration, quotient support, and charge height.
This is the round trip from a supported binary-column code to an actual direction-two defect. -/
theorem interfaceAxisTwoQuotientCodeToDefect_roundTrip
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (href : axisRotatedConfig 2 φ = sosSpin h.1)
    (c : InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h) :
    let d := interfaceAxisTwoQuotientCodeToDefect h href c
    axisRotatedConfig 2 d.configuration = c.state.1 ∧
      axisDefectSupportQuotient d = c.support ∧
      axisQuotientHeight d = h.1 := by
  classical
  dsimp only
  let d := interfaceAxisTwoQuotientCodeToDefect h href c
  constructor
  · change axisRotatedConfig 2 (axisUnrotatedConfig 2 c.state.1) = c.state.1
    exact axisRotatedConfig_axisUnrotatedConfig 2 c.state.1
  constructor
  · ext q
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
        (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q) ∈ c.support) ↔
      q ∈ c.support
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
    rfl
  · funext v
    have hcharge := (interfaceAxisTwoQuotientCode_modification h c).2.2.1 v
    have hconfig : axisUnrotatedConfig 2 c.state.1 = c.state.1 := by
      funext cube
      rfl
    have hfiber : fiber 2 c.state.1 (v.1, v.2, 0) = column c.state.1 v := by
      funext z
      rfl
    change charge (fiber 2 (axisUnrotatedConfig 2 c.state.1) (v.1, v.2, 0)) = h.1 v
    rw [hconfig, hfiber]
    exact hcharge

/-- Encode an actual nonempty direction-two defect at the fixed reference height. -/
noncomputable def interfaceAxisTwoDefectToQuotientCode
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) (hne : d.support.Nonempty)
    (hheight : axisQuotientHeight d = h.1) :
    InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h := by
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ 2
  let hEq : axisQuotientPeriodicHeight d = h := Subtype.ext hheight
  let D := axisDefectSupportQuotient d
  have hmodOwn := axisTorusDefect_quotientModification d
  have hmod : IsQuotientModification Q (axisRotatedConfig 2 d.configuration) h D := by
    simpa only [hEq] using hmodOwn
  let state : QuotientOneStepFiber Q h :=
    ⟨axisRotatedConfig 2 d.configuration,
      ⟨hmod.1, hmod.2.1, hmod.2.2.1⟩⟩
  have hsupport : quotientFiberDefectSupport Q h state = D :=
    quotientFiberDefectSupport_eq_of_modification Q h _ D hmod
  have hcarrier : ∃ M : ℕ,
      axisUnrotatedConfig 2 state.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    rcases d.periodicBubbleFree with ⟨M, hM, _⟩
    refine ⟨M, ?_⟩
    have hconfig : axisUnrotatedConfig 2 (axisRotatedConfig 2 d.configuration) =
        d.configuration := by
      funext cube
      simp [axisUnrotatedConfig, axisRotatedConfig, axisUnrotateCube_axisRotateCube]
    change axisUnrotatedConfig 2 (axisRotatedConfig 2 d.configuration) ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
    rw [hconfig]
    exact hM
  refine ⟨state, D, hsupport, ?_, ?_, hcarrier⟩
  · exact (axisDefectSupportQuotient_nonempty_iff d).2 hne
  · exact axisDefectSupportQuotient_connected d hne

/-- The fixed-reference quotient code is determined by its values; its support is the exact
disagreement set, so it follows from the state. -/
theorem interfaceAxisTwoQuotientCode_ext
    {h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)}
    {a b : InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h}
    (hstate : a.state = b.state) : a = b := by
  cases a with
  | mk astate asupport asupportEq anonne aconnected acarrier =>
    cases b with
    | mk bstate bsupport bsupportEq bnonne bconnected bcarrier =>
      cases hstate
      have hsupport : asupport = bsupport := asupportEq.symm.trans bsupportEq
      cases hsupport
      rfl

/-- The inverse has the coded binary-column value at every point, while its modification
condition makes those columns agree with the reference at every unsupported quotient square. -/
theorem interfaceAxisTwoQuotientCodeToDefect_values
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (href : axisRotatedConfig 2 φ = sosSpin h.1)
    (c : InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h) :
    (interfaceAxisTwoQuotientCodeToDefect h href c).configuration = c.state.1 ∧
      ∀ x : Square, QuotientAddGroup.mk x ∉ c.support →
        column c.state.1 x = column (sosSpin h.1) x := by
  constructor
  · change axisUnrotatedConfig 2 c.state.1 = c.state.1
    funext cube
    simp [axisUnrotatedConfig, axisRotateCube, axisPlanePoint, cubeCoord]
  · intro x hx
    have hdiff := (interfaceAxisTwoQuotientCode_modification h c).2.2.2
    have hnot : x ∉ PlaneDiffSupport c.state.1 h.1 := by
      rw [hdiff]
      simpa [quotientSupportLift] using hx
    simpa [PlaneDiffSupport] using hnot

/-- For a fixed lower reference, the actual nonempty direction-two defects and their binary-column
quotient codes are equivalent. Both round trips retain supported values, while support determines
the off-support reference values. -/
noncomputable def interfaceAxisTwoDefectQuotientCodeEquiv
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (href : axisRotatedConfig 2 φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ 2 φ, axisQuotientHeight d = h.1) :
    {d : AxisTorusDefect n Θ₁ Θ₂ 2 φ // d.support.Nonempty} ≃
      InterfaceAxisTwoQuotientCode (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) h where
  toFun d := interfaceAxisTwoDefectToQuotientCode h d.1 d.2 (hheight d.1)
  invFun c := ⟨interfaceAxisTwoQuotientCodeToDefect h href c,
    axisDefectSupportQuotient_nonempty_iff
      (interfaceAxisTwoQuotientCodeToDefect h href c) |>.1 <| by
        rw [interfaceAxisTwoQuotientCodeToDefect_roundTrip h href c |>.2.1]
        exact c.supportNonempty⟩
  left_inv d := by
    apply Subtype.ext
    apply axisTorusDefect_ext
    · change axisUnrotatedConfig 2 (axisRotatedConfig 2 d.1.configuration) =
        d.1.configuration
      funext cube
      change d.1.configuration (axisUnrotateCube 2 (axisRotateCube 2 cube)) =
        d.1.configuration cube
      rw [axisUnrotateCube_axisRotateCube]
    · ext q
      change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm
          (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2).symm q) ∈
            axisDefectSupportQuotient d.1) ↔ q ∈ d.1.support
      cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ 2
      rfl
  right_inv c := by
    apply interfaceAxisTwoQuotientCode_ext
    apply Subtype.ext
    exact (interfaceAxisTwoQuotientCodeToDefect_roundTrip h href c).1

/-- The quotient excess is unchanged by the code/defect equivalence. It is the finite sum of
supported dot discrepancies and of direction-labelled edge discrepancies incident to the support.
-/
theorem interfaceAxisTwoDefectQuotientCodeEquiv_excess
    {φ : Cube → Bool}
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2))
    (href : axisRotatedConfig 2 φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ 2 φ, axisQuotientHeight d = h.1)
    (d : {d : AxisTorusDefect n Θ₁ Θ₂ 2 φ // d.support.Nonempty}) :
    axisDefectQuotientExcess d.1 =
      quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ 2)
        (interfaceAxisTwoDefectQuotientCodeEquiv h href hheight d).state.1
        (interfaceAxisTwoDefectQuotientCodeEquiv h href hheight d).support := by
  simp [axisDefectQuotientExcess, interfaceAxisTwoDefectQuotientCodeEquiv,
    interfaceAxisTwoDefectToQuotientCode, axisDefectQuotientPreimage]

end
end TiltedIsing.Impl.Interface

end

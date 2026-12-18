-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerCorrespondence

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- A quotient code for one actual axis defect, retaining its quotient-fiber state, connected
nonempty support, transverse monotonicity, and finite-volume witness
(Definition 3.13 [`def:two-step-history`]; Lemma 3.15 [`lem:sos-inner-gas`]). -/
structure SosAxisQuotientDefectCode {n Θ₁ Θ₂ : ℕ+} (i : Fin 3)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) where
  state : QuotientOneStepFiber (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
  supportNonempty :
    (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h state).Nonempty
  supportConnected :
    ((quotientSupportGraph (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)).induce
      (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h state)).Connected
  antitone : AntitoneIn 1 state.1
  finiteCarrier : ∃ M, axisUnrotatedConfig i state.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M

/-- A quotient defect code is determined by its quotient-fiber state. -/
theorem sosAxisQuotientDefectCode_ext
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)}
    {a b : SosAxisQuotientDefectCode i h} (hstate : a.state = b.state) : a = b := by
  cases a with
  | mk astate anonne aconn aanti acarrier =>
    cases b with
    | mk bstate bnonne bconn banti bcarrier =>
      have hstate' : astate = bstate := hstate
      cases hstate'
      rfl

/-- The finite support representative, viewed as a set, is the quotient-fiber defect support. -/
theorem quotientFiberDefectSupportFinset_coe_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (s : QuotientOneStepFiber Q h) :
    (quotientFiberDefectSupportFinset Q h s : Set (TransverseQuotientSites Q)) =
      quotientFiberDefectSupport Q h s := by
  ext v
  simp [quotientFiberDefectSupportFinset, quotientFiberDefectSupport]

/-- The axis-to-quotient support transport preserves nonemptiness. -/
theorem axisDefectSupportQuotient_nonempty_iff
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (axisDefectSupportQuotient d).Nonempty ↔ d.support.Nonempty := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q, ?_⟩
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm q) ∈ d.support
      at hq
    simpa using hq
  · rintro ⟨q, hq⟩
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q, ?_⟩
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q)) ∈ d.support
    simpa using hq

/-- Axis defects are determined by their configuration and quotient support; their remaining
fields are propositions (Definition 3.13 [`def:two-step-history`]). -/
theorem axisTorusDefect_ext
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    {d e : AxisTorusDefect n Θ₁ Θ₂ i φ}
    (hconfig : d.configuration = e.configuration)
    (hsupport : d.support = e.support) : d = e := by
  cases d with
  | mk dconfig dsupport dperiodic dtetris dsupportLift dconnected =>
    cases e with
    | mk econfig esupport eperiodic etetris esupportLift econnected =>
      simp only at hconfig hsupport
      subst econfig
      subst esupport
      congr

/-- Encode a source torus defect as the quotient state at a fixed reference height. -/
noncomputable def axisDefectToSosQuotientCode
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (hheight : axisQuotientHeight d = h.1)
    (hne : d.support.Nonempty) (hanti :
      AntitoneIn 1 (axisRotatedConfig i d.configuration)) :
    SosAxisQuotientDefectCode i h := by
  classical
  have hEq : axisQuotientPeriodicHeight d = h := Subtype.ext hheight
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D := axisDefectSupportQuotient d
  have hmodOwn : IsQuotientModification Q (axisRotatedConfig i d.configuration)
      (axisQuotientPeriodicHeight d) D := axisTorusDefect_quotientModification d
  have hmod : IsQuotientModification Q (axisRotatedConfig i d.configuration) h D := by
    simpa only [hEq] using hmodOwn
  let s : QuotientOneStepFiber Q h :=
    ⟨axisRotatedConfig i d.configuration, ⟨hmod.1, hmod.2.1, hmod.2.2.1⟩⟩
  have hsupp : quotientFiberDefectSupport Q h s = axisDefectSupportQuotient d :=
    quotientFiberDefectSupport_eq_of_modification Q h _ _ hmod
  have hne' : (axisDefectSupportQuotient d).Nonempty := by
    rcases hne with ⟨x, hx⟩
    refine ⟨cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) x, ?_⟩
    change (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
      (cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) x)) ∈ d.support
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    exact hx
  let M := Classical.choose d.periodicBubbleFree
  have hM : d.configuration ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    (Classical.choose_spec d.periodicBubbleFree).1
  refine ⟨s, ?_, ?_, hanti, ?_⟩
  · rw [hsupp]
    exact hne'
  · rw [hsupp]
    exact axisDefectSupportQuotient_connected d hne
  · refine ⟨M, ?_⟩
    have hconfig : axisUnrotatedConfig i (axisRotatedConfig i d.configuration) =
        d.configuration := by
      funext c
      simp [axisUnrotatedConfig, axisRotatedConfig, axisUnrotateCube_axisRotateCube]
    rw [show s.1 = axisRotatedConfig i d.configuration from rfl, hconfig]
    exact hM

/-- The encoded state has exactly the rotated configuration and quotient support of its source
defect. -/
theorem axisDefectToSosQuotientCode_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (hheight : axisQuotientHeight d = h.1)
    (hne : d.support.Nonempty)
    (hanti : AntitoneIn 1 (axisRotatedConfig i d.configuration)) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
      (axisDefectToSosQuotientCode d h hheight hne hanti).state =
        axisDefectSupportQuotient d := by
  classical
  have hEq : axisQuotientPeriodicHeight d = h := Subtype.ext hheight
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D := axisDefectSupportQuotient d
  have hmodOwn : IsQuotientModification Q (axisRotatedConfig i d.configuration)
      (axisQuotientPeriodicHeight d) D := axisTorusDefect_quotientModification d
  have hmod : IsQuotientModification Q (axisRotatedConfig i d.configuration) h D := by
    simpa only [hEq] using hmodOwn
  have hsupp := quotientFiberDefectSupport_eq_of_modification Q h
    (axisRotatedConfig i d.configuration) D hmod
  change quotientFiberDefectSupport Q h
    (axisDefectToSosQuotientCode d h hheight hne hanti).state = D
  simpa [axisDefectToSosQuotientCode, Q, D] using hsupp

/-- Reconstruct an actual axis defect from a quotient code and its reference graph. The finite
carrier witness supplies the source class, while the connected quotient support supplies the
source connectedness field. -/
noncomputable def sosQuotientCodeToAxisDefect
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (c : SosAxisQuotientDefectCode i h) : AxisTorusDefect n Θ₁ Θ₂ i φ := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D := quotientFiberDefectSupport Q h c.state
  let M := Classical.choose c.finiteCarrier
  have hM : axisUnrotatedConfig i c.state.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    Classical.choose_spec c.finiteCarrier
  have hmod : IsQuotientModification Q c.state.1 h D := by
    refine ⟨c.state.2.1, c.state.2.2.1, c.state.2.2.2, ?_⟩
    have hLift := quotientFiberDefectSupport_lift Q h c.state
    rw [quotientFiberDefectSupportFinset_coe_eq Q h c.state] at hLift
    simpa [D] using hLift
  exact axisQuotientModification_to_axisDefect hi M h href D c.state.1 hmod
    c.antitone hM c.supportConnected

/-- The reconstructed defect retains the exact quotient configuration, support, and charge
height, so the code-to-defect map loses no quotient data. -/
theorem sosQuotientCodeToAxisDefect_roundTrip
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (c : SosAxisQuotientDefectCode i h) :
    let d := sosQuotientCodeToAxisDefect hi h href c
    axisRotatedConfig i d.configuration = c.state.1 ∧
      axisDefectSupportQuotient d =
        quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h c.state ∧
      axisQuotientHeight d = h.1 := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D := quotientFiberDefectSupport Q h c.state
  let M := Classical.choose c.finiteCarrier
  have hM : axisUnrotatedConfig i c.state.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M :=
    Classical.choose_spec c.finiteCarrier
  have hmod : IsQuotientModification Q c.state.1 h D := by
    refine ⟨c.state.2.1, c.state.2.2.1, c.state.2.2.2, ?_⟩
    have hLift := quotientFiberDefectSupport_lift Q h c.state
    rw [quotientFiberDefectSupportFinset_coe_eq Q h c.state] at hLift
    simpa [D] using hLift
  simpa [sosQuotientCodeToAxisDefect, Q, D] using
    axisQuotientModification_to_axisDefect_roundTrip hi M h href D c.state.1 hmod
      c.antitone hM c.supportConnected

/-- The one-defect quotient code and actual torus defect are equivalent after retaining exactly
the source nonempty-support and transverse-monotonicity conditions. -/
noncomputable def sosAxisQuotientDefectEquiv
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ i φ, axisQuotientHeight d = h.1) :
    {d : AxisTorusDefect n Θ₁ Θ₂ i φ //
      d.support.Nonempty ∧ AntitoneIn 1 (axisRotatedConfig i d.configuration)} ≃
      SosAxisQuotientDefectCode i h where
  toFun x := axisDefectToSosQuotientCode x.1 h (hheight x.1) x.2.1 x.2.2
  invFun c := by
    let d := sosQuotientCodeToAxisDefect hi h href c
    have hround := sosQuotientCodeToAxisDefect_roundTrip hi h href c
    dsimp only at hround
    have hne : (axisDefectSupportQuotient d).Nonempty := by
      rw [hround.2.1]
      exact c.supportNonempty
    have hanti : AntitoneIn 1 (axisRotatedConfig i d.configuration) := by
      rw [hround.1]
      exact c.antitone
    exact ⟨d, (axisDefectSupportQuotient_nonempty_iff d).mp hne, hanti⟩
  left_inv x := by
    apply Subtype.ext
    let d := sosQuotientCodeToAxisDefect hi h href
      (axisDefectToSosQuotientCode x.1 h (hheight x.1) x.2.1 x.2.2)
    have hround := sosQuotientCodeToAxisDefect_roundTrip hi h href
      (axisDefectToSosQuotientCode x.1 h (hheight x.1) x.2.1 x.2.2)
    change axisRotatedConfig i d.configuration =
      (axisDefectToSosQuotientCode x.1 h (hheight x.1) x.2.1 x.2.2).state.1 ∧ _ at hround
    have hconfig : axisRotatedConfig i d.configuration =
        axisRotatedConfig i x.1.configuration := by
      simpa [d, axisDefectToSosQuotientCode] using hround.1
    have hconfig' : d.configuration = x.1.configuration := by
      have h := congrArg (axisUnrotatedConfig i) hconfig
      have hleft : axisUnrotatedConfig i (axisRotatedConfig i d.configuration) =
          d.configuration := by
        funext c
        simp [axisUnrotatedConfig, axisRotatedConfig, axisUnrotateCube_axisRotateCube]
      have hright : axisUnrotatedConfig i (axisRotatedConfig i x.1.configuration) =
          x.1.configuration := by
        funext c
        simp [axisUnrotatedConfig, axisRotatedConfig, axisUnrotateCube_axisRotateCube]
      exact hleft.symm.trans (h.trans hright)
    have hsupport : axisDefectSupportQuotient d = axisDefectSupportQuotient x.1 := by
      calc
        axisDefectSupportQuotient d =
            quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
              (axisDefectToSosQuotientCode x.1 h (hheight x.1) x.2.1 x.2.2).state := hround.2.1
        _ = axisDefectSupportQuotient x.1 := by
          exact axisDefectToSosQuotientCode_support x.1 h (hheight x.1)
            x.2.1 x.2.2
    have hsupport' : d.support = x.1.support := by
      ext q
      have hq := congrArg (fun D : Set (TransverseQuotientSites
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) =>
            cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i) q ∈ D) hsupport
      simpa [axisDefectSupportQuotient] using hq
    exact axisTorusDefect_ext hconfig' hsupport'
  right_inv c := by
    apply sosAxisQuotientDefectCode_ext
    apply Subtype.ext
    have hround := sosQuotientCodeToAxisDefect_roundTrip hi h href c
    dsimp only at hround
    have hconfig := hround.1
    change axisRotatedConfig i (sosQuotientCodeToAxisDefect hi h href c).configuration =
      c.state.1 at hconfig
    exact hconfig

end TiltedIsing.Impl.Sos

end

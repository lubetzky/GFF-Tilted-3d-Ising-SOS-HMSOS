-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverExcess
public import TiltedIsing.Impl.Sos.AxisQuotientBridge
public import TiltedIsing.Impl.Sos.StackCoverInnerStacks

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open Classical

noncomputable section

/-- The finite-transverse-quotient excess assigned to an axis defect after rotating its sorting
direction vertical. This is the exact quotient carrier and support from the bridge
(§3.2 [`sec:sos`]). -/
noncomputable def axisDefectQuotientExcess {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : ℕ :=
  quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
    (axisRotatedConfig i d.configuration) (axisDefectSupportQuotient d)

/-- The exact per-defect equality between the local Tetris excess and its finite-index quotient
excess. Direction-zero and direction-one instances are proved below from the axis-to-Ising energy
bridge. -/
def AxisDefectQuotientEnergyIdentity {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) : Prop :=
  (axisTorusDefectExcess d : ℝ) = (axisDefectQuotientExcess d : ℝ)

private theorem axisTorusDefect_referenceEnergy_le {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    TiltedIsing.isingEnergy n φ ≤ TiltedIsing.isingEnergy n d.configuration := by
  obtain ⟨M, hM, _⟩ := d.periodicBubbleFree
  have hstep := (stepExcess n Θ₁ Θ₂ M d.configuration hM i).2
  have himage : TiltedIsing.isingEnergy n (tetris i d.configuration) =
      TiltedIsing.isingEnergy n φ := congrArg (TiltedIsing.isingEnergy n) d.tetrisImage
  omega

/-- The direction-zero defect's frozen torus excess equals its finite-index quotient excess.
This discharges the quotient-energy input for the outer history family
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; quotient carrier ). -/
theorem axisDefectQuotientEnergyIdentity_axisZero {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ) : AxisDefectQuotientEnergyIdentity d := by
  have hquot := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
    (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) (axisQuotientPeriodicHeight d)
    (axisRotatedConfig 0 d.configuration) (axisDefectSupportQuotient d)
    (axisTorusDefect_quotientModification d)
  have hbase := axisTorusDefect_referenceEnergy_le d
  have hbaseReal : (TiltedIsing.isingEnergy n φ : ℝ) ≤
      TiltedIsing.isingEnergy n d.configuration := by exact_mod_cast hbase
  have hreal := axisZero_isingEnergy_eq_quotientIsingEnergy_sub d
  have hreal' : (TiltedIsing.isingEnergy n d.configuration : ℝ) -
      TiltedIsing.isingEnergy n φ =
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) : ℝ) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosSpin (axisQuotientPeriodicHeight d).1) := by
    simpa only [axisQuotientPeriodicHeight] using hreal
  have hquotOrderReal :
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosSpin (axisQuotientPeriodicHeight d).1) : ℝ) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) := by
    linarith [hreal']
  have hquotOrder : quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
      (sosSpin (axisQuotientPeriodicHeight d).1) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) := by exact_mod_cast hquotOrderReal
  unfold AxisDefectQuotientEnergyIdentity
  change (axisTorusDefectExcess d : ℝ) = (axisDefectQuotientExcess d : ℝ)
  unfold axisDefectQuotientExcess
  calc
    (axisTorusDefectExcess d : ℝ) =
        (TiltedIsing.isingEnergy n d.configuration : ℝ) - TiltedIsing.isingEnergy n φ :=
      axisTorusDefectExcess_eq d
    _ = (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) : ℝ) -
        quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
          (sosSpin (axisQuotientPeriodicHeight d).1) := hreal'
    _ = ((quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosSpin (axisQuotientPeriodicHeight d).1) : ℕ) : ℝ) :=
      (Nat.cast_sub hquotOrder).symm
    _ = (quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (axisRotatedConfig 0 d.configuration) (axisDefectSupportQuotient d) : ℝ) := by
      exact congrArg (fun k : ℕ => (k : ℝ)) hquot.symm

/-- The direction-one defect's frozen torus excess equals its finite-index quotient excess.
This discharges the quotient-energy input for the inner history family
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]; quotient carrier ). -/
theorem axisDefectQuotientEnergyIdentity_axisOne {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 φ) : AxisDefectQuotientEnergyIdentity d := by
  have hquot := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub
    (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) (axisQuotientPeriodicHeight d)
    (axisRotatedConfig 1 d.configuration) (axisDefectSupportQuotient d)
    (axisTorusDefect_quotientModification d)
  have hbase := axisTorusDefect_referenceEnergy_le d
  have hbaseReal : (TiltedIsing.isingEnergy n φ : ℝ) ≤
      TiltedIsing.isingEnergy n d.configuration := by exact_mod_cast hbase
  have hreal := axisOne_isingEnergy_eq_quotientIsingEnergy_sub d
  have hreal' : (TiltedIsing.isingEnergy n d.configuration : ℝ) -
      TiltedIsing.isingEnergy n φ =
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) : ℝ) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosSpin (axisQuotientPeriodicHeight d).1) := by
    simpa only [axisQuotientPeriodicHeight] using hreal
  have hquotOrderReal :
      (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosSpin (axisQuotientPeriodicHeight d).1) : ℝ) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) := by
    linarith [hreal']
  have hquotOrder : quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
      (sosSpin (axisQuotientPeriodicHeight d).1) ≤
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) := by exact_mod_cast hquotOrderReal
  unfold AxisDefectQuotientEnergyIdentity
  change (axisTorusDefectExcess d : ℝ) = (axisDefectQuotientExcess d : ℝ)
  unfold axisDefectQuotientExcess
  calc
    (axisTorusDefectExcess d : ℝ) =
        (TiltedIsing.isingEnergy n d.configuration : ℝ) - TiltedIsing.isingEnergy n φ :=
      axisTorusDefectExcess_eq d
    _ = (quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) : ℝ) -
        quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
          (sosSpin (axisQuotientPeriodicHeight d).1) := hreal'
    _ = ((quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) -
      quotientIsingEnergy (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosSpin (axisQuotientPeriodicHeight d).1) : ℕ) : ℝ) :=
      (Nat.cast_sub hquotOrder).symm
    _ = (quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (axisRotatedConfig 1 d.configuration) (axisDefectSupportQuotient d) : ℝ) := by
      exact congrArg (fun k : ℕ => (k : ℝ)) hquot.symm

/-- The support-energy estimate for one actual axis defect follows from the quotient
modification estimate and the explicit axis-to-quotient energy identity. -/
theorem axisTorusDefectExcess_ge_two_support_of_quotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (henergy : AxisDefectQuotientEnergyIdentity d) :
    2 * (d.support.ncard : ℝ) ≤ (axisTorusDefectExcess d : ℝ) := by
  have hquotient := axisTorusDefect_quotientSupportEnergy d
  have hquotientReal : (2 * d.support.ncard : ℝ) ≤
      (axisDefectQuotientExcess d : ℝ) := by
    exact_mod_cast hquotient
  change 2 * (d.support.ncard : ℝ) ≤ (axisTorusDefectExcess d : ℝ)
  rw [henergy]
  exact hquotientReal

/-- On the component's actual outer and inner defect members, the sum of isolated local excesses
is exactly the total component excess. The index is the disjoint sum of the two carried
families, and membership is tested in the canonical history-overlap component. -/
theorem sosComponentTotalExcess_eq_sum_componentMembers {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    (∑ d : Interface.HistoryDefect h,
      if d ∈ C.supp then sosHistoryMemberExcess h d else 0) =
      sosComponentTotalExcess h C := by
  change sosComponentMemberExcessSum h C = sosComponentTotalExcess h C
  exact (sosComponentTotalExcess_eq_sum_memberExcess h C).symm

/-- The component-restricted defect-square count used by the stack-cover aggregation. Defects
outside `C` contribute zero. -/
noncomputable def sosStackCoverComponentSupportSize {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.HistoryDefect h → ℕ := fun d =>
  if d ∈ C.supp then
    Sum.elim (fun a => a.val.support.ncard) (fun g => g.val.support.ncard) d
  else 0

/-- The component-restricted isolated excess used by the stack-cover aggregation. Its sum is
exactly the total component excess. -/
noncomputable def sosStackCoverComponentDefectExcess {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    Interface.HistoryDefect h → ℝ := fun d =>
  if d ∈ C.supp then sosHistoryMemberExcess h d else 0

/-- Once the component's singleton/row incidence has been constructed, the quotient-energy
identity discharges the local support-energy bounds and the component excess sum. The remaining
input `hpieces` is the geometric 75-per-square estimate for the actual singleton/straight-row
occurrences; `hout` and `hin` are the two footprint-overlap counts. -/
theorem sosStackCover_coverCountMultiplicity_of_componentIncidence_and_quotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    {Tile Piece : Type*} [Fintype Tile] [Fintype Piece]
    [DecidableEq Tile] [DecidableEq Piece]
    [DecidableEq (Interface.HistoryOuterDefect h)]
    [DecidableEq (Interface.HistoryInnerDefect h)]
    (A : SosStackCoverIncidence Tile
      (Interface.HistoryOuterDefect h) (Interface.HistoryInnerDefect h) Piece)
    (hOuterIdentity : ∀ a : Interface.HistoryOuterDefect h,
      AxisDefectQuotientEnergyIdentity a.1)
    (hInnerIdentity : ∀ g : Interface.HistoryInnerDefect h,
      AxisDefectQuotientEnergyIdentity g.1)
    (hpieces : ∀ d : Interface.HistoryDefect h,
      (Finset.univ.filter fun i : Piece => A.owner i = d).card ≤
        75 * sosStackCoverComponentSupportSize h C d)
    (hout : ∀ t, (Finset.univ.filter fun a =>
      t ∈ A.outerFootprint a).card ≤ 25)
    (hin : ∀ t, (Finset.univ.filter fun g =>
      t ∈ A.innerFootprint g).card ≤ 25) :
    (Fintype.card Piece : ℝ) ≤ 75 * sosComponentTotalExcess h C ∧
      ∀ t, (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50 := by
  classical
  let supportSize := sosStackCoverComponentSupportSize h C
  let defectExcess := sosStackCoverComponentDefectExcess h C
  have hsupportEnergy : ∀ d : Interface.HistoryDefect h,
      2 * (supportSize d : ℝ) ≤ defectExcess d := by
    intro d
    cases d with
    | inl a =>
        by_cases hmem : Sum.inl a ∈ C.supp
        · simpa [supportSize, defectExcess, sosStackCoverComponentSupportSize,
            sosStackCoverComponentDefectExcess, hmem, sosHistoryMemberExcess] using
            axisTorusDefectExcess_ge_two_support_of_quotientEnergy a.1 (hOuterIdentity a)
        · simp [supportSize, defectExcess, sosStackCoverComponentSupportSize,
            sosStackCoverComponentDefectExcess, hmem]
    | inr g =>
        by_cases hmem : Sum.inr g ∈ C.supp
        · simpa [supportSize, defectExcess, sosStackCoverComponentSupportSize,
            sosStackCoverComponentDefectExcess, hmem, sosHistoryMemberExcess] using
            axisTorusDefectExcess_ge_two_support_of_quotientEnergy g.1 (hInnerIdentity g)
        · simp [supportSize, defectExcess, sosStackCoverComponentSupportSize,
            sosStackCoverComponentDefectExcess, hmem]
  have hExcessSum : (∑ d : Interface.HistoryDefect h, defectExcess d) =
      sosComponentTotalExcess h C := by
    change sosComponentMemberExcessSum h C = sosComponentTotalExcess h C
    exact (sosComponentTotalExcess_eq_sum_memberExcess h C).symm
  exact sosStackCover_coverCountMultiplicity_of_localBounds A supportSize defectExcess
    (sosComponentTotalExcess h C) hpieces hsupportEnergy hExcessSum hout hin

/-- Global component excess additivity from the axis-to-quotient energy identity and the two
quotient-family factorizations. The outer and inner factorization hypotheses are the statements
that the finite-index quotient excesses of the actual patch families sum to their stage energy
drops; they are supplied by the quotient form of polymer factorization together with the
quotient-energy theorem. -/
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_quotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuterIdentity : ∀ a : Interface.HistoryOuterDefect h,
      AxisDefectQuotientEnergyIdentity a.1)
    (hInnerIdentity : ∀ g : Interface.HistoryInnerDefect h,
      AxisDefectQuotientEnergyIdentity g.1)
    (hOuterFactorization :
      (∑ a : Interface.HistoryOuterDefect h,
        (axisDefectQuotientExcess a.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1)
    (hInnerFactorization :
      (∑ g : Interface.HistoryInnerDefect h,
        (axisDefectQuotientExcess g.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n h.intermediate) :
    (∑ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      sosComponentTotalExcess h C) = h.excess := by
  have hOuter : (∑ a : Interface.HistoryOuterDefect h,
      (axisTorusDefectExcess a.1 : ℝ)) =
      (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1 := by
    calc
      _ = ∑ a : Interface.HistoryOuterDefect h,
          (axisDefectQuotientExcess a.1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hOuterIdentity a
      _ = _ := hOuterFactorization
  have hInner : (∑ g : Interface.HistoryInnerDefect h,
      (axisTorusDefectExcess g.1 : ℝ)) =
      (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n h.intermediate := by
    calc
      _ = ∑ g : Interface.HistoryInnerDefect h,
          (axisDefectQuotientExcess g.1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact hInnerIdentity g
      _ = _ := hInnerFactorization
  have hOuter' :
      (∑ a : Interface.HistoryOuterDefect h,
        Interface.historyDefectExcess h (Sum.inl a)) =
      (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1 := by
    simpa only [Interface.historyDefectExcess, Sum.elim_inl,
      axisTorusDefectExcess_eq] using hOuter
  have hInner' :
      (∑ g : Interface.HistoryInnerDefect h,
        Interface.historyDefectExcess h (Sum.inr g)) =
      (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n h.intermediate := by
    simpa only [Interface.historyDefectExcess, Sum.elim_inr,
      axisTorusDefectExcess_eq] using hInner
  calc
    _ = ∑ d : Interface.HistoryDefect h, Interface.historyDefectExcess h d := by
      simp_rw [sosComponentTotalExcess_eq_historyComponentExcess h]
      unfold Interface.historyComponentExcess
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    _ = h.excess := by
      rw [Fintype.sum_sum_type, hOuter', hInner']
      simp [twoStepHistory.excess]

/-- All inverse-step defects with the same Tetris image induce the same charge height after
rotation. This lets a separated finite history family use one common quotient reference graph. -/
theorem axisQuotientHeight_eq_of_sameTetrisImage {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (d e : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    axisQuotientHeight d = axisQuotientHeight e := by
  funext v
  let c := axisSortingFiberBase i v
  have hdEnds : HasFiberEnds i d.configuration := by
    rcases d.periodicBubbleFree with ⟨M, hM, _⟩
    exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M d.configuration hM i
  have heEnds : HasFiberEnds i e.configuration := by
    rcases e.periodicBubbleFree with ⟨M, hM, _⟩
    exact hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M e.configuration hM i
  change charge (fiber i d.configuration c) = charge (fiber i e.configuration c)
  calc
    charge (fiber i d.configuration c) = charge (fiber i (tetris i d.configuration) c) :=
      (tetris_preserves_charge i d.configuration hdEnds c).symm
    _ = charge (fiber i φ c) := by rw [d.tetrisImage]
    _ = charge (fiber i (tetris i e.configuration) c) := by rw [e.tetrisImage]
    _ = charge (fiber i e.configuration c) :=
      tetris_preserves_charge i e.configuration heEnds c

private theorem combineAxisDefectFamily_on_support {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F) (d : AxisTorusDefect n Θ₁ Θ₂ i φ)
    (hd : d ∈ F) (c : Cube)
    (hq : (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c = d.configuration c := by
  classical
  let q : AxisSquareTorus n Θ₁ Θ₂ i := QuotientAddGroup.mk (axisPlanePoint i c)
  dsimp only [combineAxisDefectFamily]
  split_ifs with hh
  · have hUniq : ∃! e, e ∈ F ∧ q ∈ e.support := by
      rcases hh with ⟨x, hx, hxq⟩
      refine ⟨x, ⟨hx, hxq⟩, ?_⟩
      intro y hy
      by_contra hne
      exact (hF x hx y hy.1 (Ne.symm hne) q hxq q hy.2 (Or.inl rfl))
    have hchoose : Classical.choose hUniq = d := by
      exact ((Classical.choose_spec hUniq).2 d ⟨hd, hq⟩).symm
    change (Classical.choose hUniq).configuration c = d.configuration c
    exact congrArg (fun x : AxisTorusDefect n Θ₁ Θ₂ i φ => x.configuration c) hchoose
  · exact False.elim (hh ⟨d, hd, hq⟩)

private theorem combineAxisDefectFamily_eq_reference_of_off_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) (hF : AxisDefectFamilySeparated F)
    (c : Cube)
    (hnone : ∀ d ∈ F,
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∉ d.support) :
    combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c = φ c := by
  classical
  unfold combineAxisDefectFamily
  have hno : ¬ ∃ d, d ∈ F ∧
      (QuotientAddGroup.mk (axisPlanePoint i c) : AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support := by
    rintro ⟨d, hd, hq⟩
    exact hnone d hd hq
  simp [hno]

/-- Rotating a separated family of axis defects gives exactly the corresponding finite-index
quotient patch combination. The family is enumerated by `e`; all patches use the common height
of the shared Tetris image. The equality is the carrier bridge used to apply quotient polymer
factorization to an actual history stage (Definition 3.13 [`def:two-step-history`]). -/
theorem combineAxisDefectFamily_rotated_eq_combineQuotientPatches
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F}) :
    axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
      combineQuotientPatches (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisQuotientPeriodicHeight d₀.1)
        (fun j => axisDefectSupportQuotient (e j).1)
        (fun j => axisRotatedConfig i (e j).1.configuration) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool := fun j => axisRotatedConfig i (e j).1.configuration
  have hheight (j : Fin F.card) : axisQuotientHeight (e j).1 = axisQuotientHeight d₀.1 :=
    axisQuotientHeight_eq_of_sameTetrisImage (e j).1 d₀.1
  have hsepQ : QuotientPairwiseSeparatedSupports Q D := by
    intro j k hjk x hx y hy hadj
    let castAxis : TransverseQuotientSites Q → AxisSquareTorus n Θ₁ Θ₂ i :=
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
    have hne : (e j).1 ≠ (e k).1 := by
      intro heq
      have heq' : e j = e k := Subtype.ext heq
      exact hjk (e.injective heq')
    have hx' : castAxis x ∈ (e j).1.support := by
      change castAxis x ∈ (e j).1.support at hx
      exact hx
    have hy' : castAxis y ∈ (e k).1.support := by
      change castAxis y ∈ (e k).1.support at hy
      exact hy
    have hrel : castAxis x = castAxis y ∨ AxisQuotientSqStarAdj i (castAxis x) (castAxis y) := by
      rcases hadj with heq | hadj
      · exact Or.inl (congrArg castAxis heq)
      · rcases hadj with ⟨a, b, ha, hb, hab⟩
        have hcastX : castAxis x = x := by
          cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
          rfl
        have hcastY : castAxis y = y := by
          cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
          rfl
        exact Or.inr ⟨a, b, by rw [hcastX]; exact ha,
          by rw [hcastY]; exact hb, hab⟩
    exact hF (e j).1 (e j).2 (e k).1 (e k).2 hne _ hx' _ hy' hrel
  have hsupport (j : Fin F.card) :
      PlaneDiffSupport (I j) (axisQuotientHeight d₀.1) =
        quotientSupportLift Q (D j) := by
    rw [show I j = axisRotatedConfig i (e j).1.configuration by rfl,
      ← hheight j]
    exact axisRotatedConfig_support_eq (e j).1
  funext c
  let c₀ := axisUnrotateCube i c
  have hproj : axisPlanePoint i c₀ = squareOfCube c := by
    fin_cases i <;> cases c <;> rfl
  have hmem (j : Fin F.card) :
      (QuotientAddGroup.mk (squareOfCube c) : TransverseQuotientSites Q) ∈ D j ↔
        (QuotientAddGroup.mk (axisPlanePoint i c₀) : AxisSquareTorus n Θ₁ Θ₂ i) ∈
          (e j).1.support := by
    rw [hproj]
    cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
    exact Iff.rfl
  by_cases hx : ∃ j, (QuotientAddGroup.mk (squareOfCube c) :
      TransverseQuotientSites Q) ∈ D j
  · have hAll := hx
    let j : Fin F.card := Classical.choose hAll
    have hj : (QuotientAddGroup.mk (squareOfCube c) : TransverseQuotientSites Q) ∈ D j :=
      Classical.choose_spec hAll
    have hq : (QuotientAddGroup.mk (axisPlanePoint i c₀) :
        AxisSquareTorus n Θ₁ Θ₂ i) ∈ (e j).1.support := (hmem j).mp hj
    change combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c₀ =
      combineQuotientPatches Q (axisQuotientPeriodicHeight d₀.1) D I c
    rw [combineAxisDefectFamily_on_support F hF (e j).1 (e j).2 c₀ hq]
    unfold combineQuotientPatches
    simp only [dif_pos hAll]
    rfl
  · have hnone : ∀ d ∈ F,
        (QuotientAddGroup.mk (axisPlanePoint i c₀) : AxisSquareTorus n Θ₁ Θ₂ i) ∉ d.support := by
      intro d hd hq
      apply hx
      let j := e.symm ⟨d, hd⟩
      have hj' : (QuotientAddGroup.mk (squareOfCube c) : TransverseQuotientSites Q) ∈ D j := by
        rw [← hproj]
        have hq' : (QuotientAddGroup.mk (axisPlanePoint i c₀) :
            TransverseQuotientSites Q) ∈ axisDefectSupportQuotient d := by
          cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
          exact hq
        have heq : (e j).1 = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, hd⟩)
        change (QuotientAddGroup.mk (axisPlanePoint i c₀) :
          TransverseQuotientSites Q) ∈ axisDefectSupportQuotient (e j).1
        rw [heq]
        exact hq'
      exact ⟨j, hj'⟩
    change combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF c₀ =
      combineQuotientPatches Q (axisQuotientPeriodicHeight d₀.1) D I c
    rw [combineAxisDefectFamily_eq_reference_of_off_support F hF c₀ hnone]
    have hbase : axisRotatedConfig i φ = sosSpin (axisQuotientHeight d₀.1) :=
      axisRotatedImage_eq_quotientGraph d₀.1
    change axisRotatedConfig i φ c = _
    rw [hbase]
    unfold combineQuotientPatches
    have hno : ¬ ∃ j, (QuotientAddGroup.mk (squareOfCube c) :
        TransverseQuotientSites Q) ∈ D j := hx
    simp [hno, axisQuotientPeriodicHeight]

/-- Quotient preimage excess adds over the rotated actual defect patches of any nonempty
separated family. The result uses exactly `quotientPreimageExcessOn_add`; no energy identity is
assumed here. -/
theorem axisDefectFamily_quotientExcess_add
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F}) :
    quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF))
      (⋃ j, axisDefectSupportQuotient (e j).1) =
        ∑ d : {d // d ∈ F},
          quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
            (axisRotatedConfig i d.1.configuration) (axisDefectSupportQuotient d.1) := by
  classical
  let Q := axisFiniteTransverseQuotient n Θ₁ Θ₂ i
  let D : Fin F.card → Set (TransverseQuotientSites Q) :=
    fun j => axisDefectSupportQuotient (e j).1
  let I : Fin F.card → Cube → Bool := fun j => axisRotatedConfig i (e j).1.configuration
  have hsepQ : QuotientPairwiseSeparatedSupports Q D := by
    intro j k hjk x hx y hy hadj
    let castAxis : TransverseQuotientSites Q → AxisSquareTorus n Θ₁ Θ₂ i :=
      cast (axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i).symm
    have hne : (e j).1 ≠ (e k).1 := by
      intro heq
      exact hjk (e.injective (Subtype.ext heq))
    have hx' : castAxis x ∈ (e j).1.support := by
      change castAxis x ∈ (e j).1.support at hx
      exact hx
    have hy' : castAxis y ∈ (e k).1.support := by
      change castAxis y ∈ (e k).1.support at hy
      exact hy
    have hrel : castAxis x = castAxis y ∨ AxisQuotientSqStarAdj i (castAxis x) (castAxis y) := by
      rcases hadj with heq | hadj
      · exact Or.inl (congrArg castAxis heq)
      · rcases hadj with ⟨a, b, ha, hb, hab⟩
        have hcastX : castAxis x = x := by
          cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
          rfl
        have hcastY : castAxis y = y := by
          cases axisSquareTorus_eq_transverseQuotientSites n Θ₁ Θ₂ i
          rfl
        exact Or.inr ⟨a, b, by rw [hcastX]; exact ha,
          by rw [hcastY]; exact hb, hab⟩
    exact hF (e j).1 (e j).2 (e k).1 (e k).2 hne _ hx' _ hy' hrel
  have hsupport (j : Fin F.card) :
      PlaneDiffSupport (I j) (axisQuotientHeight d₀.1) = quotientSupportLift Q (D j) := by
    rw [show I j = axisRotatedConfig i (e j).1.configuration by rfl,
      ← axisQuotientHeight_eq_of_sameTetrisImage (e j).1 d₀.1]
    exact axisRotatedConfig_support_eq (e j).1
  have hadd := quotientPreimageExcessOn_add Q (axisQuotientPeriodicHeight d₀.1)
    D I hsepQ hsupport
  have hcombine : axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
      combineQuotientPatches Q (axisQuotientPeriodicHeight d₀.1) D I :=
    combineAxisDefectFamily_rotated_eq_combineQuotientPatches F hF e d₀
  have hindex : (∑ j : Fin F.card,
      quotientPreimageExcessOn Q (I j) (D j)) =
        ∑ d : {d // d ∈ F},
          quotientPreimageExcessOn Q (axisRotatedConfig i d.1.configuration)
            (axisDefectSupportQuotient d.1) := by
    exact Fintype.sum_equiv e _ _ (by intro j; rfl)
  rw [hcombine]
  simpa [Q, D, I] using hadd.trans hindex

/-- The quotient-energy identity for the actual combination of a finite axis-defect family.
This is the one combined-configuration identity needed from the finite-index quotient energy
bridge; it is kept explicit until the general quotient-energy result lands. -/
def AxisDefectFamilyCombinedQuotientEnergyIdentity
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) : Prop :=
  (quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
      (axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF))
      (⋃ j, axisDefectSupportQuotient (e j).1) : ℝ) =
    (TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) : ℝ) -
      TiltedIsing.isingEnergy n φ

/-- The family-level quotient patch identity discharges the quotient-excess factorization for
the energy drops of the actual axis defects. The only quotient-to-Ising input is the explicit
combined-configuration identity `hCombined`; the patch combination and the additive quotient
excess are proved here (Definition 3.13 [`def:two-step-history`]). -/
theorem axisDefectFamily_stageFactorization_of_combinedQuotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
    (hF : AxisDefectFamilySeparated F)
    (e : Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F})
    (hIdentity : ∀ d : {d // d ∈ F}, AxisDefectQuotientEnergyIdentity d.1)
    (hCombined : AxisDefectFamilyCombinedQuotientEnergyIdentity F hF e) :
    (∑ d : {d // d ∈ F}, (axisTorusDefectExcess d.1 : ℝ)) =
      (TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) : ℝ) -
        TiltedIsing.isingEnergy n φ := by
  have hadd := axisDefectFamily_quotientExcess_add F hF e d₀
  have haddReal := congrArg (fun x : ℕ => (x : ℝ)) hadd
  calc
    _ = ∑ d : {d // d ∈ F}, (axisDefectQuotientExcess d.1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hIdentity d
    _ = (quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
        (axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF))
        (⋃ j, axisDefectSupportQuotient (e j).1) : ℝ) := by
      simpa only [Nat.cast_sum, axisDefectQuotientExcess] using haddReal.symm
    _ = _ := hCombined

/-- Outer and inner combined-configuration energy identities discharge the two family
factorizations in the component sum. The enumerations and base members are only finite carriers
for the quotient additivity proof; they do not change the unordered source defect families. -/
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_familyQuotientEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (e₀ : Fin h.outerDefects.card ≃ {d // d ∈ h.outerDefects})
    (d₀ : {d // d ∈ h.outerDefects})
    (hOuterIdentity : ∀ d : {d // d ∈ h.outerDefects},
      AxisDefectQuotientEnergyIdentity d.1)
    (hOuterCombined : AxisDefectFamilyCombinedQuotientEnergyIdentity
      h.outerDefects h.outerSeparated e₀)
    (e₁ : Fin h.innerDefects.card ≃ {d // d ∈ h.innerDefects})
    (d₁ : {d // d ∈ h.innerDefects})
    (hInnerIdentity : ∀ d : {d // d ∈ h.innerDefects},
      AxisDefectQuotientEnergyIdentity d.1)
    (hInnerCombined : AxisDefectFamilyCombinedQuotientEnergyIdentity
      h.innerDefects h.innerSeparated e₁) :
    (∑ C : (Interface.historyOverlapGraph h).ConnectedComponent,
      sosComponentTotalExcess h C) = h.excess := by
  have hOuterFactorization :
      (∑ a : Interface.HistoryOuterDefect h,
        (axisDefectQuotientExcess a.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1 := by
    have hstage := axisDefectFamily_stageFactorization_of_combinedQuotientEnergy
      h.outerDefects h.outerSeparated e₀ d₀ hOuterIdentity hOuterCombined
    rw [← h.intermediateIsPatch] at hstage
    calc
      _ = ∑ a : Interface.HistoryOuterDefect h,
          (axisTorusDefectExcess a.1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact (hOuterIdentity a).symm
      _ = _ := by simpa only [Interface.HistoryOuterDefect] using hstage
  have hInnerFactorization :
      (∑ g : Interface.HistoryInnerDefect h,
        (axisDefectQuotientExcess g.1 : ℝ)) =
        (TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n h.intermediate := by
    have hstage := axisDefectFamily_stageFactorization_of_combinedQuotientEnergy
      h.innerDefects h.innerSeparated e₁ d₁ hInnerIdentity hInnerCombined
    rw [← h.finalIsPatch] at hstage
    calc
      _ = ∑ g : Interface.HistoryInnerDefect h,
          (axisTorusDefectExcess g.1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro g hg
        exact (hInnerIdentity g).symm
      _ = _ := by simpa only [Interface.HistoryInnerDefect] using hstage
  exact sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_quotientEnergy
    h hOuterIdentity hInnerIdentity hOuterFactorization hInnerFactorization

/-!
## Statements

### Conditional axis support-energy transfer

```lean
theorem axisTorusDefectExcess_ge_two_support_of_quotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {i: Fin 3} {φ : Cube → Bool}
 (d: AxisTorusDefect n Θ₁ Θ₂ i φ)
 (henergy: AxisDefectQuotientEnergyIdentity d):
 2 * (d.support.ncard: ℝ) ≤ (axisTorusDefectExcess d: ℝ)
```

* The finite-index axis defect and its support are `d`.
* The explicit generic axis-to-quotient energy identity is `henergy`.
* The conclusion is the support lower bound from `axisTorusDefect_quotientSupportEnergy`.

### Component member sum

```lean
theorem sosComponentTotalExcess_eq_sum_componentMembers {n Θ₁ Θ₂ : ℕ+}
 {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent):
 (∑ d: Interface.HistoryDefect h,
 if d ∈ C.supp then sosHistoryMemberExcess h d else 0) =
 sosComponentTotalExcess h C
```

* `h` is the actual two-step history, and `C` is one connected component of its overlap graph.
* The filtered member sum contains exactly the outer and inner defects supported by `C`.
* The conclusion identifies that sum with the component total.

### Component excess additivity

```lean
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_quotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (hOuterIdentity: ∀ a: Interface.HistoryOuterDefect h,
 AxisDefectQuotientEnergyIdentity a.1)
 (hInnerIdentity: ∀ g: Interface.HistoryInnerDefect h,
 AxisDefectQuotientEnergyIdentity g.1)
 (hOuterFactorization:
 (∑ a: Interface.HistoryOuterDefect h,
 (axisDefectQuotientExcess a.1 : ℝ)) =
 (TiltedIsing.isingEnergy n h.intermediate: ℝ) -
 TiltedIsing.isingEnergy n φ.1)
 (hInnerFactorization:
 (∑ g: Interface.HistoryInnerDefect h,
 (axisDefectQuotientExcess g.1 : ℝ)) =
 (TiltedIsing.isingEnergy n h.finalSurface: ℝ) -
 TiltedIsing.isingEnergy n h.intermediate):
 (∑ C: (Interface.historyOverlapGraph h).ConnectedComponent,
 sosComponentTotalExcess h C) = h.excess
```

* The canonical two-step history is `h`, with actual outer and inner families.
* The per-defect quotient-energy identity is supplied by `hOuterIdentity` and
 `hInnerIdentity`.
* The family-level quotient patch identities are `hOuterFactorization` and
 `hInnerFactorization`.
* The conclusion sums the component allocations over the actual connected components and
 identifies the result with `twoStepHistory.excess`.

### Finite-family patch bridge and conditional stage factorization

```lean
theorem combineAxisDefectFamily_rotated_eq_combineQuotientPatches
 {n Θ₁ Θ₂ : ℕ+} {i: Fin 3} {φ : Cube → Bool}
 (F: Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
 (hF: AxisDefectFamilySeparated F)
 (e: Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F}):
 axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF) =
 combineQuotientPatches (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
 (axisQuotientPeriodicHeight d₀.1)
 (fun j => axisDefectSupportQuotient (e j).1)
 (fun j => axisRotatedConfig i (e j).1.configuration)
```

* `F` is the actual finite, unordered one-step defect family; `hF` is its source separation.
* `e` enumerates each family member once; `d₀` supplies the shared reference height.
* The conclusion identifies the rotation of the source family combination with the generic
 finite-index quotient patch combination on the exact transported supports.

```lean
theorem axisDefectFamily_quotientExcess_add
 {n Θ₁ Θ₂ : ℕ+} {i: Fin 3} {φ : Cube → Bool}
 (F: Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
 (hF: AxisDefectFamilySeparated F)
 (e: Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F}):
 quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
 (axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF))
 (⋃ j, axisDefectSupportQuotient (e j).1) =
 ∑ d: {d // d ∈ F},
 quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
 (axisRotatedConfig i d.1.configuration) (axisDefectSupportQuotient d.1)
```

* `F`, `hF`, `e`, and `d₀` are the same finite-family carrier data as above.
* The conclusion is quotient preimage-excess additivity for the rotated patches, with one term
 per actual defect.

```lean
theorem axisDefectFamily_stageFactorization_of_combinedQuotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {i: Fin 3} {φ : Cube → Bool}
 (F: Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
 (hF: AxisDefectFamilySeparated F)
 (e: Fin F.card ≃ {d // d ∈ F}) (d₀ : {d // d ∈ F})
 (hIdentity: ∀ d: {d // d ∈ F}, AxisDefectQuotientEnergyIdentity d.1)
 (hCombined: AxisDefectFamilyCombinedQuotientEnergyIdentity F hF e):
 (∑ d: {d // d ∈ F}, (axisTorusDefectExcess d.1 : ℝ)) =
 (TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF): ℝ) -
 TiltedIsing.isingEnergy n φ
```

* `hIdentity` is the exact isolated-defect quotient-energy identity for each source defect.
* `hCombined` is the exact combined-configuration quotient-to-Ising identity, taken as an explicit hypothesis.
* The conclusion discharges the family quotient-excess factorization by the proved quotient
 patch bridge and the proved `quotientPreimageExcessOn_add` theorem.

### Explicit combined quotient-energy input

```lean
def AxisDefectFamilyCombinedQuotientEnergyIdentity
 {n Θ₁ Θ₂ : ℕ+} {i: Fin 3} {φ : Cube → Bool}
 (F: Finset (AxisTorusDefect n Θ₁ Θ₂ i φ))
 (hF: AxisDefectFamilySeparated F)
 (e: Fin F.card ≃ {d // d ∈ F}): Prop :=
 (quotientPreimageExcessOn (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)
 (axisRotatedConfig i (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF))
 (⋃ j, axisDefectSupportQuotient (e j).1): ℝ) =
 (TiltedIsing.isingEnergy n (combineAxisDefectFamily n Θ₁ Θ₂ i φ F hF): ℝ) -
 TiltedIsing.isingEnergy n φ
```

* The unordered separated family and its source combination are `F` and `hF`.
* The finite quotient patches are enumerated by `e` and use the transported axis supports.
* The equality is the combined-configuration quotient-to-Ising identity kept as an explicit
 input; it is not asserted as proved here.

### Component stage-factorization wrapper

```lean
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_familyQuotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (e₀ : Fin h.outerDefects.card ≃ {d // d ∈ h.outerDefects})
 (d₀ : {d // d ∈ h.outerDefects})
 (hOuterIdentity: ∀ d: {d // d ∈ h.outerDefects},
 AxisDefectQuotientEnergyIdentity d.1)
 (hOuterCombined: AxisDefectFamilyCombinedQuotientEnergyIdentity
 h.outerDefects h.outerSeparated e₀)
 (e₁ : Fin h.innerDefects.card ≃ {d // d ∈ h.innerDefects})
 (d₁ : {d // d ∈ h.innerDefects})
 (hInnerIdentity: ∀ d: {d // d ∈ h.innerDefects},
 AxisDefectQuotientEnergyIdentity d.1)
 (hInnerCombined: AxisDefectFamilyCombinedQuotientEnergyIdentity
 h.innerDefects h.innerSeparated e₁):
 (∑ C: (Interface.historyOverlapGraph h).ConnectedComponent,
 sosComponentTotalExcess h C) = h.excess
```

* `h` supplies the actual unordered outer and inner history families.
* `e₀`, `e₁` enumerate the respective families once; `d₀`, `d₁` choose their reference
 height representatives.
* `hOuterIdentity`, `hInnerIdentity` are the per-defect quotient-energy inputs.
* `hOuterCombined`, `hInnerCombined` are the two combined-stage quotient-energy inputs.
* The conclusion sums excess over the actual overlap-graph components and equals the
 two-step excess. This wrapper discharges the family quotient-excess factorizations from those
 exact inputs.

```lean
theorem sosComponentTotalExcess_sum_eq_twoStepHistory_excess_of_familyQuotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (e₀ : Fin h.outerDefects.card ≃ {d // d ∈ h.outerDefects})
 (d₀ : {d // d ∈ h.outerDefects})
 (hOuterIdentity: ∀ d: {d // d ∈ h.outerDefects},
 AxisDefectQuotientEnergyIdentity d.1)
 (hOuterCombined: AxisDefectFamilyCombinedQuotientEnergyIdentity
 h.outerDefects h.outerSeparated e₀)
 (e₁ : Fin h.innerDefects.card ≃ {d // d ∈ h.innerDefects})
 (d₁ : {d // d ∈ h.innerDefects})
 (hInnerIdentity: ∀ d: {d // d ∈ h.innerDefects},
 AxisDefectQuotientEnergyIdentity d.1)
 (hInnerCombined: AxisDefectFamilyCombinedQuotientEnergyIdentity
 h.innerDefects h.innerSeparated e₁):
 (∑ C: (Interface.historyOverlapGraph h).ConnectedComponent,
 sosComponentTotalExcess h C) = h.excess
```

* `h` supplies the unordered outer and inner stage families; `e₀` and `e₁` enumerate them.
* `d₀` and `d₁` are base family members for the corresponding quotient reference heights.
* The two `...Identity` inputs are the per-defect quotient energy identities; the two
 `...Combined` inputs are the combined-stage identities for outer and inner patches.
* The conclusion sums the canonical overlap-graph component allocations and equals the
 two-step history excess. This is conditional until the generic quotient-energy identity is
 available, and does not state the source node unconditionally.

### Conditional component cover count and multiplicity

```lean
theorem sosStackCover_coverCountMultiplicity_of_componentIncidence_and_quotientEnergy
 {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
 {hφ : IsMonotoneSurface φ.1}
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (C: (Interface.historyOverlapGraph h).ConnectedComponent)
 {Tile Piece: Type*} [Fintype Tile] [Fintype Piece]
 [DecidableEq Tile] [DecidableEq Piece]
 [DecidableEq (Interface.HistoryOuterDefect h)]
 [DecidableEq (Interface.HistoryInnerDefect h)]
 (A: SosStackCoverIncidence Tile
 (Interface.HistoryOuterDefect h) (Interface.HistoryInnerDefect h) Piece)
 (hOuterIdentity: ∀ a: Interface.HistoryOuterDefect h,
 AxisDefectQuotientEnergyIdentity a.1)
 (hInnerIdentity: ∀ g: Interface.HistoryInnerDefect h,
 AxisDefectQuotientEnergyIdentity g.1)
 (hpieces: ∀ d: Interface.HistoryDefect h,
 (Finset.univ.filter fun i: Piece => A.owner i = d).card ≤
 75 * sosStackCoverComponentSupportSize h C d)
 (hout: ∀ t, (Finset.univ.filter fun a =>
 t ∈ A.outerFootprint a).card ≤ 25)
 (hin: ∀ t, (Finset.univ.filter fun g =>
 t ∈ A.innerFootprint g).card ≤ 25):
 (Fintype.card Piece: ℝ) ≤ 75 * sosComponentTotalExcess h C ∧
 ∀ t, (Finset.univ.filter fun i => t ∈ A.piece i).card ≤ 50
```

* The carried history and component are `h` and `C`.
* `A` is a finite two-family incidence once the actual singleton and straight-row pieces have
 been constructed.
* `hOuterIdentity` and `hInnerIdentity` supply the generic axis-to-quotient energy identity.
* `hpieces` is the local 75-per-square estimate for piece occurrences; it remains to derive this
 from the actual dot/row construction.
* `hout` and `hin` are the 25-footprint overlap estimates for the two actual defect families.
* The conclusion is the component-excess count and multiplicity at most 50.

The family patch combination and quotient-excess additivity helpers are proved here. Their
per-defect quotient-energy premises are discharged by the axis-to-Ising bridge in
`AxisQuotientBridge.lean`; the unconditional source cover statement and history-determined
singleton/straight-row incidence are assembled in `StackCoverIncidence.lean` and
`StackCoverTheorem.lean`.
-/

end

end TiltedIsing.Impl.Sos

end

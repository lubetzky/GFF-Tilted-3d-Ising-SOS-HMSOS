-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ActualLayerFamilyEquiv
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosGas

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

private theorem hmsos_antitoneIn1_gas (σ : Cube → Bool)
    (hσ : IsHMSOSSurface σ) : AntitoneIn 1 σ := by
  intro c
  have hh := hσ.2 c.1 c.2.1
  change σ (c.1, c.2.1 + 1, c.2.2) ≤ σ c
  rw [hσ.1 (c.1, c.2.1 + 1) c.2.2,
    hσ.1 (c.1, c.2.1) c.2.2]
  by_cases hz : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1 + 1)
  · have hz' : c.2.2 < TiltedIsing.columnHeight σ (c.1, c.2.1) := lt_of_lt_of_le hz hh
    simp [stepCube, setCubeCoord, cubeCoord, hz, hz']
  · simp [stepCube, setCubeCoord, cubeCoord, hz]

/-- Canonical outer reference height for an actual source layer, including the empty defect
family case (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def sosOuterLayerQuotientHeight {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) :=
  axisConfigQuotientPeriodicHeight 0 (Classical.choose φ.2) φ.1
    (Classical.choose_spec φ.2)

/-- The canonical outer height has the source surface as its rotated reference graph. -/
theorem sosOuterLayerQuotientHeight_reference {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    axisRotatedConfig 0 φ.1 = sosSpin (sosOuterLayerQuotientHeight φ).1 := by
  simpa [sosOuterLayerQuotientHeight, axisConfigQuotientPeriodicHeight] using
    axisRotatedConfig_eq_sosSpin_axisConfigHeight 0 (Classical.choose φ.2) φ.1
      (Classical.choose_spec φ.2) hφ.1

theorem sosOuterLayerQuotientHeight_defect {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} (hφ : IsMonotoneSurface φ.1)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) :
    axisQuotientHeight d = (sosOuterLayerQuotientHeight φ).1 := by
  have hfix : tetris 0 φ.1 = φ.1 :=
    axisConfigTetris_eq_self_of_antitone 0 (Classical.choose φ.2) φ.1
      (Classical.choose_spec φ.2) hφ.1
  exact axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d
    (Classical.choose φ.2) (Classical.choose_spec φ.2) hfix

/-- Canonical quotient reference height for an actual inner layer. -/
noncomputable def sosInnerLayerQuotientHeight {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) :
    QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) :=
  axisConfigQuotientPeriodicHeight 1 (Classical.choose O.intermediatePeriodic)
    O.intermediate (Classical.choose_spec O.intermediatePeriodic)

theorem sosInnerLayerQuotientHeight_reference {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) :
    axisRotatedConfig 1 O.intermediate = sosSpin (sosInnerLayerQuotientHeight O).1 := by
  have hanti : AntitoneIn 1 O.intermediate :=
    hmsos_antitoneIn1_gas O.intermediate O.intermediateHmsos
  simpa [sosInnerLayerQuotientHeight, axisConfigQuotientPeriodicHeight] using
    axisRotatedConfig_eq_sosSpin_axisConfigHeight 1
      (Classical.choose O.intermediatePeriodic) O.intermediate
      (Classical.choose_spec O.intermediatePeriodic) hanti

theorem sosInnerLayerQuotientHeight_defect {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 O.intermediate) :
    axisQuotientHeight d = (sosInnerLayerQuotientHeight O).1 := by
  have hanti : AntitoneIn 1 O.intermediate :=
    hmsos_antitoneIn1_gas O.intermediate O.intermediateHmsos
  have hfix : tetris 1 O.intermediate = O.intermediate :=
    axisConfigTetris_eq_self_of_antitone 1 (Classical.choose O.intermediatePeriodic)
      O.intermediate (Classical.choose_spec O.intermediatePeriodic) hanti
  exact axisQuotientHeight_eq_axisConfigHeight_of_sameTetrisImage d
    (Classical.choose O.intermediatePeriodic)
    (Classical.choose_spec O.intermediatePeriodic) hfix

/-- The actual outer family, with its source nonempty and transverse monotonicity witnesses, is
equivalent to the compatible family of quotient one-step preimages on the canonical outer
reference height. -/
noncomputable def sosOuterLayerQuotientFamilyEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    {F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 0 φ.1) //
      sosActualAxisFamilySeparated F} ≃
    {F : Finset (SosAxisQuotientDefectCode 0 (sosOuterLayerQuotientHeight φ)) //
      sosQuotientAxisFamilySeparated F} :=
  sosAxisDefectFamilyEquiv (Or.inl rfl) (sosOuterLayerQuotientHeight φ)
    (sosOuterLayerQuotientHeight_reference φ hφ) (sosOuterLayerQuotientHeight_defect hφ)

/-- The actual inner family is equivalent to the compatible family of quotient one-step
preimages on the canonical inner reference height. -/
noncomputable def sosInnerLayerQuotientFamilyEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    {F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 1 O.intermediate) //
      sosActualAxisFamilySeparated F} ≃
    {F : Finset (SosAxisQuotientDefectCode 1 (sosInnerLayerQuotientHeight O)) //
      sosQuotientAxisFamilySeparated F} :=
  sosAxisDefectFamilyEquiv (Or.inr rfl) (sosInnerLayerQuotientHeight O)
    (sosInnerLayerQuotientHeight_reference O) (sosInnerLayerQuotientHeight_defect O)

theorem sosOuterLayerQuotientFamilyEquiv_member_support {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (a : SosActualAxisDefectMember n Θ₁ Θ₂ 0 φ.1) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosOuterLayerQuotientHeight φ)
        ((sosAxisQuotientDefectEquiv (Or.inl rfl) (sosOuterLayerQuotientHeight φ)
          (sosOuterLayerQuotientHeight_reference φ hφ)
          (sosOuterLayerQuotientHeight_defect hφ)) a).state =
      axisDefectSupportQuotient a.1 := by
  exact sosAxisQuotientDefectEquiv_support (Or.inl rfl)
    (sosOuterLayerQuotientHeight φ) (sosOuterLayerQuotientHeight_reference φ hφ)
    (sosOuterLayerQuotientHeight_defect hφ) a

theorem sosInnerLayerQuotientFamilyEquiv_member_support {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (a : SosActualAxisDefectMember n Θ₁ Θ₂ 1 O.intermediate) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1)
        (sosInnerLayerQuotientHeight O)
        ((sosAxisQuotientDefectEquiv (Or.inr rfl) (sosInnerLayerQuotientHeight O)
          (sosInnerLayerQuotientHeight_reference O)
          (sosInnerLayerQuotientHeight_defect O)) a).state =
      axisDefectSupportQuotient a.1 := by
  exact sosAxisQuotientDefectEquiv_support (Or.inr rfl)
    (sosInnerLayerQuotientHeight O) (sosInnerLayerQuotientHeight_reference O)
    (sosInnerLayerQuotientHeight_defect O) a

/-- The one-defect family map preserves the exact quotient configuration and support. -/
theorem sosAxisDefectFamilyEquiv_member_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ i φ, axisQuotientHeight d = h.1)
    (a : SosActualAxisDefectMember n Θ₁ Θ₂ i φ) :
    quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
        ((sosAxisQuotientDefectEquiv hi h href hheight) a).state =
      axisDefectSupportQuotient a.1 := by
  exact sosAxisQuotientDefectEquiv_support hi h href hheight a

/-- The one-defect family map preserves the actual Boltzmann weight whenever the source energy
identity is supplied (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosAxisDefectFamilyEquiv_member_weight
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (hi : i = 0 ∨ i = 1)
    (h : QuotientPeriodicHeight (axisFiniteTransverseQuotient n Θ₁ Θ₂ i))
    (href : axisRotatedConfig i φ = sosSpin h.1)
    (hheight : ∀ d : AxisTorusDefect n Θ₁ Θ₂ i φ, axisQuotientHeight d = h.1)
    (a : SosActualAxisDefectMember n Θ₁ Θ₂ i φ) (t : ℝ)
    (henergy : AxisDefectQuotientEnergyIdentity a.1) :
    ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ))) =
      ENNReal.ofReal (quotientFiberBoltzmannWeight t
        (axisFiniteTransverseQuotient n Θ₁ Θ₂ i) h
        ((sosAxisQuotientDefectEquiv hi h href hheight) a).state) := by
  have hEq : axisQuotientPeriodicHeight a.1 = h := by
    apply Subtype.ext
    exact hheight a.1
  have hstate :
      ((sosAxisQuotientDefectEquiv hi h href hheight) a).state =
        cast (congrArg (QuotientOneStepFiber (axisFiniteTransverseQuotient n Θ₁ Θ₂ i)) hEq)
          (axisDefectQuotientPreimage a.1) := by
    cases hEq
    apply Subtype.ext
    rfl
  rw [hstate]
  cases hEq
  exact axisDefectQuotientBoltzmannWeight_eq a.1 t henergy

/-- The outer history-layer window test is exactly the support-footprint test on its quotient
family (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosOuterLayerAllowed_iff_quotientFamilyFootprints
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (O : SosOuterHistoryLayer φ hφ)
    (I : SosInnerHistoryLayer O)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)))) :
    sosOuterHistoryLayerAllowed φ hφ O W ↔
      ∀ c ∈ (sosOuterLayerQuotientFamilyEquiv O I
        ⟨sosOuterLayerGoodDefects O I, sosOuterLayerGoodDefects_separated O I⟩).1,
        sosOuterQuotientSupportFootprintWindowImage φ hφ
          (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
            (sosOuterLayerQuotientHeight φ) c.state) ⊆ W := by
  classical
  constructor
  · intro hallowed c hc
    rcases Finset.mem_map.mp hc with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨d, hd, hda⟩
    have hd' : d.1 ∈ O.outerDefects := d.2
    have hsrc := hallowed ⟨d.1, hd'⟩
    have hsupport := sosOuterLayerQuotientFamilyEquiv_member_support O I a
    have hraw : a.1 = d.1 := by
      have hval := congrArg Subtype.val hda
      simpa [sosActualAxisGoodFinset] using hval.symm
    rw [hraw] at hsupport
    change sosOuterQuotientSupportFootprintWindowImage φ hφ
      (quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
        (sosOuterLayerQuotientHeight φ)
        ((sosAxisQuotientDefectEquiv (Or.inl rfl) (sosOuterLayerQuotientHeight φ)
          (sosOuterLayerQuotientHeight_reference φ hφ)
          (sosOuterLayerQuotientHeight_defect hφ)) a).state) ⊆ W
    rw [hsupport]
    exact (sosOuterDefectFootprint_window_iff_quotientSupport φ hφ d.1 W).mp hsrc
  · intro hallowed d
    let a : SosActualAxisDefectMember n Θ₁ Θ₂ 0 φ.1 :=
      ⟨d.1, O.outerSupportsNonempty d.1 d.2, sosOuterLayer_defectAntitone O I d.1 d.2⟩
    have ha : a ∈ sosOuterLayerGoodDefects O I := by
      apply Finset.mem_image.mpr
      refine ⟨⟨d.1, d.2⟩, by simp, ?_⟩
      apply Subtype.ext
      rfl
    let c := (sosAxisQuotientDefectEquiv (Or.inl rfl)
      (sosOuterLayerQuotientHeight φ) (sosOuterLayerQuotientHeight_reference φ hφ)
      (sosOuterLayerQuotientHeight_defect hφ)) a
    have hc : c ∈ (sosOuterLayerQuotientFamilyEquiv O I
        ⟨sosOuterLayerGoodDefects O I, sosOuterLayerGoodDefects_separated O I⟩).1 := by
      exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
    have hquot := hallowed c hc
    have hsupport := sosOuterLayerQuotientFamilyEquiv_member_support O I a
    have hsource : axisDefectSupportQuotient d.1 =
        quotientFiberDefectSupport (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0)
          (sosOuterLayerQuotientHeight φ) c.state := by
      simpa [c] using hsupport.symm
    rw [← hsource] at hquot
    exact (sosOuterDefectFootprint_window_iff_quotientSupport φ hφ d.1 W).mpr hquot

/-- The product of isolated outer-defect Boltzmann weights is unchanged by the actual-to-
quotient family equivalence (Definition 3.13 [`def:two-step-history`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosOuterLayerQuotientFamily_productWeight {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (F : {F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 0 φ.1) //
      sosActualAxisFamilySeparated F}) (t : ℝ) :
    (∏ a ∈ F.1, ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ)))) =
      ∏ c ∈ (sosOuterLayerQuotientFamilyEquiv O I F).1,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) (sosOuterLayerQuotientHeight φ)
          c.state) := by
  classical
  let e := sosAxisQuotientDefectEquiv (Or.inl rfl) (sosOuterLayerQuotientHeight φ)
    (sosOuterLayerQuotientHeight_reference φ hφ) (sosOuterLayerQuotientHeight_defect hφ)
  calc
    _ = ∏ a ∈ F.1, ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) (sosOuterLayerQuotientHeight φ)
          (e a).state) := by
      apply Finset.prod_congr rfl
      intro a ha
      have hweight := sosAxisDefectFamilyEquiv_member_weight (Or.inl rfl)
        (sosOuterLayerQuotientHeight φ) (sosOuterLayerQuotientHeight_reference φ hφ)
        (sosOuterLayerQuotientHeight_defect hφ) a t
        (axisDefectQuotientEnergyIdentity_axisZero a.1)
      simpa [e] using hweight
    _ = _ := by
      change _ = ∏ c ∈ F.1.map e.toEmbedding,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 0) (sosOuterLayerQuotientHeight φ)
          c.state)
      rw [Finset.prod_map]
      rfl

/-- The product of isolated inner-defect weights is unchanged by the actual-to-quotient family
equivalence (Definition 3.13 [`def:two-step-history`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosInnerLayerQuotientFamily_productWeight {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O)
    (F : {F : Finset (SosActualAxisDefectMember n Θ₁ Θ₂ 1 O.intermediate) //
      sosActualAxisFamilySeparated F}) (t : ℝ) :
    (∏ a ∈ F.1, ENNReal.ofReal (Real.exp (-t * (axisTorusDefectExcess a.1 : ℝ)))) =
      ∏ c ∈ (sosInnerLayerQuotientFamilyEquiv O I F).1,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) (sosInnerLayerQuotientHeight O)
          c.state) := by
  classical
  let e := sosAxisQuotientDefectEquiv (Or.inr rfl) (sosInnerLayerQuotientHeight O)
    (sosInnerLayerQuotientHeight_reference O) (sosInnerLayerQuotientHeight_defect O)
  calc
    _ = ∏ a ∈ F.1, ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) (sosInnerLayerQuotientHeight O)
          (e a).state) := by
      apply Finset.prod_congr rfl
      intro a ha
      have hweight := sosAxisDefectFamilyEquiv_member_weight (Or.inr rfl)
        (sosInnerLayerQuotientHeight O) (sosInnerLayerQuotientHeight_reference O)
        (sosInnerLayerQuotientHeight_defect O) a t
        (axisDefectQuotientEnergyIdentity_axisOne a.1)
      simpa [e] using hweight
    _ = _ := by
      change _ = ∏ c ∈ F.1.map e.toEmbedding,
        ENNReal.ofReal (quotientFiberBoltzmannWeight t
          (axisFiniteTransverseQuotient n Θ₁ Θ₂ 1) (sosInnerLayerQuotientHeight O)
          c.state)
      rw [Finset.prod_map]
      rfl

end TiltedIsing.Impl.Sos

end

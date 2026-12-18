-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OuterReferenceFaceCorrespondence
public import TiltedIsing.Impl.Sos.TwoStepHistoryAdmissibility

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical

/-- The outer data of a source two-step history, separated from its inner family
(Definition 3.13 [`def:two-step-history`]). -/
structure SosOuterHistoryLayer {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) where
  outerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1)
  outerSupportsNonempty : ∀ d ∈ outerDefects, d.support.Nonempty
  outerSeparated : AxisDefectFamilySeparated outerDefects
  intermediate : Cube → Bool
  intermediatePeriodic : ∃ M : ℕ,
    intermediate ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  intermediateHmsos : IsHMSOSSurface intermediate
  intermediateIsPatch : intermediate =
    combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 outerDefects outerSeparated
  outerTetris : tetris 0 intermediate = φ.1

/-- The inner data over a fixed outer layer, retaining the actual intermediate reference and
the individual inner defects (Definition 3.13 [`def:two-step-history`]). -/
structure SosInnerHistoryLayer {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) where
  innerDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 O.intermediate)
  innerSupportsNonempty : ∀ d ∈ innerDefects, d.support.Nonempty
  innerSeparated : AxisDefectFamilySeparated innerDefects
  finalSurface : Cube → Bool
  finalPeriodic : ∃ M : ℕ,
    finalSurface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  finalSos : IsSosInputSurface finalSurface
  finalIsPatch : finalSurface =
    combineAxisDefectFamily n Θ₁ Θ₂ 1 O.intermediate innerDefects innerSeparated
  innerTetris : tetris 1 finalSurface = O.intermediate

/-- Assemble the source history from its retained outer and inner defect layers. -/
def sosTwoStepHistoryAssemble {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  ⟨O.outerDefects, O.outerSupportsNonempty, O.outerSeparated,
    O.intermediate, O.intermediatePeriodic, O.intermediateHmsos,
    O.intermediateIsPatch, O.outerTetris,
    I.innerDefects, I.innerSupportsNonempty, I.innerSeparated,
    I.finalSurface, I.finalPeriodic, I.finalSos, I.finalIsPatch,
    I.innerTetris⟩

/-- Reindex the source's two-step histories by their actual outer defect layer and then their
actual inner defect layer. This is only a repackaging of the source carrier; neither layer is
replaced by a surface-only label. -/
noncomputable def sosTwoStepHistoryLayerEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃
      Σ O : SosOuterHistoryLayer φ hφ, SosInnerHistoryLayer O where
  toFun h :=
    ⟨⟨h.outerDefects, h.outerSupportsNonempty, h.outerSeparated,
      h.intermediate, h.intermediatePeriodic, h.intermediateHmsos,
      h.intermediateIsPatch, h.outerTetris⟩,
      ⟨h.innerDefects, h.innerSupportsNonempty, h.innerSeparated,
        h.finalSurface, h.finalPeriodic, h.finalSos, h.finalIsPatch,
        h.innerTetris⟩⟩
  invFun p := sosTwoStepHistoryAssemble p.1 p.2
  left_inv h := by cases h; rfl
  right_inv p := by
    rcases p with ⟨O, I⟩
    cases O
    cases I
    rfl

/-- The source outer footprint written directly from one member of the outer defect family. -/
def sosBudgetOuterFootprint {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) : Set OrientedReferenceFace :=
  axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0 d.support))

/-- The source outer footprint transported to the dot-and-arrow quotient by the proved
physical-face correspondence (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
def sosBudgetOuterFootprintWindowImage {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) :
    Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))) := by
  classical
  exact (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm ''
    sosOuterPhysicalFootprintOrbits (sosBudgetOuterFootprint φ d) (by
      intro q hq
      exact hq.1)

/-- Outer restriction in a source quotient window, expressed on each retained defect. -/
def sosOuterHistoryLayerAllowed {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (O : SosOuterHistoryLayer φ hφ)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)))) : Prop :=
  ∀ d : {d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1 // d ∈ O.outerDefects},
    sosBudgetOuterFootprintWindowImage φ hφ d.1 ⊆ W

/-- Inner restriction in the intermediate replacement window, expressed on the actual carried
footprints (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
def sosInnerHistoryLayerAllowed {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))))
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) : Prop :=
  ∀ d : Interface.HistoryInnerDefect (sosTwoStepHistoryAssemble O I),
    Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        Interface.historyCarriedFootprint
          (sosTwoStepHistoryAssemble O I) d ⊆
      sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W

/-- A source history is restricted precisely when its outer footprints lie in `W` and every
inner carried footprint lies in the corresponding replacement window
(Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
def sosRestrictedHistoryAllowed {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))))
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : Prop :=
  (∀ d : Interface.HistoryOuterDefect h,
      sosBudgetOuterFootprintWindowImage φ hφ d.1 ⊆ W) ∧
  (∀ d : Interface.HistoryInnerDefect h,
      Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          Interface.historyCarriedFootprint h d ⊆
        sosOuterPhysicalWindow (sosOuterSurfaceReference φ hφ) W)

/-- On the reindexed carrier the restricted-history predicate is exactly the conjunction of the
outer and carried-inner window tests. This is the restriction factor needed before applying the
source's iterated gas estimate. -/
theorem sosRestrictedHistoryAllowed_layers_iff {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ))))
    (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    sosRestrictedHistoryAllowed φ hφ W (sosTwoStepHistoryAssemble O I) ↔
      sosOuterHistoryLayerAllowed φ hφ O W ∧
        sosInnerHistoryLayerAllowed φ hφ W O I := Iff.rfl

/-- The total inverse-temperature weight of a two-step history factors into its outer and inner
excess weights (Definition 3.13 [`def:two-step-history`]; Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). -/
theorem sosTwoStepHistory_weight_factor {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (t : ℝ) (O : SosOuterHistoryLayer φ hφ) (I : SosInnerHistoryLayer O) :
    ENNReal.ofReal (Real.exp (-t * (sosTwoStepHistoryAssemble O I).excess)) =
      ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1))) *
      ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n O.intermediate))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 1
  simp only [sosTwoStepHistoryAssemble, twoStepHistory.excess]
  ring_nf

/-- The restricted sum over actual two-step defect histories is exactly the iterated sum over
their actual outer and inner defect layers. The layer weights use the frozen period-cell energy;
the window tests are the source quotient tests from Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]. -/
theorem sosRestrictedHistorySum_eq_iterated_actualLayers
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (t : ℝ)
    (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
      (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
        (sosOuterSurfaceReference φ hφ)))) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosRestrictedHistoryAllowed φ hφ W h then
        ENNReal.ofReal (Real.exp (-t * h.excess)) else 0) =
    ∑' O : SosOuterHistoryLayer φ hφ,
      if sosOuterHistoryLayerAllowed φ hφ O W then
        ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1))) *
          (∑' I : SosInnerHistoryLayer O,
            if sosInnerHistoryLayerAllowed φ hφ W O I then
              ENNReal.ofReal (Real.exp (-t *
                ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                  TiltedIsing.isingEnergy n O.intermediate))) else 0)
      else 0 := by
  classical
  let e := sosTwoStepHistoryLayerEquiv φ hφ
  calc
    _ = ∑' p : Σ O : SosOuterHistoryLayer φ hφ, SosInnerHistoryLayer O,
        if sosRestrictedHistoryAllowed φ hφ W (e.symm p) then
          ENNReal.ofReal (Real.exp (-t * (e.symm p).excess)) else 0 := by
      exact (e.symm.tsum_eq (fun h => if sosRestrictedHistoryAllowed φ hφ W h then
        ENNReal.ofReal (Real.exp (-t * h.excess)) else 0)).symm
    _ = ∑' O : SosOuterHistoryLayer φ hφ,
        ∑' I : SosInnerHistoryLayer O,
          if sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) then
            ENNReal.ofReal (Real.exp (-t * (e.symm ⟨O, I⟩).excess)) else 0 := by
      exact ENNReal.tsum_sigma' (fun p =>
        if sosRestrictedHistoryAllowed φ hφ W (e.symm p) then
          ENNReal.ofReal (Real.exp (-t * (e.symm p).excess)) else 0)
    _ = _ := by
      apply tsum_congr
      intro O
      by_cases hout : sosOuterHistoryLayerAllowed φ hφ O W
      · rw [if_pos hout]
        let w₁ := ENNReal.ofReal (Real.exp (-t *
          ((TiltedIsing.isingEnergy n O.intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1)))
        have hinner :
            (∑' I : SosInnerHistoryLayer O,
              if sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) then
                ENNReal.ofReal (Real.exp (-t * (e.symm ⟨O, I⟩).excess)) else 0) =
            w₁ * (∑' I : SosInnerHistoryLayer O,
              if sosInnerHistoryLayerAllowed φ hφ W O I then
                ENNReal.ofReal (Real.exp (-t *
                  ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                    TiltedIsing.isingEnergy n O.intermediate))) else 0) := by
          calc
            _ = ∑' I : SosInnerHistoryLayer O,
                w₁ * (if sosInnerHistoryLayerAllowed φ hφ W O I then
                  ENNReal.ofReal (Real.exp (-t *
                    ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                      TiltedIsing.isingEnergy n O.intermediate))) else 0) := by
              apply tsum_congr
              intro I
              have hallowed := sosRestrictedHistoryAllowed_layers_iff φ hφ W O I
              have hallowedE :
                  sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) ↔
                    sosOuterHistoryLayerAllowed φ hφ O W ∧
                      sosInnerHistoryLayerAllowed φ hφ W O I := by
                simpa [e, sosTwoStepHistoryLayerEquiv] using hallowed
              have hallowed' :
                  sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) ↔
                    sosInnerHistoryLayerAllowed φ hφ W O I := by
                rw [hallowedE]
                simp [hout]
              by_cases hin : sosInnerHistoryLayerAllowed φ hφ W O I
              · rw [if_pos (hallowed'.mpr hin), if_pos hin]
                exact sosTwoStepHistory_weight_factor φ hφ t O I
              · rw [if_neg (fun hx => hin (hallowed'.mp hx)), if_neg hin]
                simp [w₁]
            _ = _ := by rw [ENNReal.tsum_mul_left]
        simpa [w₁] using hinner
      · simp only [if_neg hout]
        apply (ENNReal.tsum_eq_zero).2
        intro I
        have hallowed := sosRestrictedHistoryAllowed_layers_iff φ hφ W O I
        have hallowedE :
            sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) ↔
              sosOuterHistoryLayerAllowed φ hφ O W ∧
                sosInnerHistoryLayerAllowed φ hφ W O I := by
          simpa [e, sosTwoStepHistoryLayerEquiv] using hallowed
        have hnot : ¬ sosRestrictedHistoryAllowed φ hφ W (e.symm ⟨O, I⟩) := by
          intro hx
          exact hout (hallowedE.mp hx).1
        simp [hnot]

end TiltedIsing.Impl.Sos

end

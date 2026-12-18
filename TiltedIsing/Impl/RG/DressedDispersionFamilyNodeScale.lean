-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedCurvatureFourier
public import TiltedIsing.Impl.RG.RunningCurvatureNode
public import TiltedIsing.Impl.RG.DressedDispersionSourceFastCovariance

import Mathlib.Tactic

/-!
# Source-selected scale for the full dressed-dispersion family

The node's phrase “for sufficiently small `s₀,b_*`” is represented by an explicit cap built
from the bare Gevrey radius and the moving-chart bound. This cap makes the adapted infrared shell
scale small enough for the curvature comparison while retaining only source data as input
(Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The bare Gevrey radius of the witness (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def dressedSourceBareGevreyRadius (B : DressedSourceWitnessedData) : ℝ :=
  B.witness.gevreyRadius

/-- The amplitude in the bare Gevrey-two bound of the witness (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def dressedSourceBareGevreyAmplitude (B : DressedSourceWitnessedData) : ℝ :=
  B.witness.gevreyAmplitude

/-- The bare Gevrey-two bound at the witness constants (§5.4.1 [`sec:infrared-scales`]). -/
theorem dressedSourceBareGevrey_bound (B : DressedSourceWitnessedData) (n : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun k : ℝ × ℝ => B.chart.D.μ (physicalPlaneToComplex k)) q‖ ≤
      dressedSourceBareGevreyAmplitude B * dressedSourceBareGevreyRadius B ^ n *
        (Nat.factorial n : ℝ) ^ 2 :=
  B.witness.gevrey_bound n q

theorem dressedSourceBareGevreyRadius_pos (B : DressedSourceWitnessedData) :
    0 < dressedSourceBareGevreyRadius B :=
  B.witness.gevreyRadius_pos

theorem dressedSourceBareGevreyAmplitude_pos (B : DressedSourceWitnessedData) :
    0 < dressedSourceBareGevreyAmplitude B :=
  B.witness.gevreyAmplitude_pos

/-- A source bound for the normalized quadratic Taylor jets on the adapted annulus. The annulus
radius follows from the explicit inverse-chart estimate, and the Taylor amplitude and rate are
the bare Gevrey data (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def dressedSourceBareCurvatureAmplitudeBound
    (B : DressedSourceWitnessedData) : ℝ :=
  let Aμ := dressedSourceBareGevreyAmplitude B
  let Rμ := dressedSourceBareGevreyRadius B
  let Q := 2 * max (8 * (dressedSourceChartControl B).matrixBound) 1
  let M := Aμ * Rμ ^ 2 * 4
  M * (Q + 1) ^ 2 + M * (Q + 1) + Aμ + 1

theorem dressedSourceBareCurvatureAmplitudeBound_pos
    (B : DressedSourceWitnessedData) :
    0 < dressedSourceBareCurvatureAmplitudeBound B := by
  have hA := dressedSourceBareGevreyAmplitude_pos B
  have hR := dressedSourceBareGevreyRadius_pos B
  have hM : 0 < dressedSourceBareGevreyAmplitude B *
      dressedSourceBareGevreyRadius B ^ 2 * 4 := by positivity
  unfold dressedSourceBareCurvatureAmplitudeBound
  dsimp
  positivity

/-- The adapted Fourier annulus has a source-only radius because the lower bound on the moving
linear chart is explicit (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.adaptedAnnulusRadius_eq_sourceBound
    (F : DressedDispersionSourceFamilySmall) :
    F.adaptedAnnulusRadius =
      2 * max (8 * (dressedSourceChartControl F.source).matrixBound) 1 := by
  simp [DressedDispersionSourceFamilySmall.adaptedAnnulusRadius,
    dressedSourceAdaptedLinearLowerConstant]
  have hM : 0 < (dressedSourceChartControl F.source).matrixBound :=
    (dressedSourceChartControl F.source).matrixBound_pos
  field_simp
  ring

/-- A source-determined scale below both the moving-chart threshold and a conservative
curvature threshold. The latter uses only the bare Gevrey radius, so it can be chosen before the
parameter family is formed. -/
noncomputable def dressedDispersionFamilyNodeScale (B : DressedSourceWitnessedData) : ℝ :=
  min (dressedSourceFastScale B)
    (min 1 (min
      ((dressedSourceChartControl B).matrixBound /
        (64 * max (dressedSourceBareGevreyRadius B) 1))
      (2048 * (dressedSourceChartControl B).matrixBound /
        dressedSourceBareCurvatureAmplitudeBound B)))

theorem dressedDispersionFamilyNodeScale_pos (B : DressedSourceWitnessedData) :
    0 < dressedDispersionFamilyNodeScale B := by
  have hfast := dressedSourceFastScale_spec B
  have hM := (dressedSourceChartControl B).matrixBound_pos
  have hR : 0 < max (dressedSourceBareGevreyRadius B) 1 := by positivity
  have hrate : 0 < (dressedSourceChartControl B).matrixBound /
      (64 * max (dressedSourceBareGevreyRadius B) 1) := by positivity
  have hamp : 0 < 2048 * (dressedSourceChartControl B).matrixBound /
      dressedSourceBareCurvatureAmplitudeBound B :=
    div_pos (mul_pos (by norm_num) hM)
      (dressedSourceBareCurvatureAmplitudeBound_pos B)
  have hcaps : 0 < min
      ((dressedSourceChartControl B).matrixBound /
        (64 * max (dressedSourceBareGevreyRadius B) 1))
      (2048 * (dressedSourceChartControl B).matrixBound /
        dressedSourceBareCurvatureAmplitudeBound B) := lt_min hrate hamp
  exact lt_min hfast.1 (lt_min (by norm_num) hcaps)

theorem dressedDispersionFamilyNodeScale_le_fastScale
    (B : DressedSourceWitnessedData) :
    dressedDispersionFamilyNodeScale B ≤ dressedSourceFastScale B :=
  min_le_left _ _

theorem dressedDispersionFamilyNodeScale_le_curvatureCap
    (B : DressedSourceWitnessedData) :
    dressedDispersionFamilyNodeScale B ≤
      (dressedSourceChartControl B).matrixBound /
        (64 * max (dressedSourceBareGevreyRadius B) 1) := by
  exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))

theorem dressedDispersionFamilyNodeScale_le_curvatureAmplitudeCap
    (B : DressedSourceWitnessedData) :
    dressedDispersionFamilyNodeScale B ≤
      2048 * (dressedSourceChartControl B).matrixBound /
        dressedSourceBareCurvatureAmplitudeBound B := by
  exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))

/-- The source family with the quantifiers' sufficiently-small scale selected from bare data.
Its fields state only bounds on `s₀,b_*`; all dispersion controls remain derived theorems. -/
structure DressedDispersionSourceNodeFamily where
  source : DressedSourceWitnessedData
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  bStar_pos : 0 < bStar
  s₀_small : s₀.1 ≤ dressedDispersionFamilyNodeScale source
  bStar_small : bStar ≤ dressedDispersionFamilyNodeScale source

/-- Regard the node family as one of the source fast families. -/
noncomputable def DressedDispersionSourceNodeFamily.toFast
    (F : DressedDispersionSourceNodeFamily) : DressedDispersionSourceFastFamily :=
  { source := F.source
    s₀ := F.s₀
    bStar := F.bStar
    bStar_pos := F.bStar_pos
    s₀_small := F.s₀_small.trans (dressedDispersionFamilyNodeScale_le_fastScale F.source)
    bStar_small := F.bStar_small.trans (dressedDispersionFamilyNodeScale_le_fastScale F.source) }

/-- The node family as a source shell family. -/
noncomputable def DressedDispersionSourceNodeFamily.toSmall
    (F : DressedDispersionSourceNodeFamily) : DressedDispersionSourceFamilySmall :=
  F.toFast.toSmall

/-- The canonical adapted shell scale is bounded by the physical parameter scale divided by the
chart bound and the fixed shell constants. -/
theorem DressedDispersionSourceFamilySmall.adaptedShellScale_le_parameterScale
    (F : DressedDispersionSourceFamilySmall) :
    F.adaptedShellScale.1 ≤
      F.s₀.1 / (8192 * (dressedSourceChartControl F.source).matrixBound) := by
  let M := (dressedSourceChartControl F.source).matrixBound
  let S := (uniformInfraredShellScale F.sourceShellFamilyData).1
  have hM : 0 < M := (dressedSourceChartControl F.source).matrixBound_pos
  have hscale : F.adaptedShellScale.1 =
      S / (64 * ((dressedSourceAdaptedLinearLowerConstant F)⁻¹ + 1)) := by
    simp [DressedDispersionSourceFamilySmall.adaptedShellScale, S]
  have hS : S ≤ F.s₀.1 / (128 * M) := by
    dsimp [S]
    have huniform :
        (uniformInfraredShellScale F.sourceShellFamilyData).1 ≤
          F.sourceShellFamilyData.localRadius / 16 := by
      have h := min_le_left
        (min 1 F.sourceShellFamilyData.localRadius / 16)
        (F.sourceShellFamilyData.zeroSeparation / 16)
      exact h.trans (div_le_div_of_nonneg_right
        (min_le_right 1 F.sourceShellFamilyData.localRadius) (by norm_num))
    have hradius : F.sourceShellFamilyData.localRadius ≤ F.s₀.1 / (8 * M) := by
      rw [DressedDispersionSourceFamilySmall.sourceShellFamilyData]
      dsimp
      have hmin : min 1 (F.s₀.1 / (4 * M)) ≤ F.s₀.1 / (4 * M) := min_le_right _ _
      have hhalf : min 1 (F.s₀.1 / (4 * M)) / 2 ≤ F.s₀.1 / (8 * M) := by
        calc
          min 1 (F.s₀.1 / (4 * M)) / 2 ≤ (F.s₀.1 / (4 * M)) / 2 :=
            div_le_div_of_nonneg_right hmin (by norm_num)
          _ = F.s₀.1 / (8 * M) := by field_simp; ring
      exact (min_le_right _ _).trans hhalf
    calc
      S ≤ F.sourceShellFamilyData.localRadius / 16 := huniform
      _ ≤ (F.s₀.1 / (8 * M)) / 16 :=
        div_le_div_of_nonneg_right hradius (by norm_num)
      _ = F.s₀.1 / (128 * M) := by field_simp; ring
  have hK : 0 < (dressedSourceAdaptedLinearLowerConstant F)⁻¹ :=
    inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F)
  have hfactor :
      1 / (64 * ((dressedSourceAdaptedLinearLowerConstant F)⁻¹ + 1)) ≤ 1 / 64 := by
    apply one_div_le_one_div_of_le
    · norm_num
    · nlinarith
  have hbase : F.adaptedShellScale.1 ≤ S / 64 := by
    rw [hscale]
    calc
      S / (64 * ((dressedSourceAdaptedLinearLowerConstant F)⁻¹ + 1)) =
          S * (1 / (64 * ((dressedSourceAdaptedLinearLowerConstant F)⁻¹ + 1))) := by
            field_simp
      _ ≤ S * (1 / 64) :=
        mul_le_mul_of_nonneg_left hfactor (by
          dsimp [S]
          exact (uniformInfraredShellScale F.sourceShellFamilyData).property.le)
      _ = S / 64 := by ring
  calc
    F.adaptedShellScale.1 ≤ S / 64 := hbase
    _ ≤ (F.s₀.1 / (128 * M)) / 64 := by
      exact div_le_div_of_nonneg_right hS (by norm_num)
    _ = F.s₀.1 / (8192 * M) := by field_simp; ring

/-- The node's source-selected scale makes the curvature absorption bound available. -/
theorem DressedDispersionSourceNodeFamily.adaptedShellScale_curvatureSmall
    (F : DressedDispersionSourceNodeFamily) :
    F.toSmall.adaptedShellScale.1 ≤
      min 1 (1 / (4 * dressedSourceBareCurvatureAmplitudeBound F.source)) := by
  have hM := (dressedSourceChartControl F.source).matrixBound_pos
  let b := dressedSourceBareCurvatureAmplitudeBound F.source
  have hB : 0 < b := dressedSourceBareCurvatureAmplitudeBound_pos F.source
  have hBlarge : 1 ≤ b := by
    let Aμ := dressedSourceBareGevreyAmplitude F.source
    let Rμ := dressedSourceBareGevreyRadius F.source
    let Q := 2 * max (8 * (dressedSourceChartControl F.source).matrixBound) 1
    let M := Aμ * Rμ ^ 2 * 4
    have hAμ : 0 < Aμ := dressedSourceBareGevreyAmplitude_pos F.source
    have hRμ : 0 < Rμ := dressedSourceBareGevreyRadius_pos F.source
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    change 1 ≤ dressedSourceBareCurvatureAmplitudeBound F.source
    simp only [dressedSourceBareCurvatureAmplitudeBound]
    change 1 ≤ M * (Q + 1) ^ 2 + M * (Q + 1) + Aμ + 1
    have hQ1 : 0 ≤ Q + 1 := by linarith
    nlinarith [mul_nonneg hM (sq_nonneg (Q + 1)), mul_nonneg hM hQ1]
  have hcap : F.s₀.1 ≤
      2048 * (dressedSourceChartControl F.source).matrixBound / b := by
    exact F.s₀_small.trans (dressedDispersionFamilyNodeScale_le_curvatureAmplitudeCap F.source)
  have hscale := F.toSmall.adaptedShellScale_le_parameterScale
  have hlarge :
      F.s₀.1 / (8192 * (dressedSourceChartControl F.source).matrixBound) ≤
        1 / (4 * b) := by
    calc
      F.s₀.1 / (8192 * (dressedSourceChartControl F.source).matrixBound) ≤
          (2048 * (dressedSourceChartControl F.source).matrixBound / b) /
            (8192 * (dressedSourceChartControl F.source).matrixBound) := by
              exact div_le_div_of_nonneg_right hcap (by positivity)
      _ = 1 / (4 * b) := by field_simp; ring
  refine le_min ?_ ?_
  · exact (hscale.trans (by
      have hs0 : F.s₀.1 / (8192 * (dressedSourceChartControl F.source).matrixBound) ≤ 1 := by
        calc
          _ ≤ 1 / (4 * b) := hlarge
          _ ≤ 1 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * b)]
            nlinarith [hBlarge]
      exact hs0))
  · simpa [b] using hscale.trans hlarge

end TiltedIsing.Impl.RG


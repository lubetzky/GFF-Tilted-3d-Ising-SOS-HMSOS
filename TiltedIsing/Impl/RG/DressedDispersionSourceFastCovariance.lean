-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialDCT
public import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization

import Mathlib.Tactic

/-!
# Source-derived moving fast covariance

The moving fast covariance is extended by zero across the bare zero neighborhoods. This module
connects the moving chart cutoff to its periodic extension and develops the fixed spatial DCT.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped Topology

/-- The fast-covariance scale of a witnessed source. The extra shrinkage makes movement of the
dressed centers smaller than the plateau radius of their adapted cutoffs. It is a function of the
witness: a family is admissible at `s₀` when `s₀` lies below this scale for SOME
witness (`DressedSourceFastAdmissible`). -/
noncomputable def dressedSourceFastScale (B : DressedSourceWitnessedData) : ℝ :=
  min (dressedDispersionSourceSmallScale B)
    (min (dressedSourceChartControl B).matrixBound
      (min 1 (1 /
        (8 * (dressedSourceChartControl B).matrixBound *
          ((dressedSourcePointEstimate B).pointBound + 1)))))

theorem dressedSourceFastScale_spec (B : DressedSourceWitnessedData) :
    0 < dressedSourceFastScale B ∧
      dressedSourceFastScale B ≤ dressedDispersionSourceSmallScale B ∧
      dressedSourceFastScale B ≤ (dressedSourceChartControl B).matrixBound ∧
      dressedSourceFastScale B ≤
        (8 * (dressedSourceChartControl B).matrixBound *
          ((dressedSourcePointEstimate B).pointBound + 1))⁻¹ ∧
      dressedSourceFastScale B ≤ 1 := by
  have hsmall := dressedDispersionSourceSmallScale_spec B
  have hK := (dressedSourceChartControl B).matrixBound_pos
  have hC := (dressedSourcePointEstimate B).pointBound_pos
  have hcap : 0 < min 1 (1 /
      (8 * (dressedSourceChartControl B).matrixBound *
        ((dressedSourcePointEstimate B).pointBound + 1))) :=
    lt_min (by norm_num) (by positivity)
  unfold dressedSourceFastScale
  refine ⟨lt_min hsmall.1 (lt_min hK hcap), min_le_left _ _, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · simpa [one_div] using
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  · exact (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))

/-- The source carrier used for the fast covariance estimates. The scale restriction is a
smallness choice, not an extra analytic hypothesis (Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure DressedDispersionSourceFastFamily where
  source : DressedSourceWitnessedData
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  bStar_pos : 0 < bStar
  s₀_small : s₀.1 ≤ dressedSourceFastScale source
  bStar_small : bStar ≤ dressedSourceFastScale source

/-- Forget the additional fast-covariance scale shrinkage and obtain the source shell family. -/
noncomputable def DressedDispersionSourceFastFamily.toSmall
    (F : DressedDispersionSourceFastFamily) : DressedDispersionSourceFamilySmall :=
  { source := F.source
    s₀ := F.s₀
    bStar := F.bStar
    bStar_pos := F.bStar_pos
    s₀_small := F.s₀_small.trans (dressedSourceFastScale_spec F.source).2.1
    bStar_small := F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.1 }

private theorem momentumNorm_equivRealProd_fast (z : ℂ) :
    momentumNorm (Complex.equivRealProd z) = ‖z‖ := by
  simp [momentumNorm, Complex.equivRealProd, Complex.norm_def, Complex.normSq]
  congr 1
  ring

private theorem momentumNorm_add_le_fast (a b : ℝ × ℝ) :
    momentumNorm (a + b) ≤ momentumNorm a + momentumNorm b := by
  let za : ℂ := (a.1 : ℂ) + a.2 * Complex.I
  let zb : ℂ := (b.1 : ℂ) + b.2 * Complex.I
  have ha : Complex.equivRealProd za = a := by
    ext <;> simp [za, Complex.equivRealProd]
  have hb : Complex.equivRealProd zb = b := by
    ext <;> simp [zb, Complex.equivRealProd]
  have hab : Complex.equivRealProd (za + zb) = a + b := by
    ext <;> simp [za, zb, Complex.equivRealProd] <;> ring
  have hza : momentumNorm a = ‖za‖ := by
    rw [← ha, momentumNorm_equivRealProd_fast]
  have hzb : momentumNorm b = ‖zb‖ := by
    rw [← hb, momentumNorm_equivRealProd_fast]
  rw [← hab, momentumNorm_equivRealProd_fast]
  rw [hza, hzb]
  exact norm_add_le _ _

private theorem fastChart_minusCutoff_eq_plus
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyMinusAdaptedCutoff B s₀ y q =
      dressedDispersionFamilyAdaptedCutoff B s₀ y q := by
  let ell := dressedDispersionFamilyChartCoefficient B s₀ y
  let plus := dressedChartMatrixApply (dressedChartCoordinateMatrix ell) q
  let minus := dressedChartMatrixApply
    (dressedChartCoordinateMatrix (-star ell.1, -star ell.2)) q
  have hminus : minus = (-plus.1, plus.2) := by
    ext <;> simp [minus, plus, dressedChartMatrixApply, dressedChartCoordinateMatrix,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hnorm : momentumNorm (minus.1 / s₀.1, minus.2 / s₀.1) =
      momentumNorm (plus.1 / s₀.1, plus.2 / s₀.1) := by
    rw [hminus]
    unfold momentumNorm
    congr 1 <;> ring
  unfold dressedDispersionFamilyMinusAdaptedCutoff dressedDispersionFamilyAdaptedCutoff
  simpa [ell, plus, minus, dressedDispersionFamilyCoordinateMatrix,
    dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix] using
      B.chi_radial (minus.1 / s₀.1, minus.2 / s₀.1)
        (plus.1 / s₀.1, plus.2 / s₀.1) hnorm

private theorem fastFixedChart_addPeriod_iff
    (B : DressedDispersionFamilyChartData) (ω : Fin 2) (ρ : ℝ)
    (k : ℝ × ℝ) (m n : ℤ) :
    k + dressedDispersionFamilyPeriod m n ∈
        dressedDispersionFamilyFixedTorusChart B ω ρ ↔
      k ∈ dressedDispersionFamilyFixedTorusChart B ω ρ := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - m, b - n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod a b) < ρ at h
    change momentumNorm (k - Complex.equivRealProd (B.p ω) -
      dressedDispersionFamilyPeriod (a - m) (b - n)) < ρ
    have heq : k - Complex.equivRealProd (B.p ω) -
        dressedDispersionFamilyPeriod (a - m) (b - n) =
      k + dressedDispersionFamilyPeriod m n - Complex.equivRealProd (B.p ω) -
        dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_sub] <;> ring
    rw [heq]
    exact h
  · rintro ⟨a, b, h⟩
    refine ⟨a + m, b + n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod (a + m) (b + n)) < ρ
    change momentumNorm (k - Complex.equivRealProd (B.p ω) -
      dressedDispersionFamilyPeriod a b) < ρ at h
    have heq : k + dressedDispersionFamilyPeriod m n -
        Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod (a + m) (b + n) =
      k - Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_add] <;> ring
    rw [heq]
    exact h

/-- For the source-selected fast scale, the physical cutoff is exactly one on a common
neighborhood of the fixed plus zero. The chart point movement estimate keeps the bare zero inside
the adapted cutoff's unit plateau; the paired support charts remove the minus contribution
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.physicalCutoff_eq_one_near_barePlus
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (v : ℝ × ℝ)
    (hv : momentumNorm v < min
      (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
      ((dressedSourceChartControl F.source).fixedChartRadius / 2)) :
    physicalDispersionCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter y))
      (Complex.equivRealProd (F.source.chart.p 0) + v) = 1 := by
  let S := F.toSmall
  let C := dressedSourceChartControl F.source
  let G := dressedSourcePointEstimate F.source
  let K := C.matrixBound
  let α := dressedSourceFastScale F.source
  let η := min (F.s₀.1 / (16 * K)) (C.fixedChartRadius / 2)
  have hspec := dressedSourceFastScale_spec F.source
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hC : 0 < C.matrixBound := C.matrixBound_pos
  let P := dressedDispersionSourceFamilySetup S.toSourceFamily (S.sourceParameter y)
  let pY := dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1
  let pBare := Complex.equivRealProd (F.source.chart.p 0)
  let cPlus := physicalDispersionPlusCenter P
  let cMinus := physicalDispersionMinusCenter P
  let offset := Complex.equivRealProd (F.source.chart.p 0 - pY)
  have hαpos : 0 < α := hspec.1
  have hαsmall : α ≤ dressedDispersionSourceSmallScale F.source := hspec.2.1
  have hαone : α ≤ 1 := hspec.2.2.2.2
  have hαK : α ≤ K := hspec.2.2.1
  have hαcap : α ≤ 1 / (8 * K * (G.pointBound + 1)) := by
    simpa [one_div] using hspec.2.2.2.1
  have hsα : F.s₀.1 ≤ α := F.s₀_small
  have hbα : F.bStar ≤ α := F.bStar_small
  have hs1 : F.s₀.1 ≤ 1 := hsα.trans hαone
  have hsK : F.s₀.1 ≤ K := hsα.trans hαK
  have hsChart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source :=
        F.s₀_small.trans hαsmall
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source :=
        (dressedSourceContinuityEpsilon_spec F.source).2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source :=
        F.bStar_small.trans hαsmall
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source :=
        (dressedSourceContinuityEpsilon_spec F.source).2.1
      _ = C.scaleBound := rfl
  have hzeroCut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1
      (0, 0) = 1 := by
    have hzeroNorm : momentumNorm (0, 0) = 0 := by simp [momentumNorm]
    have hscaledNonneg : 0 ≤ S.s₀.1 /
        (4 * (dressedSourceChartControl S.source).matrixBound) :=
      div_nonneg S.s₀.property.le
        (le_of_lt (mul_pos (by norm_num)
          (dressedSourceChartControl S.source).matrixBound_pos))
    have hbound : momentumNorm (0, 0) ≤ min 1
        (S.s₀.1 / (4 * (dressedSourceChartControl S.source).matrixBound)) := by
      rw [hzeroNorm]
      exact le_min (by norm_num) hscaledNonneg
    have h := S.plusCutoff_one_nearCenter (S.sourceParameter y) (0, 0) hbound
    rw [dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily
      (S.sourceParameter y) (0, 0)] at h
    simpa [S, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using h
  have hzeroChart := C.plusSupportInFixedChart F.s₀.1 F.s₀.property hsChart
    F.bStar F.bStar_pos hbChart y.1 y.2 (0, 0) (by rw [hzeroCut]; norm_num)
  have hRadius : 0 < C.fixedChartRadius := by
    rcases hzeroChart with ⟨m, n, hm⟩
    exact lt_of_le_of_lt (momentumNorm_nonneg _) hm
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (div_pos F.s₀.property (by positivity))
      (div_pos (by linarith [hRadius]) (by norm_num))
  let qPlus := offset + v
  let k := pBare + v
  have hprodα : F.bStar * F.s₀.1 ^ 2 ≤ α := by
    have hsquare : F.s₀.1 ^ 2 ≤ α ^ 2 :=
      (sq_le_sq₀ F.s₀.property.le hαpos.le).2 hsα
    have hαsquare : α ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ hαpos.le (by norm_num : (0 : ℝ) ≤ 1)).2 hαone
    have hcube : α ^ 3 ≤ α := by
      have := mul_le_mul_of_nonneg_left hαsquare hαpos.le
      nlinarith
    calc
      F.bStar * F.s₀.1 ^ 2 ≤ α * α ^ 2 :=
        mul_le_mul hbα hsquare (sq_nonneg F.s₀.1) hαpos.le
      _ = α ^ 3 := by ring
      _ ≤ α := hcube
  have hpointPremise : F.bStar * F.s₀.1 ^ 2 < G.scaleBound := by
    have hG := G.scaleBound_pos
    have hle : α ≤ G.scaleBound / 2 := by
      calc
        α ≤ dressedDispersionSourceSmallScale F.source := hαsmall
        _ ≤ G.scaleBound / 2 := hsmall.2.2.2.1
    linarith
  have hpoint := G.point_spec F.s₀.1 F.s₀.property hs1 F.bStar F.bStar_pos
    hpointPremise y.1 y.2
  have hoffset : momentumNorm offset = ‖pY - F.source.chart.p 0‖ := by
    have hcoord : offset = Complex.equivRealProd (F.source.chart.p 0 - pY) := rfl
    rw [hcoord, momentumNorm_equivRealProd_fast]
    have hneg : F.source.chart.p 0 - pY = -(pY - F.source.chart.p 0) := by ring
    rw [hneg, norm_neg]
  have hmovement : momentumNorm offset ≤ F.s₀.1 / (8 * K) := by
    have hy : physicalChartParameterNorm y.1 ≤ F.bStar * F.s₀.1 := y.2
    have hcoef : 0 ≤ G.pointBound * F.s₀.1 := mul_nonneg G.pointBound_pos.le F.s₀.property.le
    have hmove := calc
      ‖pY - F.source.chart.p 0‖ ≤ G.pointBound * F.s₀.1 *
          physicalChartParameterNorm y.1 := hpoint
      _ ≤ G.pointBound * F.s₀.1 * (F.bStar * F.s₀.1) :=
        mul_le_mul_of_nonneg_left hy hcoef
      _ = F.s₀.1 * (G.pointBound * (F.bStar * F.s₀.1)) := by ring
    have hbs : F.bStar * F.s₀.1 ≤ α := by
      calc
        F.bStar * F.s₀.1 ≤ α * α :=
          mul_le_mul hbα hsα F.s₀.property.le hαpos.le
        _ ≤ α := by
          have hα2 : α ^ 2 ≤ 1 := by
            simpa using (sq_le_sq₀ hαpos.le (by norm_num : (0 : ℝ) ≤ 1)).2 hαone
          have := mul_le_mul_of_nonneg_left hα2 hαpos.le
          nlinarith
    have hcap : G.pointBound * (F.bStar * F.s₀.1) ≤ 1 / (8 * K) := by
      calc
        G.pointBound * (F.bStar * F.s₀.1) ≤ G.pointBound * α :=
          mul_le_mul_of_nonneg_left hbs G.pointBound_pos.le
        _ ≤ G.pointBound * (1 / (8 * K * (G.pointBound + 1))) :=
          mul_le_mul_of_nonneg_left hαcap G.pointBound_pos.le
        _ ≤ 1 / (8 * K) := by
          have hden : 0 < 8 * K := by positivity
          have hfrac : G.pointBound / (G.pointBound + 1) ≤ 1 := by
            apply (div_le_one₀ (by linarith [G.pointBound_pos])).2
            linarith
          have heq : G.pointBound * (1 / (8 * K * (G.pointBound + 1))) =
              (G.pointBound / (G.pointBound + 1)) * (1 / (8 * K)) := by
            field_simp
          rw [heq]
          simpa [one_mul] using mul_le_mul_of_nonneg_right hfrac
            (show 0 ≤ (1 : ℝ) / (8 * K) by positivity)
    calc
      momentumNorm offset = ‖pY - F.source.chart.p 0‖ := hoffset
      _ ≤ F.s₀.1 * (G.pointBound * (F.bStar * F.s₀.1)) := hmove
      _ ≤ F.s₀.1 * (1 / (8 * K)) :=
        mul_le_mul_of_nonneg_left hcap F.s₀.property.le
      _ = F.s₀.1 / (8 * K) := by ring
  have hqPlus : momentumNorm qPlus ≤ min 1 (F.s₀.1 / (4 * K)) := by
    have hvη : momentumNorm v < F.s₀.1 / (16 * K) :=
      lt_of_lt_of_le hv (min_le_left _ _)
    have hsum : momentumNorm qPlus ≤ momentumNorm offset + momentumNorm v :=
      by simpa [qPlus] using momentumNorm_add_le_fast offset v
    have hle : momentumNorm qPlus ≤ F.s₀.1 / (4 * K) := by
      have hfrac : F.s₀.1 / (8 * K) + F.s₀.1 / (16 * K) ≤
          F.s₀.1 / (4 * K) := by
        have haux : (1 : ℝ) / (8 * K) + 1 / (16 * K) ≤ 1 / (4 * K) := by
          calc
            1 / (8 * K) + 1 / (16 * K) = 3 / (16 * K) := by
              field_simp
              ring
            _ ≤ 4 / (16 * K) := by
              apply div_le_div_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 4)
                (by positivity)
            _ = 1 / (4 * K) := by field_simp; ring
        have hscale := mul_le_mul_of_nonneg_left haux F.s₀.property.le
        simpa [div_eq_mul_inv, mul_add, mul_assoc, mul_left_comm, mul_comm] using hscale
      calc
        momentumNorm qPlus ≤ momentumNorm offset + momentumNorm v := hsum
        _ ≤ F.s₀.1 / (8 * K) + F.s₀.1 / (16 * K) :=
          add_le_add hmovement hvη.le
        _ ≤ F.s₀.1 / (4 * K) := hfrac
    have hleone : F.s₀.1 / (4 * K) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      linarith [hsK]
    exact le_min (hle.trans hleone) hle
  have hqcoord : -Real.pi < qPlus.1 ∧ qPlus.1 < Real.pi ∧
      -Real.pi < qPlus.2 ∧ qPlus.2 < Real.pi := by
    have hnorm : momentumNorm qPlus ≤ 1 := hqPlus.trans (min_le_left _ _)
    have hfirst : |qPlus.1| ≤ momentumNorm qPlus := by
      unfold momentumNorm
      have := Real.sqrt_le_sqrt (show qPlus.1 ^ 2 ≤ qPlus.1 ^ 2 + qPlus.2 ^ 2 by nlinarith)
      rw [Real.sqrt_sq_eq_abs] at this
      exact this
    have hsecond : |qPlus.2| ≤ momentumNorm qPlus := by
      unfold momentumNorm
      have := Real.sqrt_le_sqrt (show qPlus.2 ^ 2 ≤ qPlus.1 ^ 2 + qPlus.2 ^ 2 by nlinarith)
      rw [Real.sqrt_sq_eq_abs] at this
      exact this
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rcases abs_lt.mp (lt_of_le_of_lt (hfirst.trans hnorm) hpi) with ⟨hfl, hfr⟩
    rcases abs_lt.mp (lt_of_le_of_lt (hsecond.trans hnorm) hpi) with ⟨hsl, hsr⟩
    exact ⟨hfl, hfr, hsl, hsr⟩
  have hcenter : cPlus = Complex.equivRealProd pY ∧
      cMinus = Complex.equivRealProd (-pY) := by
    simp [pY, P, cPlus, cMinus, physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt, S,
      DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter,
      dressedDispersionFamilyChartPoint, Complex.equivRealProd]
  have hk : cPlus + qPlus = k := by
    ext <;> simp [cPlus, cMinus, qPlus, k, offset, pBare, hcenter.1,
      Complex.equivRealProd] <;> ring
  have hplusTau : physicalTorusChartDifference k cPlus = qPlus := by
    rw [← hk]
    exact physicalTorusChartDifference_add_interior_shell cPlus qPlus
      hqcoord.1 hqcoord.2.1 hqcoord.2.2.1 hqcoord.2.2.2
  have hplusCut : physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k cPlus) = 1 := by
    rw [hplusTau]
    exact S.plusCutoff_one_nearCenter (S.sourceParameter y) qPlus hqPlus
  have hkChart : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart 0 C.fixedChartRadius := by
    have hvrho : momentumNorm v < C.fixedChartRadius := by
      have hηrho : η ≤ C.fixedChartRadius / 2 := min_le_right _ _
      dsimp [η] at hηrho
      linarith [hv, hRadius]
    change ∃ m n, momentumNorm
      (k - pBare - dressedDispersionFamilyPeriod m n) < C.fixedChartRadius
    have hperiod : dressedDispersionFamilyPeriod 0 0 = (0, 0) := by
      ext <;> simp [dressedDispersionFamilyPeriod]
    have hsub : k - pBare - dressedDispersionFamilyPeriod 0 0 = v := by
      rw [hperiod]
      dsimp [k]
      simp
    exact ⟨0, 0, by rw [hsub]; exact hvrho⟩
  have hsetupCut (q : ℝ × ℝ) : physicalDispersionAdaptedCutoff P q =
      dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 q := by
      simpa [P, S, DressedDispersionSourceFastFamily.toSmall,
        DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using
        dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily
          (S.sourceParameter y) q
  have hminusCut : physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k cMinus) = 0 := by
    by_contra hnonzero
    let qMinus := physicalTorusChartDifference k cMinus
    have hchartPlus : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1
        qMinus ≠ 0 := by
      have hsetup := hsetupCut qMinus
      simpa [S, DressedDispersionSourceFastFamily.toSmall,
        DressedDispersionSourceFamilySmall.toSourceFamily,
        DressedDispersionSourceFamilySmall.sourceParameter] using hsetup.symm ▸ hnonzero
    have hchartMinus : dressedDispersionFamilyMinusAdaptedCutoff F.source.chart F.s₀ y.1
        qMinus ≠ 0 := by
      rw [fastChart_minusCutoff_eq_plus]
      exact hchartPlus
    have hminusChart := C.minusSupportInFixedChart F.s₀.1 F.s₀.property hsChart
      F.bStar F.bStar_pos hbChart y.1 y.2 qMinus hchartMinus
    have hminusBase : cMinus + qMinus ∈ dressedDispersionFamilyFixedTorusChart
        F.source.chart 1 C.fixedChartRadius := by
      simpa [cMinus, hcenter.2] using hminusChart
    obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k cMinus
    have hrec' : k = cMinus + qMinus +
        dressedDispersionFamilyPeriod m n := by
      simpa [qMinus, dressedDispersionFamilyPeriod] using hrec
    have hminusAtK : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart
        1 C.fixedChartRadius := by
      rw [hrec']
      exact (fastFixedChart_addPeriod_iff
        F.source.chart 1 C.fixedChartRadius (cMinus + qMinus) m n).2 hminusBase
    exact (Set.disjoint_left.mp C.fixedChartsDisjoint) hkChart hminusAtK
  have hsum : physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k cPlus) +
      physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k cMinus) = 1 := by
    rw [hplusCut, hminusCut]
    norm_num
  simpa [physicalDispersionCutoff, physicalDispersionPlusCenter,
    physicalDispersionMinusCenter, P, S, k, pBare, cPlus, cMinus,
    DressedDispersionSourceFastFamily.toSmall,
    DressedDispersionSourceFamilySmall.toSourceFamily,
    DressedDispersionSourceFamilySmall.sourceParameter] using hsum

private theorem fastTorusChartDifference_neg_of_interior
    (k p q : ℝ × ℝ)
    (hchart : physicalTorusChartDifference k p = q)
    (h₁ : -Real.pi < q.1) (h₁' : q.1 < Real.pi)
    (h₂ : -Real.pi < q.2) (h₂' : q.2 < Real.pi) :
    physicalTorusChartDifference (-k) (-p) = -q := by
  obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k p
  have hrec' : k = p + q + dressedDispersionFamilyPeriod m n := by
    simpa [hchart, dressedDispersionFamilyPeriod] using hrec
  have hneg : -k = -p + -q + dressedDispersionFamilyPeriod (-m) (-n) := by
    rw [hrec']
    ext <;> simp [dressedDispersionFamilyPeriod] <;> ring
  have hper : physicalTorusChartDifference
      ((-p + -q) + dressedDispersionFamilyPeriod (-m) (-n)) (-p) =
        physicalTorusChartDifference (-p + -q) (-p) := by
    simpa [dressedDispersionFamilyPeriod] using
      physicalTorusChartDifference_addPeriod (-p + -q) (-p) (-m) (-n)
  rw [hneg, hper]
  exact physicalTorusChartDifference_add_interior_shell (-p) (-q)
    (by simpa using neg_lt_neg h₁') (by simpa using neg_lt_neg h₁)
    (by simpa using neg_lt_neg h₂') (by simpa using neg_lt_neg h₂)

private theorem fastAdaptedCutoff_neg (P : PhysicalDispersionSetup) (q : ℝ × ℝ) :
    physicalDispersionAdaptedCutoff P (-q) = physicalDispersionAdaptedCutoff P q := by
  have hlinear : physicalDispersionLinearPlus P (-q) =
      -physicalDispersionLinearPlus P q := by
    simp [physicalDispersionLinearPlus]
    ring
  have hcoord : physicalDispersionCoordinateMap P (-q) =
      -physicalDispersionCoordinateMap P q := by
    unfold physicalDispersionCoordinateMap
    rw [hlinear]
    simp
  change P.chi ((physicalDispersionCoordinateMap P (-q)).1 / P.s0.1,
      (physicalDispersionCoordinateMap P (-q)).2 / P.s0.1) =
    P.chi ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  rw [hcoord]
  change P.chi (-(physicalDispersionCoordinateMap P q).1 / P.s0.1,
      -(physicalDispersionCoordinateMap P q).2 / P.s0.1) =
    P.chi ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  have hscale :
      (-(physicalDispersionCoordinateMap P q).1 / P.s0.1,
        -(physicalDispersionCoordinateMap P q).2 / P.s0.1) =
      -((physicalDispersionCoordinateMap P q).1 / P.s0.1,
        (physicalDispersionCoordinateMap P q).2 / P.s0.1) := by
    ext <;> simp <;> ring
  rw [hscale]
  exact P.chiEven _

private theorem DressedDispersionSourceFastFamily.adaptedCutoff_support_lt_pi
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hcut : physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter y)) q ≠ 0) :
    momentumNorm q < Real.pi := by
  let S := F.toSmall
  let B := dressedSourceChartControl F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hsChart : F.s₀.1 ≤ B.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source :=
        F.s₀_small.trans (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = B.scaleBound := rfl
  have hbChart : F.bStar ≤ B.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source :=
        F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source :=
        (dressedDispersionSourceSmallScale_spec F.source).2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = B.scaleBound := rfl
  have hchartCut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
    have heq := dressedDispersionSourceFamilySetup_cutoff_eq
      S.toSourceFamily (S.sourceParameter y) q
    simpa [S, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter] using (heq ▸ hcut)
  have hsupport := B.plusSupport F.s₀.1 F.s₀.property hsChart
    F.bStar F.bStar_pos hbChart y.1 y.2 q hchartCut
  have hscale := dressedSourceContinuityEpsilon_support_scale F.source
  have hs0pi : F.s₀.1 ≤ Real.pi / (B.matrixBound + 1) :=
    F.s₀_small.trans ((dressedSourceFastScale_spec F.source).2.1.trans
      ((dressedDispersionSourceSmallScale_spec F.source).2.1.trans hscale))
  have hbound : B.matrixBound * F.s₀.1 ≤
      B.matrixBound * (Real.pi / (B.matrixBound + 1)) :=
    mul_le_mul_of_nonneg_left hs0pi B.matrixBound_pos.le
  have hstrict : B.matrixBound * (Real.pi / (B.matrixBound + 1)) < Real.pi := by
    have hratio : B.matrixBound / (B.matrixBound + 1) < 1 := by
      apply (div_lt_one₀ (by linarith [B.matrixBound_pos])).2
      linarith
    calc
      B.matrixBound * (Real.pi / (B.matrixBound + 1)) =
          Real.pi * (B.matrixBound / (B.matrixBound + 1)) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hratio Real.pi_pos
      _ = Real.pi := by ring
  exact (le_trans hsupport hbound).trans_lt hstrict

private theorem fastMomentumNorm_firstCoord_abs_le (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q := by
  unfold momentumNorm
  calc
    |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])

private theorem fastMomentumNorm_secondCoord_abs_le (q : ℝ × ℝ) :
    |q.2| ≤ momentumNorm q := by
  unfold momentumNorm
  calc
    |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])

/-- The moving cutoff is even on the torus for every parameter in the source fast family. -/
theorem DressedDispersionSourceFastFamily.physicalCutoff_even
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ) :
    physicalDispersionCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter y)) (-k) =
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter y)) k := by
  let S := F.toSmall
  let P := dressedDispersionSourceFamilySetup S.toSourceFamily (S.sourceParameter y)
  let cp := physicalDispersionPlusCenter P
  let cm := physicalDispersionMinusCenter P
  have hcenters : cp = -cm := by
    simp [cp, cm, physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      physicalDispersionPoint, physicalDispersionPlusPoint,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt, S,
      DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceFamilySmall.sourceParameter,
      dressedDispersionFamilyChartPoint, Complex.equivRealProd]
  have hnegCp : -cp = cm := by rw [hcenters]; simp
  have hnegCm : -cm = cp := hcenters.symm
  have hswap (a : ℝ × ℝ) :
      physicalDispersionAdaptedCutoff P (physicalTorusChartDifference (-a) cp) =
        physicalDispersionAdaptedCutoff P (physicalTorusChartDifference a cm) := by
    let q := physicalTorusChartDifference a cm
    let q' := physicalTorusChartDifference (-a) cp
    by_cases hq : physicalDispersionAdaptedCutoff P q = 0
    · by_contra hq'
      have hq'nonzero : physicalDispersionAdaptedCutoff P q' ≠ 0 := by
        intro hz
        apply hq'
        simp [q, q', hz, hq]
      have hbound := F.adaptedCutoff_support_lt_pi y q' hq'nonzero
      have hfirst := (abs_lt.mp (lt_of_le_of_lt
        (fastMomentumNorm_firstCoord_abs_le q') hbound))
      have hsecond := (abs_lt.mp (lt_of_le_of_lt
        (fastMomentumNorm_secondCoord_abs_le q') hbound))
      have hrel := fastTorusChartDifference_neg_of_interior (-a) cp q' rfl
        hfirst.1 hfirst.2 hsecond.1 hsecond.2
      rw [hnegCp] at hrel
      have heven := fastAdaptedCutoff_neg P q'
      have hrel' : q = -q' := by simpa [q, q', neg_neg] using hrel
      dsimp [q, q'] at hrel'
      have hEq : physicalDispersionAdaptedCutoff P q =
          physicalDispersionAdaptedCutoff P q' := by
        have hEqRaw := congrArg (fun r : ℝ × ℝ =>
          physicalDispersionAdaptedCutoff P r) hrel'
        have hEq' : physicalDispersionAdaptedCutoff P q =
            physicalDispersionAdaptedCutoff P (-q') := by
          simpa [q, q'] using hEqRaw
        exact hEq'.trans heven
      have hqzero' : physicalDispersionAdaptedCutoff P q' = 0 := by
        rw [← hEq]
        exact hq
      exact hq' (by rw [hqzero', hq])
    · have hbound := F.adaptedCutoff_support_lt_pi y q hq
      have hfirst := (abs_lt.mp (lt_of_le_of_lt
        (fastMomentumNorm_firstCoord_abs_le q) hbound))
      have hsecond := (abs_lt.mp (lt_of_le_of_lt
        (fastMomentumNorm_secondCoord_abs_le q) hbound))
      have hrel := fastTorusChartDifference_neg_of_interior a cm q rfl
        hfirst.1 hfirst.2 hsecond.1 hsecond.2
      rw [hnegCm] at hrel
      have heven := fastAdaptedCutoff_neg P q
      have hrel' : q' = -q := by simpa [q, q', neg_neg] using hrel
      dsimp [q, q'] at hrel'
      have hEqRaw := congrArg (fun r : ℝ × ℝ =>
        physicalDispersionAdaptedCutoff P r) hrel'
      have hEq' : physicalDispersionAdaptedCutoff P q' =
          physicalDispersionAdaptedCutoff P (-q) := by
        simpa [q, q'] using hEqRaw
      exact hEq'.trans heven
  change physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference (-k) cp) +
        physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference (-k) cm) =
    physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k cp) +
        physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference k cm)
  have hswap2 : physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k cp) =
      physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference (-k) cm) := by
    simpa [neg_neg] using hswap (-k)
  rw [hswap k, ← hswap2]
  exact add_comm _ _

/-- The same common cutoff plateau surrounds the fixed paired minus zero. Evenness of the
physical cutoff transports the plus plateau to the negative chart (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.physicalCutoff_eq_one_near_bareMinus
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (v : ℝ × ℝ)
    (hv : momentumNorm v < min
      (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
      ((dressedSourceChartControl F.source).fixedChartRadius / 2)) :
    physicalDispersionCutoff
      (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
        (F.toSmall.sourceParameter y))
      (Complex.equivRealProd (F.source.chart.p 1) + v) = 1 := by
  have hpair : F.source.chart.p 1 = -F.source.chart.p 0 :=
    F.source.chart.minus_eq_neg_plus
  have hcoords : Complex.equivRealProd (F.source.chart.p 1) =
      -Complex.equivRealProd (F.source.chart.p 0) := by
    rw [hpair]
    ext <;> simp [Complex.equivRealProd]
  have hreflect : -(Complex.equivRealProd (F.source.chart.p 1) + v) =
      Complex.equivRealProd (F.source.chart.p 0) + -v := by
    rw [hcoords]
    ext <;> simp <;> ring
  have hnorm : momentumNorm (-v) = momentumNorm v := by
    unfold momentumNorm
    congr 1 <;> simp <;> ring
  calc
    physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter y))
        (Complex.equivRealProd (F.source.chart.p 1) + v) =
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter y))
        (-(Complex.equivRealProd (F.source.chart.p 1) + v)) := by
          exact (F.physicalCutoff_even y
            (Complex.equivRealProd (F.source.chart.p 1) + v)).symm
    _ = physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter y))
        (Complex.equivRealProd (F.source.chart.p 0) + -v) := by rw [hreflect]
    _ = 1 := F.physicalCutoff_eq_one_near_barePlus y (-v)
      (by simpa [hnorm] using hv)

/-- Joint continuity survives periodic extension by zero when the local correction has a common
support radius strictly below the centered-chart seam. The moving center is absorbed into the
continuous difference map before applying the fixed-chart seam lemmas. -/
theorem continuous_periodizedLocalCorrection_of_support
    {α : Type*} [TopologicalSpace α]
    (P : α → ℝ × ℝ) (hP : Continuous P)
    (f : α × (ℝ × ℝ) → ℂ) (hf : Continuous f)
    (R : ℝ) (hR : 0 ≤ R) (hRpi : R < Real.pi)
    (hzero : ∀ a q, R < momentumNorm q → f (a, q) = 0) :
    Continuous fun z : α × (ℝ × ℝ) =>
      f (z.1, physicalTorusChartDifference z.2 (P z.1)) := by
  let U : α × (ℝ × ℝ) → ℝ × ℝ := fun z => z.2 - P z.1
  have hU : Continuous U := by
    dsimp [U]
    fun_prop
  have hchart (z : α × (ℝ × ℝ)) :
      physicalTorusChartDifference z.2 (P z.1) =
        physicalTorusChartDifference (U z) (0, 0) := by
    ext <;> simp [U, physicalTorusChartDifference]
  apply continuous_iff_continuousAt.mpr
  intro z₀
  let u₀ := U z₀
  let t₁ := physicalChartFloorCoordinate1 (0, 0)
  let t₂ := physicalChartFloorCoordinate2 (0, 0)
  by_cases hseam :
      t₁ u₀ = (⌊t₁ u₀⌋ : ℤ) ∨ t₂ u₀ = (⌊t₂ u₀⌋ : ℤ)
  · have hnear := physicalTorusChartDifference_eventually_norm_gt_of_seam
      u₀ (0, 0) R hR hRpi hseam
    have hUat : Tendsto U (𝓝 z₀) (𝓝 u₀) := hU.continuousAt.tendsto
    have hpulled := hUat.eventually hnear
    have hzeroNear : (fun z : α × (ℝ × ℝ) =>
        f (z.1, physicalTorusChartDifference (U z) (0, 0))) =ᶠ[𝓝 z₀]
        fun _ => (0 : ℂ) := by
      filter_upwards [hpulled] with z hz
      exact hzero z.1 _ hz
    have htarget : (fun z : α × (ℝ × ℝ) =>
        f (z.1, physicalTorusChartDifference z.2 (P z.1))) =ᶠ[𝓝 z₀]
        fun _ => (0 : ℂ) := by
      filter_upwards [hzeroNear] with z hz
      rw [hchart]
      exact hz
    exact continuousAt_const.congr_of_eventuallyEq htarget
  · have h₁ : t₁ u₀ ≠ (⌊t₁ u₀⌋ : ℤ) := by
      intro h
      exact hseam (Or.inl h)
    have h₂ : t₂ u₀ ≠ (⌊t₂ u₀⌋ : ℤ) := by
      intro h
      exact hseam (Or.inr h)
    obtain ⟨m, n, _, hwrap⟩ :=
      physicalTorusChartDifference_eventually_affine u₀ (0, 0) h₁ h₂
    have hUat : Tendsto U (𝓝 z₀) (𝓝 u₀) := hU.continuousAt.tendsto
    have hwrapNear := hUat.eventually hwrap
    let V : α × (ℝ × ℝ) → ℝ × ℝ := fun z =>
      U z - (0, 0) - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))
    have hV : Continuous V := by
      dsimp [V]
      exact (hU.sub continuous_const).sub continuous_const
    have hfunc : Continuous fun z : α × (ℝ × ℝ) => f (z.1, V z) := by
      apply hf.comp
      exact (continuous_fst.prodMk hV)
    have hlocal : (fun z : α × (ℝ × ℝ) =>
        f (z.1, physicalTorusChartDifference (U z) (0, 0))) =ᶠ[𝓝 z₀]
        fun z => f (z.1, V z) := by
      filter_upwards [hwrapNear] with z hz
      simpa [V, U] using congrArg (fun q => f (z.1, q)) hz
    have htarget : (fun z : α × (ℝ × ℝ) =>
        f (z.1, physicalTorusChartDifference z.2 (P z.1))) =ᶠ[𝓝 z₀]
        fun z => f (z.1, V z) := by
      filter_upwards [hlocal] with z hz
      rw [hchart]
      exact hz
    exact hfunc.continuousAt.congr_of_eventuallyEq htarget

/-- The moving physical cutoff is jointly continuous in the source parameter and momentum.
Uniform support inside the centered chart handles its periodization seams. -/
theorem DressedDispersionSourceFamilySmall.physicalCutoff_jointContinuous
    (F : DressedDispersionSourceFamilySmall) :
    Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter z.1)) z.2 := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)
  let localCut : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) → ℂ :=
    fun z => physicalDispersionAdaptedCutoff (P z.1) z.2
  let centerPlus : DressedSourceParameter F.s₀.1 F.bStar → ℝ × ℝ :=
    fun y => physicalDispersionPlusCenter (P y)
  let centerMinus : DressedSourceParameter F.s₀.1 F.bStar → ℝ × ℝ :=
    fun y => physicalDispersionMinusCenter (P y)
  let C := dressedSourceChartControl F.source
  let R := C.matrixBound * F.s₀.1
  have hparam : Continuous F.sourceParameter := by
    apply continuous_induced_rng.mpr
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar => y.1
    exact continuous_subtype_val
  have hcenterPlus : Continuous centerPlus := by
    dsimp [centerPlus, P]
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      Complex.equivRealProd
        (physicalDispersionPlusPoint
          (dressedDispersionSourceFamilySetup F.toSourceFamily
            (F.sourceParameter y)))
    exact Complex.lipschitz_equivRealProd.continuous.comp
      ((dressedDispersionSourceFamily_plusPoint_continuous F.toSourceFamily).comp hparam)
  have hcenterMinus : Continuous centerMinus := by
    have hEq (y : DressedSourceParameter F.s₀.1 F.bStar) :
        centerMinus y = -centerPlus y := by
      simp [centerMinus, centerPlus, P, physicalDispersionMinusCenter,
        physicalDispersionPlusCenter, physicalDispersionPoint,
        physicalDispersionPlusPoint]
    exact (continuous_neg.comp hcenterPlus).congr fun y => (hEq y).symm
  have hlocal : Continuous localCut := by
    dsimp [localCut, P]
    exact Complex.ofRealCLM.continuous.comp F.adaptedCutoff_jointContinuous
  have hRpos : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg C.matrixBound_pos.le F.s₀.property.le
  have hRpi : R < Real.pi := by
    have hs := F.s₀_small.trans
      (dressedDispersionSourceSmallScale_spec F.source).2.1
    have hscale := dressedSourceContinuityEpsilon_support_scale F.source
    have hsPi : F.s₀.1 ≤ Real.pi / (C.matrixBound + 1) := by
      calc
        F.s₀.1 ≤ dressedSourceContinuityEpsilon F.source := hs
        _ ≤ Real.pi / (C.matrixBound + 1) := by simpa [C] using hscale
    have hK : 0 < C.matrixBound := C.matrixBound_pos
    dsimp [R]
    calc
      C.matrixBound * F.s₀.1 ≤
          C.matrixBound * (Real.pi / (C.matrixBound + 1)) :=
        mul_le_mul_of_nonneg_left hsPi hK.le
      _ < Real.pi := by
        have hratio : C.matrixBound / (C.matrixBound + 1) < 1 := by
          apply (div_lt_one₀ (by linarith : 0 < C.matrixBound + 1)).2
          linarith
        calc
          C.matrixBound * (Real.pi / (C.matrixBound + 1)) =
              Real.pi * (C.matrixBound / (C.matrixBound + 1)) := by ring
          _ < Real.pi * 1 := mul_lt_mul_of_pos_left hratio Real.pi_pos
          _ = Real.pi := by ring
  have hzero : ∀ y q, R < momentumNorm q → localCut (y, q) = 0 := by
    intro y q hq
    have hε := dressedSourceContinuityEpsilon_spec F.source
    have hsmall := dressedDispersionSourceSmallScale_spec F.source
    have hsChart : F.s₀.1 ≤ C.scaleBound := by
      calc
        F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
        _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
        _ = C.scaleBound := rfl
    have hbChart : F.bStar ≤ C.scaleBound := by
      calc
        F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
        _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
        _ = C.scaleBound := rfl
    by_contra hnot
    have hlocalne : physicalDispersionAdaptedCutoff (P y) q ≠ 0 := by
      intro hz
      apply hnot
      simp [localCut, hz]
    have hchartCut :
        dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
      have hparent :
          dressedDispersionFamilyAdaptedCutoff F.toSourceFamily.source.chart
            F.toSourceFamily.s₀ (F.sourceParameter y).1 q ≠ 0 := by
        rw [← dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily
          (F.sourceParameter y) q]
        exact hlocalne
      simpa [DressedDispersionSourceFamilySmall.toSourceFamily,
        DressedDispersionSourceFamilySmall.sourceParameter] using hparent
    have hsupport := C.plusSupport F.s₀.1 F.s₀.property hsChart
      F.bStar F.bStar_pos hbChart y.1 y.2 q hchartCut
    have hbound : momentumNorm q ≤ R := by
      simpa [R, C] using hsupport
    exact (not_le_of_gt hq) hbound
  have hplus := continuous_periodizedLocalCorrection_of_support
    centerPlus hcenterPlus localCut hlocal R hRpos hRpi hzero
  have hminus := continuous_periodizedLocalCorrection_of_support
    centerMinus hcenterMinus localCut hlocal R hRpos hRpi hzero
  have hplusReal : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionAdaptedCutoff (P z.1)
        (physicalTorusChartDifference z.2 (centerPlus z.1)) := by
    exact (Complex.continuous_re.comp hplus).congr fun z => by
      simp [localCut]
  have hminusReal : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionAdaptedCutoff (P z.1)
        (physicalTorusChartDifference z.2 (centerMinus z.1)) := by
    exact (Complex.continuous_re.comp hminus).congr fun z => by
      simp [localCut]
  change Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
    physicalDispersionAdaptedCutoff (P z.1)
        (physicalTorusChartDifference z.2 (physicalDispersionPlusCenter (P z.1))) +
      physicalDispersionAdaptedCutoff (P z.1)
        (physicalTorusChartDifference z.2 (physicalDispersionMinusCenter (P z.1)))
  exact hplusReal.add hminusReal

/-- Specializing joint cutoff continuity to a fixed momentum gives parameter continuity. -/
theorem DressedDispersionSourceFamilySmall.physicalCutoff_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (k : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter y)) k := by
  have heval : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (y, k) := continuous_id.prodMk continuous_const
  have hjoint : Continuous fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter z.1)) z.2 :=
    F.physicalCutoff_jointContinuous
  apply continuous_iff_continuousAt.mpr
  intro y
  change ContinuousAt
    (fun y' : DressedSourceParameter F.s₀.1 F.bStar =>
      (fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
        physicalDispersionCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily
            (F.sourceParameter z.1)) z.2) (y', k)) y
  have hAt : ContinuousAt
      (fun z : DressedSourceParameter F.s₀.1 F.bStar × (ℝ × ℝ) =>
        physicalDispersionCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily
            (F.sourceParameter z.1)) z.2) (y, k) := hjoint.continuousAt
  have hevalAt : ContinuousAt
      (fun y' : DressedSourceParameter F.s₀.1 F.bStar => (y', k)) y := heval.continuousAt
  exact hAt.tendsto.comp hevalAt.tendsto

/-- At each fixed momentum, the moving fast covariance is continuous in the bare source
parameter. At bare zeros its source-defined extension is constantly zero. -/
theorem DressedDispersionSourceFamilySmall.movingFastCovariance_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (k : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      movingFastCovarianceSymbol
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter y)) k := by
  let P := fun y : DressedSourceParameter F.s₀.1 F.bStar =>
    dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)
  let μ₀ := F.source.chart.D.μ (physicalPlaneToComplex k)
  have hμ (y : DressedSourceParameter F.s₀.1 F.bStar) : (P y).mu k = μ₀ := by
    change F.toSourceFamily.source.chart.D.μ (physicalPlaneToComplex k) =
      F.source.chart.D.μ (physicalPlaneToComplex k)
    rfl
  have hcut : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionCutoff (P y) k := by
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter y)) k
    exact F.physicalCutoff_parameterContinuous k
  by_cases hzero : μ₀ = 0
  · have hconst (y : DressedSourceParameter F.s₀.1 F.bStar) :
        movingFastCovarianceSymbol (P y) k = 0 := by
      simp [movingFastCovarianceSymbol, hμ y, hzero]
    exact continuous_const.congr fun y => (hconst y).symm
  · have hnum : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        1 - (physicalDispersionCutoff (P y) k : ℂ) := by
      exact continuous_const.sub (Complex.ofRealCLM.continuous.comp hcut)
    have hquot : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        (1 - (physicalDispersionCutoff (P y) k : ℂ)) / μ₀ :=
      hnum.div_const μ₀
    have hformula (y : DressedSourceParameter F.s₀.1 F.bStar) :
        movingFastCovarianceSymbol (P y) k =
          (1 - (physicalDispersionCutoff (P y) k : ℂ)) / μ₀ := by
      have hden : (P y).mu k ≠ 0 := by simpa [hμ y] using hzero
      rw [movingFastCovariance_sourceFormula (P y) k hden]
      rw [hμ y]
    exact hquot.congr fun y => (hformula y).symm

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3SourceWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalScaleClearance
import TiltedIsing.Impl.RG.CoefficientRgMovingCutoffCommonProfile
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledRows
public import TiltedIsing.Impl.RG.CoefficientRgMovingOuterCutoff
public import TiltedIsing.Impl.RG.FirstStepFamilyMovingSupport
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingCutoff
import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledJets
import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynRows
import Mathlib.Tactic

/-! # A fast-row exponent proportional to the square root of the cutoff scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers
open TiltedIsing.Impl.Reference.GMT17NativeShell
open scoped ContDiff BigOperators

/-- A plateau of radius proportional to the common scale and the
corresponding cutoff-jet bound give weighted fast rows at an explicit
rate proportional to the square root of that scale. The proportionality
constant is chosen before the scale and moving family. -/
theorem physicalItem4_movingFastRows_of_commonProfile_at_scaleRate
    (W : CoefficientRgCompactLiquidWeightSet) (χ : ℝ × ℝ → ℝ) (hχ : IsGevreyTwo χ)
    (r₀ M₀ : ℝ) (hr₀ : 0 < r₀) (hM₀ : 0 < M₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ {ι : Type*} {w : ι → LiquidHoneycombWeights}
        (F : ι → DressedDispersionSourceFastFamily) (s : {x : ℝ // 0 < x}),
        s.val ≤ 1 → r₀ * s.val ≤ 1 →
        CoefficientRgFastPlateauUniformInputs W w F (r₀ * s.val) →
        (∀ i, (F i).source.chart.chi = χ) →
        (∀ i, 2 * (dressedSourceChartControl (F i).source).matrixBound /
          (F i).s₀.val ≤ M₀ / s.val) →
        ∃ (G : ℝ) (k : ℤ × ℤ → ℝ), 0 < G ∧ (∀ x, 0 ≤ k x) ∧
          Summable (fun x => firstIntegrationTreeSpatialWeight (a₀ * Real.sqrt s.val) x * k x) ∧
          (∑' x, firstIntegrationTreeSpatialWeight (a₀ * Real.sqrt s.val) x * k x) ≤ G ∧
          ∀ i (y : DressedSourceParameter (F i).s₀.val (F i).bStar),
            (∀ x, ‖dressedSourceFastSpatialMatrixElement (F i) y x‖ ≤ k x) ∧
            (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
              ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement (F i) y
                (fatPatternSymbolNeighbor x r)‖ ≤ k x)
    := by
  obtain ⟨c, hc, hClearance⟩ := physicalItem4_bareSymbol_scaleClearance W
  obtain ⟨M, G, hM, hG, hJets⟩ := coefficientRgMovingFastCovariance_jets_of_clearance
  obtain ⟨C, R, hC, hR, hCut⟩ := coefficientRgMovingCutoff_GevreyTwo_of_commonProfile χ hχ
  let Y := 2 * max (R * (M₀ + 1)) (4 * G * (1 + (c * r₀)⁻¹ * M))
  have hY : 0 < Y := mul_pos (by norm_num)
    ((mul_pos hR (by positivity : 0 < M₀ + 1)).trans_le (le_max_left _ _))
  let a₀ := ((Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * Y)) / 2
  have ha₀ : 0 < a₀ := by dsimp only [a₀]; positivity
  refine ⟨a₀, ha₀, ?_⟩
  intro ι w F s hs₁ hr₀s hPlateau hProfile hMatrix
  have hs := s.property
  let δ := (c * r₀) * s.val
  let B := R * (M₀ / s.val + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hLower (i : ι) (k : ℝ × ℝ) (hk : k ∈ physicalMomentumFundamentalSquare)
      (hp : r₀ * s.val ≤ momentumNorm (k - liquidRootPlus (w i)))
      (hm : r₀ * s.val ≤ momentumNorm (k - liquidRootMinus (w i))) :
      δ ≤ ‖kasteleynSymbol (w i) k‖ := by
    rw [show δ = c * (r₀ * s.val) by dsimp only [δ]; ring]
    exact hClearance (r₀ * s.val) hPlateau.radius_pos hr₀s (w i) (hPlateau.weight_mem i) k
      (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk) hp hm
  obtain ⟨hSmooth, hCutJets⟩ := hCut F (div_nonneg hM₀.le s.property.le) hProfile hMatrix
  have hJet := hJets hPlateau hδ hC hB hLower hSmooth hCutJets
  have hYBound : 2 * max B (4 * G * (1 + δ⁻¹ * M)) ≤ Y / s.val := by
    apply (le_div_iff₀ s.property).mpr
    rw [mul_assoc, max_mul_of_nonneg _ _ s.property.le]
    apply mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (by norm_num)
    · calc
        _ = R * (M₀ + s.val) := by dsimp only [B]; field_simp [hs.ne']
        _ ≤ R * (M₀ + 1) := by gcongr
    · calc
        _ = 4 * G * (s.val + (c * r₀)⁻¹ * M) := by
          dsimp only [δ]
          rw [mul_inv_rev]
          field_simp [hs.ne', hc.ne', hr₀.ne']
          <;> ring
        _ ≤ 4 * G * (1 + (c * r₀)⁻¹ * M) := by gcongr
  let A := (1 + C) * δ⁻¹
  have hA : 0 < A := by dsimp only [A]; positivity
  let d := (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * (Y / s.val))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hDecay (i : ι) := movingFastCovariance_decay_of_coordinateJets (F i) hA (div_pos hY s.property)
    (fun y k hk a b => (hJet i y k hk a b).trans (by gcongr))
  obtain ⟨G', k, hG', hk₀, hSum, hMass, hRows⟩ :=
    coefficientRgMovingFastRows_of_decay F hA hd hDecay
  have hdEq : d / 2 = a₀ * Real.sqrt s.val := by
    unfold d a₀
    rw [← mul_div_assoc, Real.sqrt_div (by positivity : 0 ≤ Real.sqrt 2 * Y)]
    have hSqrt : Real.sqrt s.val ≠ 0 := (Real.sqrt_pos.2 s.property).ne'
    have hY' : Real.sqrt (Real.sqrt 2 * Y) ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [hdEq] at hSum hMass
  exact ⟨G', k, hG', hk₀, hSum, hMass, hRows⟩

/-- The physical Kasteleyn moving families at fixed common scales admit shared Gram and weighted
row reserves (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). Both bounds use the same witnesses,
cutoffs and fast covariance. The same witness meets the exact-zero and outer-chart bounds. The weighted
row exponent is fixed in units of the square root of the common scale. -/
theorem physicalItem4_kasteleynMovingFastRowsC3_at_scaleRate (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ ε A a₀ : ℝ, 0 < ε ∧ 0 < A ∧ 0 < a₀ ∧ ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (B G : ℝ) (row : ℤ × ℤ → ℝ), 0 < B ∧ 0 < G ∧
        (∀ x, 0 ≤ row x) ∧ Summable (fun x => firstIntegrationTreeSpatialWeight (a₀ * Real.sqrt s.val) x * row x) ∧
        (∑' x, firstIntegrationTreeSpatialWeight (a₀ * Real.sqrt s.val) x * row x) ≤ G ∧
        ∀ w ∈ W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceDataC3 w),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWithC3 w Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWithC3 w Wt),
            let F := kasteleynMovingFastFamilyC3 w Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            firstStepFamilyMovingSupportConstant F.source = A ∧
            (∀ y k, k ∈ physicalMomentumFundamentalSquare →
              ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ B) ∧
            ∀ y : DressedSourceParameter s.val b,
              (∀ x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ row x) ∧
              (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
                ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement F y
                  (fatPatternSymbolNeighbor x r)‖ ≤ row x) := by
  classical
  rcases W.weights.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ _ _ =>
      ⟨1, 1, (fun _ => 0), one_pos, one_pos, by simp, by simp, by simp, by simp [hempty]⟩⟩
  obtain ⟨_, δ, _, _, _, hδ, _, _, hW⟩ :=
    kasteleynDressedSourceWitnessC3_uniform W
  choose Wt hscale hmat hbranch hpoint hpointScale hsep hamp hgev hchart using
    fun (w : W.weights) => hW w w.property
  let i₀ : W.weights := ⟨w₀, hw₀⟩
  let S (w : W.weights) : DressedSourceWitnessedData := kasteleynDressedDispersionSourceWithC3 w (Wt w)
  let source := S i₀
  let ε := min (dressedSourceFastScale source)
    (min (dressedDispersionFamilyExactZeroScale source) (coefficientRgMovingOuterScaleLimit source))
  have hε : 0 < ε := lt_min (dressedSourceFastScale_spec source).1
    (lt_min (dressedDispersionFamilyExactZeroScale_pos source)
      (coefficientRgMovingOuterScaleLimit_pos source))
  have hscales (i : W.weights) :
      dressedSourceFastScale (S i) = dressedSourceFastScale source ∧
      dressedDispersionFamilyNodeScale (S i) = dressedDispersionFamilyNodeScale source ∧
      dressedDispersionFamilyExactZeroScale (S i) = dressedDispersionFamilyExactZeroScale source :=
    dressedSourceScales_congr (B₁ := S i) (B₂ := source)
      ((hscale i).trans (hscale i₀).symm) ((hmat i).trans (hmat i₀).symm)
      ((hbranch i).trans (hbranch i₀).symm) ((hpoint i).trans (hpoint i₀).symm)
      ((hpointScale i).trans (hpointScale i₀).symm) ((hsep i).trans (hsep i₀).symm)
      ((hamp i).trans (hamp i₀).symm) ((hgev i).trans (hgev i₀).symm)
  have houter (i : W.weights) :
      coefficientRgMovingOuterScaleLimit (S i) = coefficientRgMovingOuterScaleLimit source := by
    simp only [coefficientRgMovingOuterScaleLimit, dressedSourceBareZeroSeparation,
      dressedSourceChartControl, source, S]
    change min 1 ((Wt i).separation / 8) / (16 * (1 + 8 * (Wt i).chart.matrixBound)) =
      min 1 ((Wt i₀).separation / 8) / (16 * (1 + 8 * (Wt i₀).chart.matrixBound))
    rw [hsep i, hsep i₀, hmat i, hmat i₀]
  let support := firstStepFamilyMovingSupportConstant source
  let M := (Wt i₀).chart.matrixBound
  have hM := (Wt i₀).chart.matrixBound_pos
  let r₀ := min 1 (min ((16 * M)⁻¹) (δ / 8))
  have hr₀ : 0 < r₀ := lt_min one_pos (lt_min (inv_pos.mpr (by positivity)) (by positivity))
  obtain ⟨a₀, ha₀, hRows⟩ := physicalItem4_movingFastRows_of_commonProfile_at_scaleRate W unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey r₀ (2 * M)
    hr₀ (by positivity)
  refine ⟨min ε 1, support, a₀, lt_min hε one_pos, firstStepFamilyMovingSupportConstant_pos _, ha₀,
    fun s hs b hb hbε => ?_⟩
  have hScale := hs.trans (min_le_left _ _)
  have hParam := hbε.trans (min_le_left _ _)
  have hs₁ := hs.trans (min_le_right _ _)
  have hs' (i : W.weights) : s.val ≤ dressedSourceFastScale (S i) := by
    rw [(hscales i).1]
    exact hScale.trans (min_le_left _ _)
  have hb' (i : W.weights) : b ≤ dressedSourceFastScale (S i) := by
    rw [(hscales i).1]
    exact hParam.trans (min_le_left _ _)
  let Fast (i : W.weights) := kasteleynMovingFastFamilyC3 i (Wt i) s b hb (hs' i) (hb' i)
  let r := r₀ * s.val
  have hr : 0 < r := mul_pos hr₀ s.property
  have hr₁ : r ≤ 1 := (mul_le_of_le_one_right hr₀.le hs₁).trans (min_le_left _ _)
  have h : CoefficientRgFastPlateauUniformInputs W Subtype.val Fast r := by
    refine ⟨hr, Subtype.property, ?_, ?_, ?_, ?_⟩
    · intro i y k
      exact congrFun (show (sourceFastSetup (Fast i) y).mu = kasteleynSymbol i from
        funext (kasteleynBareDispersion_plane i)) k
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 0) = liquidRootPlus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 1) = liquidRootMinus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change r ≤ min (s.val / (16 * (Wt i).chart.matrixBound)) ((Wt i).chart.fixedChartRadius / 2)
      rw [hmat i, ← hmat i₀, hchart i]
      refine le_min ?_ ?_
      · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          s.property.le).trans_eq (by dsimp only [M]; rw [div_eq_inv_mul])
      · exact ((mul_le_of_le_one_right hr₀.le hs₁).trans
          ((min_le_right _ _).trans (min_le_right _ _))).trans_eq (by ring)
  obtain ⟨B, hB, hbound⟩ := coefficientRgMovingFastCovariance_uniformBound_of_plateauInputs h
  obtain ⟨G, row, hG, hnn, hsum, hmass, hrow⟩ :=
    hRows Fast s hs₁ hr₁ h (fun _ => rfl) (fun i => by
      change 2 * (Wt i).chart.matrixBound / s.val ≤ 2 * M / s.val
      dsimp only [M]
      rw [hmat i, hmat i₀])
  refine ⟨B, G, row, hB, hG, hnn, hsum, hmass, fun w hw => ?_⟩
  let i : W.weights := ⟨w, hw⟩
  have hεzero : ε ≤ dressedDispersionFamilyExactZeroScale source :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsZero : s.val ≤ dressedDispersionFamilyExactZeroScale (S i) :=
    (hscales i).2.2.symm ▸ hScale.trans hεzero
  have hbZero : b ≤ dressedDispersionFamilyExactZeroScale (S i) :=
    (hscales i).2.2.symm ▸ hParam.trans hεzero
  have hsOuter : s.val ≤ coefficientRgMovingOuterScaleLimit (S i) :=
    (houter i).symm ▸ hScale.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Wt i, hs' i, hb' i, hsZero, hbZero, hsOuter, ?_, ?_, hrow i⟩
  · change (Wt i).chart.matrixBound + (Wt i).point.pointBound =
      (Wt i₀).chart.matrixBound + (Wt i₀).point.pointBound
    rw [hmat i, hmat i₀, hpoint i, hpoint i₀]
  · intro y k hk
    exact hbound i y k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk)

end TiltedIsing.Impl.RG.Packet3

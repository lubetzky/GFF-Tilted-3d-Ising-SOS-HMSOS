-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroWeightChart
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeGlobalZeros
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # The prescribed point in the canonical inverse chart -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Transfer

private theorem kasteleynFixedZero_inverseRadius_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ W.weights,
      R ≤ physicalParameterInverseRadius (kasteleynBareDispersion w) (kasteleynFamilyPoint w 0) := by
  obtain ⟨d, hd, hdet⟩ := kasteleynFamily_base_det_uniform W
  let N := 4 * (1 : ℝ) / d
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨min 1 (1 / (2 * N * 2)), lt_min one_pos (by positivity), ?_⟩
  intro w hw
  have hp := (kasteleynFamilyChart w).simpleZero 0
  have hInv : physicalParameterInverseNorm (kasteleynBareDispersion w) (kasteleynFamilyPoint w 0)
      ≤ N :=
    physicalParameterInverseNorm_le_of_det hp (kasteleynBareGradientCoordinates_norm_le w _)
      hd (hdet w hw)
  apply physicalParameterInverseRadius_ge_of_lipschitz hp hInv (by norm_num : (0 : ℝ) < 2)
  intro z
  change ‖fderiv ℝ (kasteleynBareDispersion w).μ z -
    fderiv ℝ (kasteleynBareDispersion w).μ (kasteleynFamilyPoint w 0)‖ ≤ _
  rw [kasteleynBareDispersion_fderiv, kasteleynBareDispersion_fderiv]
  exact kasteleynBareDifferential_sub_norm_le w _ _

private theorem fixedZeroChart_image (K : Set OpenDensitySimplex) (hK : IsCompact K) (r : ℝ)
    (W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights)
    (hc : Continuous fun t => coefficientRgLiquidWeightCoordinates (W t)) :
    IsCompact (coefficientRgLiquidWeightCoordinates '' range W) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  rw [← range_comp]
  exact isCompact_range hc

private theorem fixedZeroChart_point_continuous (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (r : ℝ) (W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights)
    (hc : Continuous fun t => coefficientRgLiquidWeightCoordinates (W t)) :
    Continuous fun t => kasteleynFamilyPoint (W t) 0 := by
  let U : CoefficientRgCompactLiquidWeightSet := ⟨range W, fixedZeroChart_image K hK r W hc⟩
  have hm : MapsTo (fun t => coefficientRgLiquidWeightCoordinates (W t)) univ
      (coefficientRgLiquidWeightCoordinates '' U.weights) :=
    fun t _ => ⟨W t, mem_range_self t, rfl⟩
  have h₁ := continuousOn_univ.mp ((kasteleynCoordinateAngle₁_continuousOn U).comp hc.continuousOn hm)
  have h₂ := continuousOn_univ.mp ((kasteleynCoordinateAngle₂_continuousOn U).comp hc.continuousOn hm)
  simp only [Function.comp_def, kasteleynCoordinateAngle₁_coordinates,
    kasteleynCoordinateAngle₂_coordinates] at h₁ h₂
  have hn : Continuous (fun t => -liquidRootAngle₂ (W t)) := h₂.neg
  have hsum : Continuous (fun t =>
      (liquidRootAngle₁ (W t) : ℂ) + ((-liquidRootAngle₂ (W t) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp h₁).add
      ((Complex.continuous_ofReal.comp hn).mul continuous_const)
  simpa only [kasteleynFamilyPoint, ite_eq_left rfl, ite_true, liquidRootPlus, physicalPlaneToComplex]
    using hsum

private theorem fixedZeroChart_target_continuous :
    Continuous (fun ρ : OpenDensitySimplex =>
      physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ)) := by
  have hd (i : Fin 3) : Continuous (fun ρ : OpenDensitySimplex => ρ.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have h₁ : Continuous (fun ρ : OpenDensitySimplex => Real.pi * (1 - ρ.val 0)) :=
    continuous_const.mul (continuous_const.sub (hd 0))
  have h₂ : Continuous (fun ρ : OpenDensitySimplex => -Real.pi * (1 - ρ.val 1)) :=
    continuous_const.mul (continuous_const.sub (hd 1))
  exact (Complex.continuous_ofReal.comp h₁).add
    ((Complex.continuous_ofReal.comp h₂).mul continuous_const)

private theorem fixedZeroChart_point_mem_uniform (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (r : ℝ) (hr : 0 < r) (W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights)
    (hc : Continuous fun t => coefficientRgLiquidWeightCoordinates (W t))
    (hzero : ∀ ρ : K, W (ρ, ⟨0, Metric.mem_closedBall_self hr.le⟩) =
        coefficientRgOrientedFreeWeights ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, ‖(t.2 : ℂ)‖ ≤ ε →
      physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1) ∈
        Metric.ball (kasteleynFamilyPoint (W t) 0)
          (physicalParameterInverseRadius (kasteleynBareDispersion (W t))
            (kasteleynFamilyPoint (W t) 0)) := by
  let U : CoefficientRgCompactLiquidWeightSet := ⟨range W, fixedZeroChart_image K hK r W hc⟩
  obtain ⟨R, hR, hrad⟩ := kasteleynFixedZero_inverseRadius_uniform U
  let z : Metric.closedBall (0 : ℂ) r := ⟨0, Metric.mem_closedBall_self hr.le⟩
  let f (t : K × Metric.closedBall (0 : ℂ) r) :=
    dist (physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1))
      (kasteleynFamilyPoint (W t) 0)
  have hf : Continuous f :=
    (fixedZeroChart_target_continuous.comp (continuous_subtype_val.comp continuous_fst)).dist
      (fixedZeroChart_point_continuous K hK r W hc)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hsub : (univ : Set K) ×ˢ {z} ⊆ {t | f t < R} := by
    rintro ⟨ρ, t⟩ ⟨_, ht⟩
    change t ∈ ({z} : Set (Metric.closedBall (0 : ℂ) r)) at ht
    rw [mem_singleton_iff] at ht
    subst t
    change dist _ (kasteleynFamilyPoint (W (ρ, z)) 0) < R
    rw [hzero ρ]
    simpa only [kasteleynFamilyPoint, ite_eq_left rfl, ite_true, (coefficientRgOrientedFreeWeights_roots ρ).1,
      dist_self] using hR
  obtain ⟨A, B, _, hB, hA, hzB, hAB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton
      (isOpen_lt hf continuous_const) hsub
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hzB (mem_singleton z)))
  refine ⟨ε / 2, by positivity, ?_⟩
  intro t ht
  have htB : t.2 ∈ B := by
    apply hεB
    apply Metric.mem_ball.mpr
    change dist (t.2 : ℂ) 0 < ε
    rw [dist_zero_right]
    exact ht.trans_lt (by linarith)
  exact Metric.mem_ball.mpr ((hAB ⟨hA (mem_univ t.1), htB⟩).trans_le
    (hrad (W t) (mem_range_self t)))

/-- The compact moving-weight chart puts the prescribed point in the
actual canonical inverse branch. For every common cutoff and chart
parameter with `s₀ y₀` in the small ball, the physical setup has
`p(y)=p(ρ)` and its differential is the bare differential there
minus `y₁` (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZeroPhysicalChart_of_isCompact
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ (r : ℝ) (hr : 0 < r),
      ∃ W : K × Metric.closedBall (0 : ℂ) r → LiquidHoneycombWeights,
        Continuous (fun t => coefficientRgLiquidWeightCoordinates (W t)) ∧
        (∀ ρ : K, W (ρ, ⟨0, Metric.mem_closedBall_self hr.le⟩) =
          coefficientRgOrientedFreeWeights ρ) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ t, ‖(t.2 : ℂ)‖ ≤ ε →
          ∀ (s : {u : ℝ // 0 < u}) (y : PhysicalChartParameter), (s.val : ℂ) * y.1 = t.2 →
          let F := kasteleynDressedDispersionSourceData (W t)
          ∃ hy : y ∈ physicalParameterChartDomain F.chart.D (F.chart.p 0)
            (F.chart.simpleZero 0) s,
            let P := dressedSourceSetupAt F s y hy
            let p := physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1)
            physicalDispersionPlusPoint P = p ∧
              physicalDispersionLinearCoefficient P = bareGradientCoordinates F.chart.D p - y.2 := by
  obtain ⟨r, hr, W, hc, hzero, heval⟩ := coefficientRgFixedZeroWeightChart_of_isCompact K hK
  obtain ⟨ε, hε, hmem⟩ := fixedZeroChart_point_mem_uniform K hK r hr W hc hzero
  refine ⟨r, hr, W, hc, hzero, ε, hε, ?_⟩
  intro t ht s y hy0 F
  let D := F.chart.D
  let p₀ := F.chart.p 0
  let p := physicalPlaneToComplex (coefficientRgOrientedFermiMomentum t.1)
  let I := physicalParameterLocalInverseData D p₀ (F.chart.simpleZero 0)
  have hp : p ∈ I.U := hmem t ht
  have hval : D.μ p = (s.val : ℂ) * y.1 := by
    rw [hy0]
    exact (kasteleynBareDispersion_plane (W t) _).trans (heval t)
  have hy : y ∈ physicalParameterChartDomain D p₀ (F.chart.simpleZero 0) s :=
    ⟨p, hp, hval⟩
  have hpos : I.π ((s.val : ℂ) * y.1) = p := hval ▸ I.leftInverse p hp
  refine ⟨hy, hpos, ?_⟩
  change bareGradientCoordinates D (I.π ((s.val : ℂ) * y.1)) - y.2 = _
  rw [hpos]

private theorem fixedZeroMomentum_abs_lt_pi (ρ : OpenDensitySimplex) :
    let p := coefficientRgOrientedFermiMomentum ρ
    |p.1| < Real.pi ∧ |p.2| < Real.pi := by
  intro p
  have h (i : Fin 3) : 0 < Real.pi * (1 - ρ.val i) ∧ Real.pi * (1 - ρ.val i) < Real.pi := by
    refine ⟨mul_pos Real.pi_pos (sub_pos.mpr (openDensitySimplex_lt_one ρ i)), ?_⟩
    calc
      Real.pi * (1 - ρ.val i) < Real.pi * 1 :=
        mul_lt_mul_of_pos_left (by linarith [ρ.property.1 i]) Real.pi_pos
      _ = _ := mul_one _
  change |Real.pi * (1 - ρ.val 0)| < Real.pi ∧ |-Real.pi * (1 - ρ.val 1)| < Real.pi
  rw [abs_of_pos (h 0).1, neg_mul, abs_neg, abs_of_pos (h 1).1]
  exact ⟨(h 0).2, (h 1).2⟩

private theorem fixedZeroPeriod_eq_zero {x y : ℝ} (hx : |x| < Real.pi)
    (hy : y ∈ Icc (-Real.pi) Real.pi) (m : ℤ) (h : y = x + 2 * Real.pi * (m : ℝ)) :
    m = 0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hm | hm
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have hb := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [(abs_lt.mp hx).2, hy.1]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hb := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [(abs_lt.mp hx).1, hy.2]

private theorem fixedZeroTranslate_eq_of_mem_square {p k : ℝ × ℝ}
    (hp : |p.1| < Real.pi ∧ |p.2| < Real.pi) (hk : k ∈ momentumSquare)
    (m n : ℤ) (h : k = p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) : k = p := by
  have h₁ : k.1 = p.1 + 2 * Real.pi * (m : ℝ) := congrArg Prod.fst h
  have h₂ : k.2 = p.2 + 2 * Real.pi * (n : ℝ) := congrArg Prod.snd h
  rw [fixedZeroPeriod_eq_zero hp.1 hk.1 m h₁, fixedZeroPeriod_eq_zero hp.2 hk.2 n h₂] at h
  have hzero : ((0, 0) : ℝ × ℝ) = 0 := rfl
  simpa [hzero] using h

/-- The exact-zero family, evaluated at a chart point whose canonical
inverse is the prescribed momentum, has precisely the two prescribed
zeros on the momentum square. This supplies the zero-set clause of
`CoefficientRgTunedOutput` for that same family (eq. (5.52) [`eq:fixed-zero-tuning`]). -/
theorem coefficientRgFixedZero_zeroSet_of_exactZeroFamily
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.val F.bStar) (ρ : OpenDensitySimplex)
    (hp : physicalDispersionPlusPoint (F.physicalSetup y) =
      physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ)) :
    ∀ k ∈ momentumSquare,
      physicalDressedDispersion (F.physicalSetup y) k = 0 ↔
        k = coefficientRgOrientedFermiMomentum ρ ∨
        k = -coefficientRgOrientedFermiMomentum ρ := by
  let P := F.physicalSetup y
  let p := coefficientRgOrientedFermiMomentum ρ
  have hplus : physicalDispersionPlusCenter P = p := by
    simp [physicalDispersionPlusCenter, physicalDispersionPoint, P, hp, physicalPlaneToComplex, p]
  have hminus : physicalDispersionMinusCenter P = -p := by
    apply Prod.ext <;>
      simp [physicalDispersionMinusCenter, physicalDispersionPoint, P, hp, physicalPlaneToComplex, p]
  intro k hk
  rw [F.zeroSet_on_torus y k, hplus, hminus]
  constructor
  · rintro (⟨m, n, h⟩ | ⟨m, n, h⟩)
    · exact Or.inl (fixedZeroTranslate_eq_of_mem_square (fixedZeroMomentum_abs_lt_pi ρ) hk m n h)
    · have hn : |(-p).1| < Real.pi ∧ |(-p).2| < Real.pi := by
        simpa using fixedZeroMomentum_abs_lt_pi ρ
      exact Or.inr (fixedZeroTranslate_eq_of_mem_square hn hk m n h)
  · have hzero : ((0, 0) : ℝ × ℝ) = 0 := rfl
    rintro (rfl | rfl)
    · exact Or.inl ⟨0, 0, by simp [hzero, p]⟩
    · exact Or.inr ⟨0, 0, by simp [hzero, p]⟩

end TiltedIsing.Impl.RG

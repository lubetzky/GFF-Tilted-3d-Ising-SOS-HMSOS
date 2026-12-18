-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingMatchedSmoothQuadrature
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog

/-! # Bulk density of the smooth normalization terms -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Metric Set
open scoped ENNReal

/-- The integral of one smooth normalization logarithm has size bounded by
the running ratio times the area of the remaining cutoff (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The Haar measure here has mass `(2π)^2`. -/
theorem lastMode_smoothGridLog_integral_le
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℝ) (hz : |z| ≤ 1 / 2)
    (p : FourierTorus) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ‖∫ k : FourierTorus, lastModeGridSmoothLog D z j (lastModeCenteredMomentum (k - p))‖ ≤
      8 * |z| * (2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j)^2 := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let r := 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j
  let f (k : FourierTorus) := lastModeGridSmoothLog D z j (lastModeCenteredMomentum (k - p))
  have hr : 0 ≤ r := by
    dsimp [r, infraredScale]
    positivity [D.shell.dStar.property]
  have hbound (k : FourierTorus) : ‖f k‖ ≤ 2 * |z| := by
    let χ := adaptedInfraredCutoff D j (lastModeCenteredMomentum (k - p))
    have hχ := lastMode_adaptedCutoff_bounds D j (lastModeCenteredMomentum (k - p))
    have hu : ‖(z : ℂ) * (χ : ℂ)‖ ≤ |z| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hχ.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hχ.2.1
    have h := witnessLog_one_add_sub_le (u := (z : ℂ) * (χ : ℂ)) (v := 0)
      (hu.trans hz) (by norm_num)
    simp only [add_zero, Complex.log_one, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hzero (k : FourierTorus) (hk : k ∉ closedBall p r) : f k = 0 := by
    have hd : r < dist k p := lt_of_not_ge (fun h => hk (mem_closedBall.mpr h))
    have hq : r < ‖lastModeCenteredMomentum (k - p)‖ := by
      rwa [lastModeCenteredMomentum_norm_sub]
    have hχ := (lastMode_adaptedCutoff_bounds D j (lastModeCenteredMomentum (k - p))).2.2 hq
    simp [f, lastModeGridSmoothLog, hχ]
  have hvol : volume.real (closedBall p r) = (min (2 * Real.pi) (2*r))^2 := by
    rw [← closedBall_prod_same, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
      AddCircle.volume_closedBall, AddCircle.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (le_min (by positivity) (by positivity)), ← pow_two]
  have hfinite : (volume : Measure FourierTorus) (closedBall p r) < ∞ := measure_lt_top _ _
  change ‖∫ k, f k‖ ≤ 8 * |z| * r^2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  calc
    _ ≤ 2 * |z| * volume.real (closedBall p r) :=
      norm_setIntegral_le_of_norm_le_const hfinite (fun k _ => hbound k)
    _ ≤ 2 * |z| * (2*r)^2 := by
      rw [hvol]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_min (by positivity) (by positivity)) (min_le_right _ _) 2)
        (by positivity)
    _ = _ := by ring

/-- The smooth normalization has an absolutely summable bulk density.
Its omitted density from scale `J` onwards is bounded by the square of
the stopping scale. Multiplication by the volume gives a bounded
contribution whenever the volume and stopping scale satisfy the
finite-volume hypotheses (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_smoothGridLog_bulkTail_le
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hz : ∀ j, |z j| ≤ ε) (J : ℕ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let density j := ∑ ν : Fin 2, ∫ k : FourierTorus,
      lastModeGridSmoothLog D (z j) j
        (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
    Summable (fun j => ‖density j‖) ∧
      ‖∑' l, density (J + l)‖ ≤
        (64 * ε * ‖D.A.symm.toContinuousLinearMap‖^2) *
          (infraredScale D.shell J)^2 * (4 / 3) := by
  intro density
  let Q := 64 * ε * ‖D.A.symm.toContinuousLinearMap‖^2
  let s := infraredScale D.shell
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hbound (j : ℕ) : ‖density j‖ ≤ Q * (s j)^2 := by
    calc
      _ ≤ ∑ ν : Fin 2, 8 * ε * (2 * ‖D.A.symm.toContinuousLinearMap‖ * s j)^2 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ =>
          (lastMode_smoothGridLog_integral_le D j (z j) ((hz j).trans hε')
            (rgFourierProjection (D.shell.p ν))).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz j) (by norm_num))
                (sq_nonneg _)))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        dsimp [Q]
        ring
  have hpow (j l : ℕ) : (s (j + l))^2 = (s j)^2 * (1/4 : ℝ)^l := by
    have he : s (j + l) = s j / (2 : ℝ)^l := by
      simp only [s, infraredScale, pow_add, div_div]
    rw [he, div_pow, div_eq_mul_inv, ← pow_mul, mul_comm l 2, pow_mul, ← inv_pow]
    norm_num
  have hsummable (j : ℕ) : Summable (fun l => Q * (s (j + l))^2) := by
    simp_rw [hpow j, ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).mul_left _
  have htail := (hsummable J).of_nonneg_of_le (fun l => norm_nonneg (density (J+l)))
    (fun l => hbound (J+l))
  refine ⟨(hsummable 0).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun l => by simpa only [zero_add] using hbound l), ?_⟩
  calc
    _ ≤ ∑' l, ‖density (J + l)‖ := norm_tsum_le_tsum_norm htail
    _ ≤ ∑' l, Q * (s (J + l))^2 :=
      htail.tsum_le_tsum (fun l => hbound (J+l)) (hsummable J)
    _ = _ := by
      simp_rw [hpow J, ← mul_assoc, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
      norm_num [Q, s]

/-- The smooth part of the actual stopped Gaussian logarithm differs from
the volume times its infinite bulk density by order `δ^2`. The
density is determined by the matched history before choosing the torus or
twist. The proof uses summable polynomial cell errors on the finite prefix
and an absolute area bound on the omitted terms (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.smoothGridLog_bulkError_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) (H b Vcap Scap : ℝ)
    (hH : 0 < H) (hb : 0 < b) (hVcap : 0 ≤ Vcap) :
    ∃ K > 0, ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape) (y : Fin 3 → ℂ) (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
        (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
        b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
        (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ Scap →
        ∀ E : ℝ, 0 ≤ E → E * δ ^ 2 ≤ 1 / 2 →
        (∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ E * δ ^ 2) →
        let Γ := torusFirstStepModePeriodLattice T
        let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
        let Z := M.bulk.referenceNormalization
        let z j := Z (j + 1) / Z j - 1
        letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
        let density j := ∑ ν : Fin 2, ∫ k : FourierTorus,
          lastModeGridSmoothLog M.infrared (z j) j
            (lastModeCenteredMomentum (k - rgFourierProjection (M.infrared.shell.p ν)))
        ‖(∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
            lastModeGridSmoothLog M.infrared (z j) j (finiteVolumeBBFGridMomentum Γ τ k)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
            (∑' j, density j)‖ ≤ K * E * δ ^ 2 := by
  obtain ⟨K, hK, hgrid⟩ := LastModeMatchedDispersion.smoothGridLog_sumError_le_of_matchedFamily F H b hH hb
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hI : 0 < I :=
    mul_pos (by norm_num) (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall))
  let L := Vcap / (2 * Real.pi)^2 * (64 * I^2 * (4/3)) * Scap^2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨K + L, add_pos_of_pos_of_nonneg hK hL, ?_⟩
  intro a β w Dk δ M hP hχ T y S hshape hN hvol hlo hhi E hE ht hz Γ τ Z z density
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let V : ℝ := rgTorusVolume T
  let pref : ℝ := V / (2 * Real.pi)^2
  have hpref : 0 ≤ pref := by dsimp [pref, V]; positivity
  let gridSum := ∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
    lastModeGridSmoothLog M.infrared (z j) j (finiteVolumeBBFGridMomentum Γ τ k)
  have hhead : ‖gridSum - (pref : ℂ) * ∑ j ∈ Finset.range S.J, density j‖ ≤ K * E * δ ^ 2 :=
    hgrid a M hP hχ T y S hshape hN hlo E hE ht (fun j _ => hz j)
  have hz' (j : ℕ) : |z j| ≤ E * δ^2 := by
    have heq : (z j : ℂ) = M.torusHistory.z (j + 1) := by
      change (↑(Z (j + 1) / Z j - 1) : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
      push_cast
      rfl
    simpa only [← heq, Complex.norm_real, Real.norm_eq_abs] using hz j
  obtain ⟨hbulk, htail⟩ := lastMode_smoothGridLog_bulkTail_le M.infrared z (E*δ^2)
    (mul_nonneg hE (sq_nonneg _)) ht hz' S.J
  have hAnorm : ‖M.infrared.A.symm.toContinuousLinearMap‖ ≤ I := by
    have hAeq := lastMode_matchedAdaptedCoordinateEquiv_eq F a M hP
    rw [hAeq]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  let s := infraredScale M.infrared.shell S.J
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hNs : 0 ≤ (T.scale : ℝ) * s := by positivity
  have htail' : ‖(pref : ℂ) * (∑' l, density (S.J + l))‖ ≤ L * E * δ^2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref]
    calc
      _ ≤ (V / (2 * Real.pi)^2) *
          ((64 * (E*δ^2) * ‖M.infrared.A.symm.toContinuousLinearMap‖^2) * s^2 * (4/3)) :=
        mul_le_mul_of_nonneg_left htail hpref
      _ ≤ (Vcap * (T.scale : ℝ)^2 / (2 * Real.pi)^2) *
          ((64 * (E*δ^2) * I^2) * s^2 * (4/3)) := by gcongr
      _ = (Vcap / (2 * Real.pi)^2 * (64 * I^2 * (4/3)) * E * δ^2) *
          ((T.scale : ℝ) * s)^2 := by ring
      _ ≤ L * E * δ^2 := by
        apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNs hhi 2)
          (by positivity)).trans_eq
        dsimp [L]
        ring
  have hsplit : (∑ j ∈ Finset.range S.J, density j) + (∑' l, density (S.J + l)) =
      ∑' j, density j := by
    simpa only [add_comm S.J] using hbulk.of_norm.sum_add_tsum_nat_add S.J
  change ‖gridSum - (pref : ℂ) * (∑' j, density j)‖ ≤ _
  rw [← hsplit, mul_add, ← sub_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hhead htail').trans_eq (by ring))

end TiltedIsing.Impl.Transfer

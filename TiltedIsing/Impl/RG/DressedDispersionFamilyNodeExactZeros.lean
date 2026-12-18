-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeZeros
public import TiltedIsing.Impl.RG.DressedDispersionSourceTaylorBounds

import Mathlib.Tactic

/-! # Exact zeros of the moving dressed dispersion

The transition region is controlled by the bare quadratic Taylor error and the small affine
compensating jet (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

private theorem physicalChartParameterNorm_component_bounds_node
    (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y ∧
      ‖y.2.1‖ ≤ physicalChartParameterNorm y ∧
      ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
  have h0 : ‖y.1‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    have hs : ‖y.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]
    calc
      ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs
  have h1 : ‖y.2.1‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    have hs : ‖y.2.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]
    calc
      ‖y.2.1‖ = Real.sqrt (‖y.2.1‖ ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs
  have h2 : ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
    unfold physicalChartParameterNorm
    have hs : ‖y.2.2‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]
    calc
      ‖y.2.2‖ = Real.sqrt (‖y.2.2‖ ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs
  exact ⟨h0, h1, h2⟩

private theorem momentumNorm_le_two_productNorm_nodeExact (q : ℝ × ℝ) :
    momentumNorm q ≤ 2 * ‖q‖ := by
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  exact (momentumNorm_le_sqrt_two_mul_productNorm q).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg q))

private theorem dressedSourceChartMatrixBound_ge_half_node
    (B : DressedSourceWitnessedData) :
    1 / 2 ≤ (dressedSourceChartControl B).matrixBound := by
  let C := dressedSourceChartControl B
  let s : {x : ℝ // 0 < x} := ⟨C.scaleBound, C.scaleBound_pos⟩
  let A := dressedDispersionFamilyCoordinateMatrix B.chart s (0, 0, 0)
  let N := dressedChartInverseMatrix (dressedDispersionFamilyChartCoefficient B.chart s (0, 0, 0))
  have hzero : physicalChartParameterNorm (0, 0, 0) ≤ C.scaleBound * s.1 := by
    simp [physicalChartParameterNorm, s]
    exact mul_nonneg C.scaleBound_pos.le C.scaleBound_pos.le
  have hNA : N * A = 1 := by
    simpa [N, A, C, s] using C.inverseLeftIdentity s.1 s.property le_rfl
      C.scaleBound C.scaleBound_pos le_rfl (0, 0, 0) hzero
  have hdiag : N 0 0 * A 0 0 + N 0 1 * A 1 0 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hNA
    simpa [N, A, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have hN00 := C.inverseEntriesBound s.1 s.property le_rfl
    C.scaleBound C.scaleBound_pos le_rfl (0, 0, 0) hzero 0 0
  have hN01 := C.inverseEntriesBound s.1 s.property le_rfl
    C.scaleBound C.scaleBound_pos le_rfl (0, 0, 0) hzero 0 1
  have hA00 := C.coordinateEntriesBound s.1 s.property le_rfl
    C.scaleBound C.scaleBound_pos le_rfl (0, 0, 0) hzero 0 0
  have hA10 := C.coordinateEntriesBound s.1 s.property le_rfl
    C.scaleBound C.scaleBound_pos le_rfl (0, 0, 0) hzero 1 0
  have hprod₀ : |N 0 0 * A 0 0| ≤ C.matrixBound ^ 2 := by
    rw [abs_mul]
    calc
      |N 0 0| * |A 0 0| ≤ |N 0 0| * C.matrixBound :=
        mul_le_mul_of_nonneg_left hA00 (abs_nonneg (N 0 0))
      _ ≤ C.matrixBound * C.matrixBound :=
        mul_le_mul_of_nonneg_right hN00 C.matrixBound_pos.le
      _ = C.matrixBound ^ 2 := by ring
  have hprod₁ : |N 0 1 * A 1 0| ≤ C.matrixBound ^ 2 := by
    rw [abs_mul]
    calc
      |N 0 1| * |A 1 0| ≤ |N 0 1| * C.matrixBound :=
        mul_le_mul_of_nonneg_left hA10 (abs_nonneg (N 0 1))
      _ ≤ C.matrixBound * C.matrixBound :=
        mul_le_mul_of_nonneg_right hN01 C.matrixBound_pos.le
      _ = C.matrixBound ^ 2 := by ring
  have hsum : 1 ≤ |N 0 0 * A 0 0| + |N 0 1 * A 1 0| := by
    calc
      1 = |N 0 0 * A 0 0 + N 0 1 * A 1 0| := by rw [hdiag]; simp
      _ ≤ |N 0 0 * A 0 0| + |N 0 1 * A 1 0| := abs_add_le _ _
  have hMsq : 1 ≤ 2 * C.matrixBound ^ 2 := by nlinarith [hsum, hprod₀, hprod₁]
  by_contra hnot
  have hlt : C.matrixBound < 1 / 2 := lt_of_not_ge hnot
  have hpos : 0 < C.matrixBound := C.matrixBound_pos
  have hsq : C.matrixBound ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    nlinarith [mul_pos (by linarith : 0 < (1 / 2 : ℝ) - C.matrixBound)
      (by positivity : 0 < (1 / 2 : ℝ) + C.matrixBound)]
  nlinarith [hMsq, hsq]

private theorem physicalAdaptedCutoff_range_node
    (P : PhysicalDispersionSetup)
    (hanti : ∀ a b, momentumNorm a ≤ momentumNorm b → P.chi b ≤ P.chi a)
    (z : ℝ × ℝ) :
    0 ≤ P.chi z ∧ P.chi z ≤ 1 := by
  have hchiLe : P.chi z ≤ 1 := by
    by_cases hunit : momentumNorm z ≤ 1
    · rw [P.chi_one z hunit]
    · have hgt : 1 < momentumNorm z := lt_of_not_ge hunit
      have hmono := hanti (1, 0) z (by
        have hnorm : momentumNorm (1, 0) = 1 := by norm_num [momentumNorm]
        rw [hnorm]
        exact le_of_lt hgt)
      have hone : P.chi (1, 0) = 1 :=
        P.chi_one (1, 0) (by norm_num [momentumNorm])
      rw [hone] at hmono
      exact hmono
  have hchiGe : 0 ≤ P.chi z := by
    by_cases hzero : 2 ≤ momentumNorm z
    · rw [P.chi_zero z hzero]
    · have hlt : momentumNorm z < 2 := lt_of_not_ge hzero
      have hmono := hanti z (2, 0) (by
        have hnorm : momentumNorm (2, 0) = 2 := by norm_num [momentumNorm]
        rw [hnorm]
        exact le_of_lt hlt)
      have hzeroValue : P.chi (2, 0) = 0 :=
        P.chi_zero (2, 0) (by norm_num [momentumNorm])
      rw [hzeroValue] at hmono
      exact hmono
  exact ⟨hchiGe, hchiLe⟩

private theorem physicalAdaptedCutoff_neg_nodeExact
    (P : PhysicalDispersionSetup) (q : ℝ × ℝ) :
    physicalDispersionAdaptedCutoff P (-q) =
      physicalDispersionAdaptedCutoff P q := by
  have hcoord : physicalDispersionCoordinateMap P (-q) =
      -physicalDispersionCoordinateMap P q := by
    change ((physicalDispersionLinearPlus P (-q)).re,
      (physicalDispersionLinearPlus P (-q)).im) = _
    have hlin : physicalDispersionLinearPlus P (-q) =
        -physicalDispersionLinearPlus P q := by
      simp [physicalDispersionLinearPlus]
      ring
    rw [hlin]
    simp [physicalDispersionCoordinateMap]
  have hnorm : momentumNorm
      ((physicalDispersionCoordinateMap P (-q)).1 / P.s0.1,
        (physicalDispersionCoordinateMap P (-q)).2 / P.s0.1) =
      momentumNorm
      ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
        (physicalDispersionCoordinateMap P q).2 / P.s0.1) := by
    rw [hcoord]
    simp [momentumNorm, neg_div]
  unfold physicalDispersionAdaptedCutoff
  exact P.chiRadial _ _ hnorm

noncomputable def DressedDispersionSourceExactZeroFamily.physicalSetup
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : PhysicalDispersionSetup :=
  dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily y

/-- On the plus cutoff support, a zero of the physical dressed dispersion can occur only at its
moving plus center (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceExactZeroFamily.plus_supported_zero_only
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q < Real.pi)
    (hcut : physicalDispersionAdaptedCutoff
      (F.physicalSetup y) q ≠ 0)
    (hzero : physicalDressedDispersion
      (F.physicalSetup y)
      (physicalDispersionPlusCenter
        (F.physicalSetup y) + q) = 0) :
    q = (0, 0) := by
  let S := F.toSmall
  let P := dressedDispersionSourceFamilySetup S.toSourceFamily y
  let c := physicalDispersionPlusCenter P
  have hPy : P.y = y.1 := by
    change (dressedSourceSetupAt S.source S.s₀ y.1 _).y = y.1
    rfl
  have hPchi : P.chi = S.source.chart.chi := by
    change (dressedSourceSetupAt S.source S.s₀ y.1 _).chi = S.source.chart.chi
    rfl
  let M := (dressedSourceChartControl S.source).matrixBound
  let c₀ := (4 * M)⁻¹
  let Aμ := dressedSourceBareGevreyAmplitude S.source
  let Rμ := dressedSourceBareGevreyRadius S.source
  let Cμ := 4 * Aμ * Rμ ^ 2
  let f : ℝ × ℝ → ℂ := fun z => P.mu (c + z)
  let J := physicalDispersionJetPlusLinearCLM P
  let L := physicalDispersionLinearPlusCLM P
  let j₀ : ℂ := (P.s0.1 : ℂ) * P.y.1
  have hM : 0 < M := (dressedSourceChartControl S.source).matrixBound_pos
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hAμ : 0 < Aμ := dressedSourceBareGevreyAmplitude_pos S.source
  have hRμ : 0 < Rμ := dressedSourceBareGevreyRadius_pos S.source
  have hCμ : 0 < Cμ := by dsimp [Cμ]; positivity
  have hμbound (n : ℕ) (k : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n P.mu k‖ ≤
        Aμ * Rμ ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    have hh := dressedSourceBareGevrey_bound S.source n k
    simpa [Aμ, Rμ, dressedSourceBareGevreyAmplitude,
      dressedSourceBareGevreyRadius, P, S,
      DressedDispersionSourceExactZeroFamily.physicalSetup,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      DressedDispersionSourceExactZeroFamily.toSmall] using hh
  have hPmu : IsGevreyTwo P.mu := by
    change IsGevreyTwo (fun k => S.source.chart.D.μ (physicalPlaneToComplex k))
    exact S.source.bareMomentumGevreyTwo
  have hf : ContDiff ℝ ∞ f := hPmu.1.comp (contDiff_const.add contDiff_id)
  have hsecond (z : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ 2 f z‖ ≤ Cμ := by
    have hshift : iteratedFDeriv ℝ 2 f z = iteratedFDeriv ℝ 2 P.mu (c + z) := by
      change iteratedFDeriv ℝ 2 (fun z => P.mu (c + z)) z = _
      rw [iteratedFDeriv_comp_add_left]
    rw [hshift]
    have hh := hμbound 2 (c + z)
    dsimp [Cμ]
    calc
      ‖iteratedFDeriv ℝ 2 P.mu (c + z)‖ ≤ Aμ * Rμ ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 := hh
      _ = Cμ := by norm_num [Nat.factorial]; ring
  have hbase : P.mu c = j₀ := by
    let I := physicalParameterLocalInverseData P.D P.p0 P.hp0
    have hV : (P.s0.1 : ℂ) * P.y.1 ∈ I.V := P.yInChart
    have hcoord : physicalPlaneToComplex c = physicalDispersionPlusPoint P := by
      simp [c, P, physicalDispersionPlusCenter, physicalDispersionPoint,
        physicalDispersionPlusPoint, physicalPlaneToComplex, Complex.equivRealProd,
        DressedDispersionSourceExactZeroFamily.physicalSetup]
    rw [P.mu_eq, hcoord]
    exact I.rightInverse _ hV
  have hjetfun : physicalDispersionJetPlus P = fun z => j₀ + J z := by
    funext z
    simp [j₀, J, physicalDispersionJetPlusLinearCLM_apply,
      physicalDispersionJetPlus]
    ring
  have hjet : HasFDerivAt (physicalDispersionJetPlus P) J 0 := by
    have hJ : HasFDerivAt (fun z : ℝ × ℝ => J z) J 0 := J.hasFDerivAt
    simpa only [hjetfun] using hJ.const_add j₀
  have hmu : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (hf.differentiable (by simp) 0).hasFDerivAt
  have hlocal : (fun k : ℝ × ℝ => physicalDressedDispersion P k) =ᶠ[𝓝 c]
      (fun k => P.mu (c + (k - c)) - physicalDispersionJetPlus P (k - c)) := by
    let r := min 1 (S.s₀.1 / (4 * M))
    have hr : 0 < r := by
      dsimp [r]
      exact lt_min (by norm_num) (div_pos S.s₀.property
        (mul_pos (by norm_num) hM))
    filter_upwards [Metric.ball_mem_nhds c (by positivity : (0 : ℝ) < r / 4)] with k hk
    let z := k - c
    have hnorm : ‖z‖ < r / 4 := by
      simpa [z, Metric.mem_ball, dist_eq_norm] using hk
    have hz : momentumNorm z < r := by
      have hh := momentumNorm_le_two_productNorm_nodeExact z
      dsimp [r] at *
      nlinarith
    have hformula := S.plus_localFormula y z hz
    simpa [P, c, z] using hformula
  have hphys : HasFDerivAt (fun k : ℝ × ℝ => physicalDressedDispersion P k) L c := by
    simpa [P, c, L, S] using S.plus_hasFDerivAt y
  have htrans : HasFDerivAt
      (fun k : ℝ × ℝ => P.mu (c + (k - c)) - physicalDispersionJetPlus P (k - c))
      L c := hphys.congr_of_eventuallyEq hlocal.symm
  have hadd : HasFDerivAt (fun z : ℝ × ℝ => c + z)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    simpa using (hasFDerivAt_id (0 : ℝ × ℝ)).const_add c
  have htrans0 : HasFDerivAt
      (fun k : ℝ × ℝ => P.mu (c + (k - c)) - physicalDispersionJetPlus P (k - c))
      L (c + 0) := by simpa using htrans
  have hH : HasFDerivAt (fun z : ℝ × ℝ => f z - physicalDispersionJetPlus P z) L 0 := by
    have hh := htrans0.comp 0 hadd
    simpa [f, Function.comp_def] using hh
  have hlinear : fderiv ℝ f 0 - J = L := by
    have hbare : HasFDerivAt (fun z : ℝ × ℝ => f z - physicalDispersionJetPlus P z)
        (fderiv ℝ f 0 - J) 0 := hmu.sub hjet
    exact hbare.unique hH
  have hlinAt := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℂ => T q) hlinear
  rw [ContinuousLinearMap.sub_apply] at hlinAt
  have hTaylor := infrared_quadratic_taylor_bound hf Cμ hCμ.le hsecond 0 q
  have hTaylor' : ‖P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q‖ ≤
      Cμ * momentumNorm q ^ 2 := by
    calc
      _ ≤ Cμ * ‖q‖ ^ 2 := by simpa [f] using hTaylor
      _ ≤ Cμ * momentumNorm q ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hCμ.le
        exact pow_le_pow_left₀ (norm_nonneg q) (momentumProductNorm_le q) 2
  have hcutP : physicalDispersionAdaptedCutoff P q ≠ 0 := by
    change physicalDispersionAdaptedCutoff (F.physicalSetup y) q ≠ 0
    exact hcut
  have hzeroInput : physicalDressedDispersion P (c + q) = 0 := by
    change physicalDressedDispersion (F.physicalSetup y)
      (physicalDispersionPlusCenter (F.physicalSetup y) + q) = 0
    exact hzero
  have hFormula0 := S.plus_supportedFormula y q hq (by
    simpa [S, DressedDispersionSourceExactZeroFamily.physicalSetup] using hcutP)
  have hFormula : physicalDressedDispersion P (c + q) =
      P.mu (c + q) -
        (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q := by
    simpa [P, c, S, DressedDispersionSourceExactZeroFamily.physicalSetup] using hFormula0
  have hzeroP : physicalDressedDispersion P (c + q) = 0 := by
    simpa [P, c, S, DressedDispersionSourceExactZeroFamily.physicalSetup] using hzeroInput
  have hzero' : P.mu (c + q) -
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q = 0 := by
    rw [← hFormula]
    exact hzeroP
  have herrorEq : physicalDressedDispersion P (c + q) - L q =
      (P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q) +
        ((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) *
          physicalDispersionJetPlus P q := by
    have hjetq : physicalDispersionJetPlus P q = j₀ + J q := congrFun hjetfun q
    rw [hFormula, hbase, hjetq]
    rw [← hlinAt]
    push_cast
    ring
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hsFast : S.s₀.1 ≤ dressedSourceFastScale F.source := by
    exact F.s₀_small.trans
      ((dressedDispersionFamilyExactZeroScale_le_nodeScale F.source).trans
        (dressedDispersionFamilyNodeScale_le_fastScale F.source))
  have hbFast : S.bStar ≤ dressedSourceFastScale F.source := by
    exact F.bStar_small.trans
      ((dressedDispersionFamilyExactZeroScale_le_nodeScale F.source).trans
        (dressedDispersionFamilyNodeScale_le_fastScale F.source))
  have hsChart : S.s₀.1 ≤ (dressedSourceChartControl F.source).scaleBound := by
    calc
      S.s₀.1 ≤ dressedSourceFastScale F.source := hsFast
      _ ≤ dressedDispersionSourceSmallScale F.source :=
        (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = (dressedSourceChartControl F.source).scaleBound := rfl
  have hbChart : S.bStar ≤ (dressedSourceChartControl F.source).scaleBound := by
    calc
      S.bStar ≤ dressedSourceFastScale F.source := hbFast
      _ ≤ dressedDispersionSourceSmallScale F.source :=
        (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = (dressedSourceChartControl F.source).scaleBound := rfl
  have hc : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q ≠ 0 := by
    have hcutS : physicalDispersionAdaptedCutoff
        (dressedDispersionSourceFamilySetup S.toSourceFamily y) q ≠ 0 := by
      simpa [S, P, DressedDispersionSourceExactZeroFamily.physicalSetup] using hcutP
    have hcutChart : physicalDispersionAdaptedCutoff
        (dressedDispersionSourceFamilySetup S.toSourceFamily y) q =
        dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 q := by
      simpa [DressedDispersionSourceFamilySmall.toSourceFamily] using
        dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily y q
    intro hz
    apply hcutS
    rw [hcutChart]
    exact hz
  have hsupport : momentumNorm q ≤ M * S.s₀.1 := by
    exact (dressedSourceChartControl F.source).plusSupport S.s₀.1 S.s₀.property
      hsChart S.bStar S.bStar_pos hbChart y.1 y.2 q hc
  have hcurvCap : Cμ * M * S.s₀.1 ≤ c₀ / 4 := by
    have hExactAmp : dressedDispersionFamilyExactZeroScale F.source ≤
        c₀ / (4 * dressedSourceBareCurvatureAmplitudeBound F.source * M) := by
      dsimp [dressedDispersionFamilyExactZeroScale, c₀, M]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have hscaleAmp : S.s₀.1 ≤
        c₀ / (4 * dressedSourceBareCurvatureAmplitudeBound F.source * M) :=
      F.s₀_small.trans hExactAmp
    have hBAmp : 0 < dressedSourceBareCurvatureAmplitudeBound F.source :=
      dressedSourceBareCurvatureAmplitudeBound_pos F.source
    have hCA : Cμ ≤ dressedSourceBareCurvatureAmplitudeBound F.source := by
      let Q := 2 * max (8 * M) 1
      have hQ : 0 ≤ Q := by positivity
      have hM0 : 0 ≤ Aμ * Rμ ^ 2 * 4 := by positivity
      have hQsq : 1 ≤ (Q + 1) ^ 2 := by nlinarith [sq_nonneg Q]
      change 4 * Aμ * Rμ ^ 2 ≤
        (Aμ * Rμ ^ 2 * 4) * (Q + 1) ^ 2 +
          (Aμ * Rμ ^ 2 * 4) * (Q + 1) + Aμ + 1
      nlinarith [mul_le_mul_of_nonneg_left hQsq hM0]
    have hprod : 4 * dressedSourceBareCurvatureAmplitudeBound F.source * M *
        S.s₀.1 ≤ c₀ := by
      have hh := (le_div_iff₀ (by positivity :
        (0 : ℝ) < 4 * dressedSourceBareCurvatureAmplitudeBound F.source * M)).mp hscaleAmp
      simpa [mul_assoc, mul_comm, mul_left_comm] using hh
    have hdom : Cμ * M * S.s₀.1 ≤
        dressedSourceBareCurvatureAmplitudeBound F.source * M * S.s₀.1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCA hM.le) S.s₀.property.le
    have hfour : 4 * (Cμ * M * S.s₀.1) ≤ c₀ := by
      calc
        4 * (Cμ * M * S.s₀.1) ≤
            4 * (dressedSourceBareCurvatureAmplitudeBound F.source * M * S.s₀.1) := by
              gcongr
        _ ≤ c₀ := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using hprod
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    simpa [mul_assoc, mul_comm, mul_left_comm] using hfour
  have htransitionCap : S.bStar * S.s₀.1 * (4 * M + 2) ≤ c₀ / 4 := by
    have hExactRoot : dressedDispersionFamilyExactZeroScale F.source ≤
        Real.sqrt (c₀ / (4 * (4 * M + 2))) := by
      dsimp [dressedDispersionFamilyExactZeroScale, c₀, M]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hroot : S.bStar ≤ Real.sqrt (c₀ / (4 * (4 * M + 2))) := by
      exact F.bStar_small.trans hExactRoot
    have hsroot : S.s₀.1 ≤ Real.sqrt (c₀ / (4 * (4 * M + 2))) := by
      exact F.s₀_small.trans hExactRoot
    have hproduct : S.bStar * S.s₀.1 ≤
        c₀ / (4 * (4 * M + 2)) := by
      have hsq := Real.sq_sqrt (show 0 ≤ c₀ / (4 * (4 * M + 2)) by positivity)
      have hmul := mul_le_mul hroot hsroot (le_of_lt S.s₀.property)
        (Real.sqrt_nonneg _)
      calc
        S.bStar * S.s₀.1 ≤ Real.sqrt (c₀ / (4 * (4 * M + 2))) ^ 2 := by
          simpa [pow_two] using hmul
        _ = c₀ / (4 * (4 * M + 2)) := hsq
    have hscaled := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 4 * (4 * M + 2))).mp hproduct
    have hfour : 4 * (S.bStar * S.s₀.1 * (4 * M + 2)) ≤ c₀ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    simpa [mul_assoc, mul_comm, mul_left_comm] using hfour
  have hchiRange' := physicalAdaptedCutoff_range_node P (by
    intro a b hab
    rw [hPchi]
    exact S.source.cutoffAntitone a b hab)
    ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
  have hchiFormula := (physicalDispersion_sourceFormula P q q).2.2.2.2.2.1
  have hchiRange : 0 ≤ physicalDispersionAdaptedCutoff P q ∧
      physicalDispersionAdaptedCutoff P q ≤ 1 := by
    rw [hchiFormula]
    exact hchiRange'
  have hJbound : ‖physicalDispersionJetPlus P q‖ ≤
      S.bStar * S.s₀.1 ^ 2 + 2 * S.bStar * S.s₀.1 * momentumNorm q := by
    have hparam := y.2
    have hcomponents := physicalChartParameterNorm_component_bounds_node y.1
    have hy0 : ‖y.1.1‖ ≤ S.bStar * S.s₀.1 := hcomponents.1.trans hparam
    have hy1 : ‖y.1.2.1‖ ≤ S.bStar * S.s₀.1 := hcomponents.2.1.trans hparam
    have hy2 : ‖y.1.2.2‖ ≤ S.bStar * S.s₀.1 := hcomponents.2.2.trans hparam
    have hq1 : |q.1| ≤ momentumNorm q := by
      calc
        |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2))
        _ = momentumNorm q := rfl
    have hq2 : |q.2| ≤ momentumNorm q := by
      calc
        |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
        _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
        _ = momentumNorm q := rfl
    have hnorm0 : ‖(P.s0.1 : ℂ) * P.y.1‖ ≤ S.s₀.1 *
        (S.bStar * S.s₀.1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hscale : P.s0.1 = S.s₀.1 := rfl
      rw [hscale, abs_of_pos S.s₀.property]
      rw [hPy]
      exact mul_le_mul_of_nonneg_left hy0 S.s₀.property.le
    have hnorm1 : ‖P.y.2.1 * (q.1 : ℂ)‖ ≤
        (S.bStar * S.s₀.1) * momentumNorm q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hPy]
      exact mul_le_mul hy1 hq1 (abs_nonneg q.1)
        (mul_nonneg S.bStar_pos.le S.s₀.property.le)
    have hnorm2 : ‖P.y.2.2 * (q.2 : ℂ)‖ ≤
        (S.bStar * S.s₀.1) * momentumNorm q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hPy]
      exact mul_le_mul hy2 hq2 (abs_nonneg q.2)
        (mul_nonneg S.bStar_pos.le S.s₀.property.le)
    have hjetvalue : physicalDispersionJetPlus P q =
        (P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ) +
          P.y.2.2 * (q.2 : ℂ) := rfl
    rw [hjetvalue]
    calc
      _ ≤ ‖(P.s0.1 : ℂ) * P.y.1‖ +
          ‖P.y.2.1 * (q.1 : ℂ)‖ + ‖P.y.2.2 * (q.2 : ℂ)‖ := by
        calc
          _ ≤ ‖(P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ)‖ +
              ‖P.y.2.2 * (q.2 : ℂ)‖ := by
                simpa [add_assoc] using norm_add_le
                  ((P.s0.1 : ℂ) * P.y.1 + P.y.2.1 * (q.1 : ℂ))
                  (P.y.2.2 * (q.2 : ℂ))
          _ ≤ (‖(P.s0.1 : ℂ) * P.y.1‖ +
              ‖P.y.2.1 * (q.1 : ℂ)‖) + ‖P.y.2.2 * (q.2 : ℂ)‖ := by
            exact add_le_add
              (norm_add_le ((P.s0.1 : ℂ) * P.y.1) (P.y.2.1 * (q.1 : ℂ)))
              (le_rfl)
      _ ≤ S.s₀.1 * (S.bStar * S.s₀.1) +
          (S.bStar * S.s₀.1) * momentumNorm q +
          (S.bStar * S.s₀.1) * momentumNorm q := by
        exact add_le_add (add_le_add hnorm0 hnorm1) hnorm2
      _ = S.bStar * S.s₀.1 ^ 2 + 2 * S.bStar * S.s₀.1 * momentumNorm q := by ring
  have herrorBound : ‖physicalDressedDispersion P (c + q) - L q‖ ≤
      c₀ / 2 * momentumNorm q := by
    have hnormEq : ‖physicalDressedDispersion P (c + q) - L q‖ =
        ‖(P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q) +
          ((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) *
            physicalDispersionJetPlus P q‖ := congrArg norm herrorEq
    rw [hnormEq]
    have hR : ‖P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q‖ ≤
        Cμ * M * S.s₀.1 * momentumNorm q := by
      calc
        _ ≤ Cμ * momentumNorm q ^ 2 := hTaylor'
        _ ≤ Cμ * (M * S.s₀.1) * momentumNorm q := by
          have hq' : momentumNorm q ≤ M * S.s₀.1 := hsupport
          have hr := momentumNorm_nonneg q
          have hmul := mul_le_mul_of_nonneg_left hq' hCμ.le
          calc
            Cμ * momentumNorm q ^ 2 =
                (Cμ * momentumNorm q) * momentumNorm q := by ring
            _ ≤ (Cμ * (M * S.s₀.1)) * momentumNorm q :=
              mul_le_mul_of_nonneg_right hmul hr
            _ = Cμ * (M * S.s₀.1) * momentumNorm q := by ring
        _ = Cμ * M * S.s₀.1 * momentumNorm q := by ring
    by_cases hχ : physicalDispersionAdaptedCutoff P q = 1
    · simp [hχ]
      calc
        _ ≤ Cμ * M * S.s₀.1 * momentumNorm q := hR
        _ ≤ c₀ / 4 * momentumNorm q :=
          mul_le_mul_of_nonneg_right hcurvCap (momentumNorm_nonneg q)
        _ ≤ c₀ / 2 * momentumNorm q :=
          mul_le_mul_of_nonneg_right (by
            calc
              c₀ / 4 = (1 / 4 : ℝ) * c₀ := by ring
              _ ≤ (1 / 2 : ℝ) * c₀ :=
                mul_le_mul_of_nonneg_right (by norm_num) hc₀.le
              _ = c₀ / 2 := by ring)
            (momentumNorm_nonneg q)
    · have hcoordLower : S.s₀.1 ≤ 4 * M * momentumNorm q := by
        have hnotone : ¬ momentumNorm
            ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
              (physicalDispersionCoordinateMap P q).2 / P.s0.1) ≤ 1 := by
          intro hunit
          have hone := P.chi_one _ hunit
          have hcut' : physicalDispersionAdaptedCutoff P q = 1 := by
            simpa [physicalDispersionAdaptedCutoff] using hone
          exact hχ (by simpa [S, P] using hcut')
        have hgt : 1 < momentumNorm
            ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
              (physicalDispersionCoordinateMap P q).2 / P.s0.1) := lt_of_not_ge hnotone
        have hscaled : S.s₀.1 < momentumNorm (physicalDispersionCoordinateMap P q) := by
          have hgt' : 1 < momentumNorm
              ((physicalDispersionCoordinateMap P q).1 / S.s₀.1,
                (physicalDispersionCoordinateMap P q).2 / S.s₀.1) := by
            have hsEq : P.s0.1 = S.s₀.1 := rfl
            simpa only [hsEq] using hgt
          rw [momentumNorm_div _ S.s₀.1 S.s₀.property] at hgt'
          simpa using (lt_div_iff₀ S.s₀.property).mp hgt'
        have hAop := S.adaptedCoordinateEquiv_norm_le y
        have hAeq : (S.adaptedShellData y).A q =
            physicalDispersionCoordinateMap P q := by
          simp [S, P, DressedDispersionSourceFamilySmall.adaptedShellData,
            dressedSourceAdaptedCoordinateEquiv, dressedSourceAdaptedCoordinateMap,
            physicalDispersionCoordinateMap, physicalDispersionLinearPlusCLM_apply,
            dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
            DressedDispersionSourceExactZeroFamily.physicalSetup,
            DressedDispersionSourceFamilySmall.toSourceFamily]
        have hupper : momentumNorm (physicalDispersionCoordinateMap P q) ≤
            4 * M * momentumNorm q := by
          rw [← hAeq]
          calc
            _ ≤ 2 * ‖(S.adaptedShellData y).A q‖ := by
              exact momentumNorm_le_two_productNorm_nodeExact _
            _ ≤ 2 * (‖(S.adaptedShellData y).A.toContinuousLinearMap‖ * ‖q‖) := by
              exact mul_le_mul_of_nonneg_left
                ((S.adaptedShellData y).A.toContinuousLinearMap.le_opNorm q) (by norm_num)
            _ ≤ 2 * (2 * M * momentumNorm q) := by
              have hmul := mul_le_mul_of_nonneg_left hAop (norm_nonneg q)
              have hnorm := momentumProductNorm_le q
              calc
                2 * (‖(S.adaptedShellData y).A.toContinuousLinearMap‖ * ‖q‖) ≤
                    2 * ((2 * M) * ‖q‖) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hAop (norm_nonneg q)) (by norm_num)
                _ ≤ 2 * ((2 * M) * momentumNorm q) := by
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by norm_num)
            _ = 4 * M * momentumNorm q := by ring
        have hle : S.s₀.1 ≤ momentumNorm (physicalDispersionCoordinateMap P q) := hscaled.le
        exact hle.trans hupper
      have htransition :
          ‖((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) *
              physicalDispersionJetPlus P q‖ ≤
            c₀ / 4 * momentumNorm q := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hchiRange.1] :
          0 ≤ 1 - physicalDispersionAdaptedCutoff P q)]
        have hfactor : 0 ≤ 1 - physicalDispersionAdaptedCutoff P q :=
          sub_nonneg.mpr hchiRange.2
        have hfactorLe : 1 - physicalDispersionAdaptedCutoff P q ≤ 1 := by
          linarith [hchiRange.1]
        have hqLower : S.s₀.1 ≤ 4 * M * momentumNorm q := hcoordLower
        have hJ : ‖physicalDispersionJetPlus P q‖ ≤
            S.bStar * S.s₀.1 * (4 * M + 2) * momentumNorm q := by
          calc
            _ ≤ S.bStar * S.s₀.1 ^ 2 +
                2 * S.bStar * S.s₀.1 * momentumNorm q := hJbound
            _ ≤ S.bStar * S.s₀.1 * (4 * M + 2) * momentumNorm q := by
              have hprod := mul_le_mul_of_nonneg_left hqLower
                (mul_nonneg S.bStar_pos.le S.s₀.property.le)
              calc
                S.bStar * S.s₀.1 ^ 2 +
                    2 * S.bStar * S.s₀.1 * momentumNorm q =
                    (S.bStar * S.s₀.1) * S.s₀.1 +
                      2 * (S.bStar * S.s₀.1) * momentumNorm q := by ring
                _ ≤ (S.bStar * S.s₀.1) * (4 * M * momentumNorm q) +
                    2 * (S.bStar * S.s₀.1) * momentumNorm q := by
                  exact add_le_add hprod (le_rfl)
                _ = S.bStar * S.s₀.1 * (4 * M + 2) * momentumNorm q := by ring
        calc
          _ ≤ 1 * ‖physicalDispersionJetPlus P q‖ :=
            mul_le_mul_of_nonneg_right hfactorLe (norm_nonneg _)
          _ ≤ S.bStar * S.s₀.1 * (4 * M + 2) * momentumNorm q := by
            simpa using hJ
          _ ≤ c₀ / 4 * momentumNorm q :=
            mul_le_mul_of_nonneg_right htransitionCap (momentumNorm_nonneg q)
      calc
        _ ≤ ‖P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q‖ +
            ‖((1 - physicalDispersionAdaptedCutoff P q : ℝ) : ℂ) *
              physicalDispersionJetPlus P q‖ := norm_add_le _ _
        _ ≤ c₀ / 4 * momentumNorm q + c₀ / 4 * momentumNorm q := by
          have hRsmall : ‖P.mu (c + q) - P.mu c - (fderiv ℝ f 0) q‖ ≤
              c₀ / 4 * momentumNorm q :=
            hR.trans (mul_le_mul_of_nonneg_right hcurvCap (momentumNorm_nonneg q))
          exact add_le_add hRsmall htransition
        _ = c₀ / 2 * momentumNorm q := by ring
  have hzeroError : ‖physicalDressedDispersion P (c + q) - L q‖ =
      ‖L q‖ := by
    rw [hzeroP]
    simp [norm_neg]
  have hlinearLower : c₀ * momentumNorm q ≤ ‖L q‖ := by
    have hc₀ : c₀ = dressedSourceAdaptedLinearLowerConstant S := by
      dsimp [c₀, M, dressedSourceAdaptedLinearLowerConstant]
    rw [hc₀]
    simpa [L, P, physicalDispersionLinearPlusCLM_apply] using
      dressedSourceAdaptedLinearLowerBound S y q
  have hqzero : momentumNorm q = 0 := by
    by_contra hne
    have hpos : 0 < momentumNorm q := lt_of_le_of_ne (momentumNorm_nonneg q) (Ne.symm hne)
    rw [hzeroError] at herrorBound
    have hcomparison := hlinearLower.trans herrorBound
    have hstrict : c₀ / 2 * momentumNorm q < c₀ * momentumNorm q := by
      exact mul_lt_mul_of_pos_right
        (div_lt_self hc₀ (by norm_num : (1 : ℝ) < 2)) hpos
    exact (not_le_of_gt hstrict) hcomparison
  have hq : q = (0, 0) := by
    apply Prod.ext
    · have hrad : q.1 ^ 2 + q.2 ^ 2 = 0 := by
        unfold momentumNorm at hqzero
        have hsquare := congrArg (fun x : ℝ => x ^ 2) hqzero
        rw [Real.sq_sqrt (by positivity)] at hsquare
        simpa using hsquare
      have h1le : q.1 ^ 2 ≤ 0 := by linarith [hrad, sq_nonneg q.2]
      have h1 : q.1 ^ 2 = 0 := le_antisymm h1le (sq_nonneg q.1)
      exact (sq_eq_zero_iff.mp h1)
    · have hrad : q.1 ^ 2 + q.2 ^ 2 = 0 := by
        unfold momentumNorm at hqzero
        have hsquare := congrArg (fun x : ℝ => x ^ 2) hqzero
        rw [Real.sq_sqrt (by positivity)] at hsquare
        simpa using hsquare
      have h2le : q.2 ^ 2 ≤ 0 := by linarith [hrad, sq_nonneg q.1]
      have h2 : q.2 ^ 2 = 0 := le_antisymm h2le (sq_nonneg q.2)
      exact (sq_eq_zero_iff.mp h2)
  exact hq

/-- Reflection gives the corresponding zero exclusion on the minus cutoff support
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceExactZeroFamily.minus_supported_zero_only
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q < Real.pi)
    (hcut : physicalDispersionAdaptedCutoff (F.physicalSetup y) q ≠ 0)
    (hzero : physicalDressedDispersion (F.physicalSetup y)
      (physicalDispersionMinusCenter (F.physicalSetup y) + q) = 0) :
    q = (0, 0) := by
  have hcut' : physicalDispersionAdaptedCutoff (F.physicalSetup y) (-q) ≠ 0 := by
    rw [physicalAdaptedCutoff_neg_nodeExact]
    exact hcut
  have hzero' : physicalDressedDispersion (F.physicalSetup y)
      (physicalDispersionPlusCenter (F.physicalSetup y) + (-q)) = 0 := by
    have hconj := dressedDispersionSourceFamily_dressedConjugation
      F.toSmall.toSourceFamily y
      (physicalDispersionMinusCenter (F.physicalSetup y) + q)
    change physicalDressedDispersion (F.physicalSetup y)
      (-(physicalDispersionMinusCenter (F.physicalSetup y) + q)) =
        star (physicalDressedDispersion (F.physicalSetup y)
          (physicalDispersionMinusCenter (F.physicalSetup y) + q)) at hconj
    rw [hzero] at hconj
    have hcenters : physicalDispersionMinusCenter (F.physicalSetup y) =
        -physicalDispersionPlusCenter (F.physicalSetup y) := by
      ext <;> simp [physicalDispersionMinusCenter, physicalDispersionPlusCenter,
        physicalDispersionPoint, physicalDispersionPlusPoint]
    have hcenter : -(physicalDispersionMinusCenter (F.physicalSetup y) + q) =
        physicalDispersionPlusCenter (F.physicalSetup y) + (-q) := by
      rw [hcenters]
      ext <;> simp <;> ring
    simpa [hcenter] using hconj
  have hq' : momentumNorm (-q) < Real.pi := by
    simpa [momentumNorm] using hq
  have hresult := F.plus_supported_zero_only y (-q) hq' hcut' hzero'
  have hneg : -q = (0, 0) := by simpa using hresult
  have hqzero : q = (0, 0) := by
    have := congrArg (fun z : ℝ × ℝ => -z) hneg
    simpa using this
  exact hqzero

end TiltedIsing.Impl.RG

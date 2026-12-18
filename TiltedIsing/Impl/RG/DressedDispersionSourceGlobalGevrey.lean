-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
public import TiltedIsing.Impl.RG.DressedDispersionSourceLocalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry

import Mathlib.Tactic

/-!
# Global Gevrey bounds for the dressed source family

The local Gevrey bounds from the cutoff and compensating jets extend across the torus charts by
zero. The seam argument is `isGevreyTwo_comp_physicalTorusChartDifference` in the preceding
periodization module (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The base family reassembled with the tightened carrier's exact scale and parameter bound. -/
noncomputable def DressedDispersionSourceFamilySmall.canonicalSourceFamily
    (F : DressedDispersionSourceFamilySmall) : DressedDispersionSourceFamily :=
  { source := F.source
    s₀ := F.s₀
    bStar := F.bStar
    bStar_pos := F.bStar_pos
    s₀_small := F.s₀_small.trans
      (dressedDispersionSourceSmallScale_spec F.source).2.1
    bStar_small := F.bStar_small.trans
      (dressedDispersionSourceSmallScale_spec F.source).2.1 }

/-- The reconstructed source family equals the standard forgetful family. -/
theorem DressedDispersionSourceFamilySmall.toSourceFamily_eq_canonical
    (F : DressedDispersionSourceFamilySmall) :
    F.toSourceFamily = F.canonicalSourceFamily := by
  cases F
  rfl

/-- The parameter value viewed in the reconstructed source family's subtype. -/
noncomputable def DressedDispersionSourceFamilySmall.canonicalParameter
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    DressedSourceParameter F.canonicalSourceFamily.s₀.1
      F.canonicalSourceFamily.bStar :=
  ⟨y.1, by simpa [DressedDispersionSourceFamilySmall.canonicalSourceFamily] using y.2⟩

/-- Reinterpret a tightened source parameter in the base family's subtype carrier. -/
noncomputable def DressedDispersionSourceFamilySmall.sourceParameter
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    DressedSourceParameter F.toSourceFamily.s₀.1 F.toSourceFamily.bStar :=
  ⟨y.1, by
    simpa [DressedDispersionSourceFamilySmall.toSourceFamily] using y.2⟩

/-- Postcomposition by a continuous linear map preserves Gevrey-two bounds. -/
theorem isGevreyTwo_comp_clm {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ × ℝ → F) (hf : IsGevreyTwo f) (L : F →L[ℝ] G) :
    IsGevreyTwo (fun x => L (f x)) := by
  rcases hf with ⟨hsm, ⟨C, R, hC, hR, hbound⟩⟩
  let C' : ℝ := C * (‖L‖ + 1)
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨L.contDiff.comp hsm, ⟨C', R, hC', hR, ?_⟩⟩
  intro n x
  have hsmAt : ContDiffAt ℝ (n : ℕ∞ω) f x :=
    hsm.contDiffAt.of_le (by simp)
  have hcomp := L.iteratedFDeriv_comp_left (x := x) hsmAt le_rfl
  change ‖iteratedFDeriv ℝ n (L ∘ f) x‖ ≤ _
  rw [hcomp]
  calc
    ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖ ≤
        ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖L‖ * (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hbound n x) (norm_nonneg _)
    _ ≤ C' * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      have hnorm : ‖L‖ ≤ ‖L‖ + 1 := by linarith [norm_nonneg L]
      have hbase : 0 ≤ C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by positivity
      calc
        ‖L‖ * (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) ≤
            (‖L‖ + 1) * (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hnorm hbase
        _ = C' * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          simp [C']
          ring

/-- Complex conjugation after momentum reflection preserves the Gevrey-two class. -/
theorem isGevreyTwo_star_reflect {f : ℝ × ℝ → ℂ}
    (hf : IsGevreyTwo f) :
    IsGevreyTwo (fun q => star (f (-q.1, -q.2))) := by
  let N : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hN : ∀ q, N q = (-q.1, -q.2) := by
    intro q
    ext <;> simp [N]
  have hreflect : IsGevreyTwo (fun q => f (-q.1, -q.2)) := by
    have h := isGevreyTwo_comp_linearMap f hf N
    convert h using 1
    funext q
    exact congrArg f (hN q)
  have hconj := isGevreyTwo_comp_clm
    (fun q => f (-q.1, -q.2)) hreflect Complex.conjLIE.toContinuousLinearMap
  convert hconj using 1
  funext q
  simp [Complex.conjLIE_apply]

private theorem sourceGlobal_productNorm_le_momentumNorm (q : ℝ × ℝ) :
    ‖q‖ ≤ momentumNorm q := by
  have h₁ : |q.1| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])
  have h₂ : |q.2| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
  simpa [Prod.norm_def, Real.norm_eq_abs] using max_le h₁ h₂

private theorem sourceGlobal_momentumNorm_le_two_pi (q : ℝ × ℝ) :
    momentumNorm q ≤ 2 * ‖q‖ := by
  have h₁ : |q.1| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
  have h₂ : |q.2| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)
  have h₁sq : |q.1| ^ 2 ≤ ‖q‖ ^ 2 := (sq_le_sq₀ (abs_nonneg q.1) (norm_nonneg q)).2 h₁
  have h₂sq : |q.2| ^ 2 ≤ ‖q‖ ^ 2 := (sq_le_sq₀ (abs_nonneg q.2) (norm_nonneg q)).2 h₂
  have hsum' : q.1 ^ 2 + q.2 ^ 2 ≤ 2 * ‖q‖ ^ 2 := by
    nlinarith [h₁sq, h₂sq, sq_abs q.1, sq_abs q.2]
  have hsum : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * ‖q‖) ^ 2 := by nlinarith
  unfold momentumNorm
  calc
    Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ Real.sqrt ((2 * ‖q‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * ‖q‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]; positivity

/-- The plus local correction, expressed through the physical setup, has the same uniform
Gevrey bounds as the source adapted-cutoff correction. -/
theorem DressedDispersionSourceFamilySmall.physicalPlusLocal_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℂ
      (fun y q =>
        (physicalDispersionAdaptedCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily
            (F.sourceParameter y)) q : ℂ) *
          physicalDispersionJetPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily
              (F.sourceParameter y)) q) := by
  rcases F.plusLocalCorrection_uniformGevreyTwo with
    ⟨C, R, hC, hR, hsm, hbound⟩
  refine ⟨C, R, hC, hR, ?_, ?_⟩
  · intro y
    let yS := F.sourceParameter y
    have h := hsm y
    have hsource : ContDiff ℝ ∞ (fun q =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
          physicalDispersionJetPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily yS) q) := by
      simpa [yS, DressedDispersionSourceFamilySmall.sourceParameter,
        DressedDispersionSourceFamilySmall.toSourceFamily] using h
    have hcut := dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily yS
    have heq :
        (fun q =>
          (physicalDispersionAdaptedCutoff
            (dressedDispersionSourceFamilySetup F.toSourceFamily yS) q : ℂ) *
            physicalDispersionJetPlus
              (dressedDispersionSourceFamilySetup F.toSourceFamily yS) q) =
        (fun q =>
          (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
            physicalDispersionJetPlus
              (dressedDispersionSourceFamilySetup F.toSourceFamily yS) q) := by
      funext q
      have hcut' : physicalDispersionAdaptedCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily yS) q =
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q := by
        simpa [yS, DressedDispersionSourceFamilySmall.sourceParameter,
          DressedDispersionSourceFamilySmall.toSourceFamily] using hcut q
      rw [hcut']
    dsimp [yS, DressedDispersionSourceFamilySmall.sourceParameter,
      DressedDispersionSourceFamilySmall.toSourceFamily] at heq hsource ⊢
    rw [heq]
    exact hsource
  · intro y n q
    let yS := F.sourceParameter y
    have h := hbound y n q
    have hsource : ‖iteratedFDeriv ℝ n
        (fun z =>
          (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z : ℂ) *
            physicalDispersionJetPlus
              (dressedDispersionSourceFamilySetup F.toSourceFamily yS) z) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      simpa [yS, DressedDispersionSourceFamilySmall.sourceParameter,
        DressedDispersionSourceFamilySmall.toSourceFamily] using h
    have hcut := dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily yS
    have heq :
        (fun z =>
          (physicalDispersionAdaptedCutoff
            (dressedDispersionSourceFamilySetup F.toSourceFamily yS) z : ℂ) *
            physicalDispersionJetPlus
              (dressedDispersionSourceFamilySetup F.toSourceFamily yS) z) =
        (fun z =>
          (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z : ℂ) *
            physicalDispersionJetPlus
              (dressedDispersionSourceFamilySetup F.toSourceFamily yS) z) := by
      funext z
      have hcut' : physicalDispersionAdaptedCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily yS) z =
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z := by
        simpa [yS, DressedDispersionSourceFamilySmall.sourceParameter,
          DressedDispersionSourceFamilySmall.toSourceFamily] using hcut z
      rw [hcut']
    dsimp [yS, DressedDispersionSourceFamilySmall.sourceParameter,
      DressedDispersionSourceFamilySmall.toSourceFamily] at heq hsource ⊢
    rw [heq]
    exact hsource

/-- The physical minus correction is the conjugate reflection of the plus correction, because
the chart cutoff is radial/even and the minus jet is defined as the reflected conjugate jet. -/
private theorem dressedDispersionSourceFamilySmall.minusLocal_eq_star_reflect
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ) :
    (physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSourceFamily
        (F.sourceParameter y)) q : ℂ) *
      physicalDispersionJetMinus
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter y)) q =
    star ((physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSourceFamily
        (F.sourceParameter y)) (-q.1, -q.2) : ℂ) *
      physicalDispersionJetPlus
        (dressedDispersionSourceFamilySetup F.toSourceFamily
          (F.sourceParameter y)) (-q.1, -q.2)) := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily (F.sourceParameter y)
  have hcutEven : physicalDispersionAdaptedCutoff P (-q.1, -q.2) =
      physicalDispersionAdaptedCutoff P q := by
    have hcoord : physicalDispersionCoordinateMap P (-q.1, -q.2) =
        -physicalDispersionCoordinateMap P q := by
      ext <;> simp [physicalDispersionCoordinateMap, physicalDispersionLinearPlus,
        Complex.neg_re, Complex.neg_im] <;> ring
    unfold physicalDispersionAdaptedCutoff
    rw [hcoord]
    have hscale :
        ((-(physicalDispersionCoordinateMap P q).1) / P.s0.1,
          (-(physicalDispersionCoordinateMap P q).2) / P.s0.1) =
        -((physicalDispersionCoordinateMap P q).1 / P.s0.1,
          (physicalDispersionCoordinateMap P q).2 / P.s0.1) := by
      ext <;> simp <;> ring
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [hscale]
    exact P.chiEven _
  calc
    (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetMinus P q =
        (physicalDispersionAdaptedCutoff P (-q.1, -q.2) : ℂ) *
          star (physicalDispersionJetPlus P (-q.1, -q.2)) := by
            rw [hcutEven, physicalDispersionJetMinus]
    _ = star ((physicalDispersionAdaptedCutoff P (-q.1, -q.2) : ℂ) *
          physicalDispersionJetPlus P (-q.1, -q.2)) := by
            simp [map_mul, Complex.conj_ofReal]

/-- Every source-family dressed dispersion has global Gevrey-two regularity. This derives the
periodic extension from compact support of each local correction and uses only the bare source
family (§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.physicalDressedDispersion_isGevreyTwo
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    IsGevreyTwo (physicalDressedDispersion
      (dressedDispersionSourceFamilySetup F.toSourceFamily
        (F.sourceParameter y))) := by
  let yS := F.sourceParameter y
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily yS
  let chart := dressedSourceChartControl F.source
  let R : ℝ := chart.matrixBound * F.s₀.1
  have hscale := dressedDispersionSourceSmallScale_spec F.source
  have heps := dressedSourceContinuityEpsilon_spec F.source
  have hs0 : F.s₀.1 ≤ chart.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hscale.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = chart.scaleBound := rfl
  have hb : F.bStar ≤ chart.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hscale.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = chart.scaleBound := rfl
  have hy : physicalChartParameterNorm y.1 ≤ F.bStar * F.s₀.1 := y.2
  have hR0 : 0 ≤ R := by dsimp [R]; exact mul_nonneg chart.matrixBound_pos.le F.s₀.property.le
  have hRpi : R < Real.pi := by
    have hepspi := dressedSourceContinuityEpsilon_support_scale F.source
    have hs0eps : F.s₀.1 ≤ Real.pi / (chart.matrixBound + 1) :=
      F.s₀_small.trans (hscale.2.1.trans hepspi)
    have hmul : R ≤ chart.matrixBound *
        (Real.pi / (chart.matrixBound + 1)) := by
      dsimp [R]
      exact mul_le_mul_of_nonneg_left hs0eps chart.matrixBound_pos.le
    dsimp [R] at hmul ⊢
    have hden : 0 < chart.matrixBound + 1 := by linarith [chart.matrixBound_pos]
    have hfrac : chart.matrixBound / (chart.matrixBound + 1) < 1 := by
      rw [div_lt_one hden]
      linarith [chart.matrixBound_pos]
    have hprod : chart.matrixBound * (Real.pi / (chart.matrixBound + 1)) < Real.pi := by
      calc
        chart.matrixBound * (Real.pi / (chart.matrixBound + 1)) =
            Real.pi * (chart.matrixBound / (chart.matrixBound + 1)) := by
              field_simp [ne_of_gt hden]
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left hfrac Real.pi_pos
        _ = Real.pi := by ring
    exact hmul.trans_lt hprod
  have hzeroPlus : ∀ q, R < momentumNorm q →
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q = 0 := by
    intro q hq
    by_contra hn
    have hcutP : physicalDispersionAdaptedCutoff P q ≠ 0 := by
      intro hz
      apply hn
      simp [hz]
    have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
      have heq := dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily yS q
      intro hz
      apply hcutP
      have heq' : physicalDispersionAdaptedCutoff P q =
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q := by
        simpa [P, yS, DressedDispersionSourceFamilySmall.sourceParameter,
          DressedDispersionSourceFamilySmall.toSourceFamily] using heq
      rw [heq', hz]
    have hsupport := chart.plusSupport F.s₀.1 F.s₀.property hs0 F.bStar F.bStar_pos hb
      yS.1 yS.2 q hcut
    exact (not_lt_of_ge hsupport) hq
  have hzeroMinus : ∀ q, R < momentumNorm q →
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetMinus P q = 0 := by
    intro q hq
    rw [dressedDispersionSourceFamilySmall.minusLocal_eq_star_reflect F y q]
    have hneg : R < momentumNorm (-q.1, -q.2) := by simpa [momentumNorm] using hq
    rw [hzeroPlus (-q.1, -q.2) hneg]
    simp
  have hplusLocal : IsGevreyTwo (fun q =>
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetPlus P q) := by
    rcases F.physicalPlusLocal_uniformGevreyTwo with
      ⟨C, B, hC, hB, hsm, hbound⟩
    refine ⟨hsm y, ⟨C, B, hC, hB, ?_⟩⟩
    intro n q
    exact hbound y n q
  have hminusLocal : IsGevreyTwo (fun q =>
      (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetMinus P q) := by
    have heq : (fun q =>
        (physicalDispersionAdaptedCutoff P q : ℂ) * physicalDispersionJetMinus P q) =
        (fun q => star ((physicalDispersionAdaptedCutoff P (-q.1, -q.2) : ℂ) *
          physicalDispersionJetPlus P (-q.1, -q.2))) := by
      funext q
      exact dressedDispersionSourceFamilySmall.minusLocal_eq_star_reflect F y q
    rw [heq]
    exact isGevreyTwo_star_reflect hplusLocal
  have hplusPeriodic := isGevreyTwo_comp_physicalTorusChartDifference
    hplusLocal R hR0 hRpi hzeroPlus (physicalDispersionPlusCenter P)
  have hminusPeriodic := isGevreyTwo_comp_physicalTorusChartDifference
    hminusLocal R hR0 hRpi hzeroMinus (physicalDispersionMinusCenter P)
  have hbare : IsGevreyTwo P.mu := by
    change IsGevreyTwo (fun k => F.source.chart.D.μ (physicalPlaneToComplex k))
    exact F.source.bareMomentumGevreyTwo
  change IsGevreyTwo (fun k => P.mu k -
    (physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (physicalDispersionPlusCenter P)) : ℂ) *
        physicalDispersionJetPlus P
          (physicalTorusChartDifference k (physicalDispersionPlusCenter P)) -
    (physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k (physicalDispersionMinusCenter P)) : ℂ) *
        physicalDispersionJetMinus P
          (physicalTorusChartDifference k (physicalDispersionMinusCenter P)))
  exact isGevreyTwo_sub (isGevreyTwo_sub hbare hplusPeriodic) hminusPeriodic

end TiltedIsing.Impl.RG


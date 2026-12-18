-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastSymbolJets
public import TiltedIsing.Impl.RG.FirstIntegrationFastFourierMoments
public import TiltedIsing.Impl.RG.FirstIntegrationFastPeriodicity
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastGram

import Mathlib.Tactic

/-!
# Spatial decay for the moving fast covariance

Uniform Gevrey jets of the fast multiplier imply a common stretched-exponential bound for its
Fourier coefficients. The multiplier is smooth through the bare zeros because it vanishes on
their common cutoff plateaus (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open MeasureTheory
open scoped ContDiff Topology InnerProductSpace

private theorem dressedSourceFastTorusDistance_nonneg (k p : ℝ × ℝ) :
    0 ≤ momentumTorusDistance k p := by
  unfold momentumTorusDistance
  apply Real.sInf_nonneg
  intro r hr
  rcases hr with ⟨m, n, rfl⟩
  exact momentumNorm_nonneg _

private theorem dressedSourceFastTorusDistance_eq_zero_of_translate
    (k p : ℝ × ℝ) (m n : ℤ)
    (hk : k = p + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) :
    momentumTorusDistance k p = 0 := by
  apply le_antisymm
  · unfold momentumTorusDistance
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro r ⟨a, b, rfl⟩
      exact momentumNorm_nonneg _
    · refine ⟨m, n, ?_⟩
      rw [hk]
      simp [momentumNorm]
  · exact dressedSourceFastTorusDistance_nonneg k p

private theorem dressedSourceFastBareSymbol_contDiff
    (F : DressedDispersionSourceFastFamily) :
    ContDiff ℝ ∞ (fun k : ℝ × ℝ =>
      F.source.chart.D.μ (physicalPlaneToComplex k)) :=
  F.source.bareMomentumGevreyTwo.1

private theorem dressedSourceFastSetup_mu_eq
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (k : ℝ × ℝ) :
    (sourceFastSetup F y).mu k = F.source.chart.D.μ (physicalPlaneToComplex k) := rfl

private theorem dressedSourceFastMultiplier_contDiffAt
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (k : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup F y)) k := by
  let μ : ℝ × ℝ → ℂ := fun q => (sourceFastSetup F y).mu q
  let χ : ℝ × ℝ → ℝ := fun q => physicalDispersionCutoff (sourceFastSetup F y) q
  by_cases hzero : μ k = 0
  · obtain hplus | hminus := (F.source.bareMomentumZeros k).mp (by
      simpa [μ, dressedSourceFastSetup_mu_eq] using hzero)
    · obtain ⟨m, n, hposition⟩ := hplus
      have hdist : momentumTorusDistance k
          (Complex.equivRealProd (F.source.chart.p 0)) = 0 :=
        dressedSourceFastTorusDistance_eq_zero_of_translate k _ m n hposition
      obtain ⟨r, hr, hzeroNear⟩ := F.movingFastCovariance_zero_torusNeighborhoods
      have hk : momentumTorusDistance k
          (Complex.equivRealProd (F.source.chart.p 0)) < r := by rw [hdist]; exact hr
      have hnear := F.movingFastCovariance_eventuallyZero_of_torusNeighborhood
        y k r hzeroNear (Or.inl hk)
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hnear
    · obtain ⟨m, n, hposition⟩ := hminus
      have hdist : momentumTorusDistance k
          (Complex.equivRealProd (F.source.chart.p 1)) = 0 :=
        dressedSourceFastTorusDistance_eq_zero_of_translate k _ m n hposition
      obtain ⟨r, hr, hzeroNear⟩ := F.movingFastCovariance_zero_torusNeighborhoods
      have hk : momentumTorusDistance k
          (Complex.equivRealProd (F.source.chart.p 1)) < r := by rw [hdist]; exact hr
      have hnear := F.movingFastCovariance_eventuallyZero_of_torusNeighborhood
        y k r hzeroNear (Or.inr hk)
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hnear
  · have hμcont : ContDiff ℝ ∞ μ := by
      rw [show μ = fun q => F.source.chart.D.μ (physicalPlaneToComplex q) by
        funext q
        exact dressedSourceFastSetup_mu_eq F y q]
      exact dressedSourceFastBareSymbol_contDiff F
    obtain ⟨_, _, _, _, hχcont, _⟩ := F.physicalCutoff_uniformGevreyTwo
    have hχ : ContDiff ℝ ∞ (fun q => (χ q : ℂ)) := by
      simpa [χ] using hχcont y
    let U : Set (ℝ × ℝ) := {q | μ q ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hμcont.continuous continuous_const
    have hkU : k ∈ U := hzero
    have hnum : ContDiffAt ℝ ∞ (fun q => (1 : ℂ) - (χ q : ℂ)) k :=
      contDiff_const.contDiffAt.sub hχ.contDiffAt
    have hden : ContDiffAt ℝ ∞ μ k := hμcont.contDiffAt
    have hquot : ContDiffAt ℝ ∞
        (fun q => ((1 : ℂ) - (χ q : ℂ)) / μ q) k :=
      hnum.mul (hden.inv hzero)
    have heq : movingFastCovarianceSymbol (sourceFastSetup F y) =ᶠ[𝓝 k]
        (fun q => ((1 : ℂ) - (χ q : ℂ)) / μ q) := by
      filter_upwards [hU.mem_nhds hkU] with q hq
      rw [movingFastCovariance_sourceFormula (sourceFastSetup F y) q hq]
    exact hquot.congr_of_eventuallyEq heq

private theorem dressedSourceFastMultiplier_contDiff
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup F y)) :=
  contDiff_iff_contDiffAt.mpr (fun k => dressedSourceFastMultiplier_contDiffAt F y k)

private theorem dressedSourceFastMultiplier_periodic
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (m n : ℤ) (k : ℝ × ℝ) :
    movingFastCovarianceSymbol (sourceFastSetup F y)
      (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
    movingFastCovarianceSymbol (sourceFastSetup F y) k := by
  let P := sourceFastSetup F y
  have hμ := P.mu_periodic k m n
  have hχ := physicalDispersionCutoff_periodic P k m n
  change (if P.mu (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) = 0 then
      (0 : ℂ) else
        (1 - (physicalDispersionCutoff P
          (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) : ℂ)) /
          P.mu (k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))) =
    (if P.mu k = 0 then (0 : ℂ) else
      (1 - (physicalDispersionCutoff P k : ℂ)) / P.mu k)
  rw [hμ, hχ]

private theorem dressedSourceFastSpatialMatrixElement_eq_normalizedInverse
    (F : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (x : ℤ × ℤ) :
    dressedSourceFastSpatialMatrixElement F y x =
      normalizedFourierInverse (movingFastCovarianceSymbol (sourceFastSetup F y)) x := by
  classical
  let f := movingFastCovarianceSymbol (sourceFastSetup F y)
  have hintegrand : dressedSourceFastCoefficientIntegrand F y x = fun k =>
      if k ∈ momentumSquare then f k * Complex.exp
        (Complex.I * ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ)) else 0 := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · have hk' : k ∈ physicalMomentumFundamentalSquare := by
        simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk
      simp only [dressedSourceFastCoefficientIntegrand, Set.indicator_of_mem hk',
        physicalMomentumCharacter, if_pos hk, f]
      rw [show Complex.exp (Complex.I * ↑(k.1 * ↑x.1 + k.2 * ↑x.2)) =
        Complex.exp (Complex.I * ↑k.1 * ↑x.1 + Complex.I * ↑k.2 * ↑x.2) by
          congr 1
          push_cast
          ring]
      exact mul_comm _ _
    · have hk' : k ∉ physicalMomentumFundamentalSquare := by
        intro h
        apply hk
        simpa [physicalMomentumFundamentalSquare, momentumSquare] using h
      simp [dressedSourceFastCoefficientIntegrand, hk, hk']
  unfold dressedSourceFastSpatialMatrixElement normalizedFourierInverse
  rw [hintegrand]
  simp only [Complex.real_smul]
  rw [Measure.volume_eq_prod ℝ ℝ]
  simp [f]

/-- The normalized Fourier coefficient of the moving fast covariance has two common Gevrey
coordinate moments, uniformly over the entire moving parameter ball. -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_uniformSpatialMoments
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (∀ y x r, |(x.1 : ℝ)| ^ r *
        ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
          A * B ^ r * (Nat.factorial r : ℝ) ^ 2) ∧
      (∀ y x r, |(x.2 : ℝ)| ^ r *
        ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
          A * B ^ r * (Nat.factorial r : ℝ) ^ 2) := by
  obtain ⟨A, B, hA, hB, hjet⟩ := F.movingFastCovariance_uniform_coordinate_jets
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro y x r
    rw [dressedSourceFastSpatialMatrixElement_eq_normalizedInverse]
    let f : ℝ × ℝ → ℂ := movingFastCovarianceSymbol (sourceFastSetup F y)
    let u : ℕ → ℝ → ℝ → ℂ := fun n t z => infraredDirectionalJet (1, 0) n f (t,z)
    have hf : ContinuousOn f momentumSquare :=
      (dressedSourceFastMultiplier_contDiff F y).continuous.continuousOn
    have hd (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi)
        (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
        HasDerivAt (fun t => u n t z) (u (n+1) t z) t := by
      have hF := (infraredDirectionalJet_contDiffAt (1, 0) n
        ((dressedSourceFastMultiplier_contDiff F y).contDiffAt (x := (t,z)))).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have hp (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi) :
        u n Real.pi z = u n (-Real.pi) z := by
      have hper : ∀ q, movingFastCovarianceSymbol (sourceFastSetup F y)
          (q + (2 * Real.pi, 0)) = movingFastCovarianceSymbol (sourceFastSetup F y) q := by
        simpa using dressedSourceFastMultiplier_periodic F y 1 0
      have hperiod := firstIntegrationDirectionalJet_periodic
        (2 * Real.pi, 0) hper
        (1, 0) n (-Real.pi,z)
      have htranslate : (-Real.pi,z) + (2 * Real.pi,0) = (Real.pi,z) := by
        ext <;> simp <;> ring
      rw [htranslate] at hperiod
      exact hperiod
    have hj (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi)
        (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
        ‖u n t z‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      have hk : (t,z) ∈ physicalMomentumFundamentalSquare := by
        change t ∈ Set.Icc (-Real.pi) Real.pi ∧ z ∈ Set.Icc (-Real.pi) Real.pi
        exact ⟨ht,hz⟩
      have h := hjet y (t,z) hk n 0
      simpa only [u, infraredDirectionalJet_eq_partialX, shellMultiPartial,
        shellPartialYIterate, Nat.add_zero] using h
    exact firstIntegrationNormalizedInverse_moment_of_tower f hf u
      (fun _ _ => rfl) hd hp A B hj x r
  · intro y x r
    rw [dressedSourceFastSpatialMatrixElement_eq_normalizedInverse]
    let f : ℝ × ℝ → ℂ := movingFastCovarianceSymbol (sourceFastSetup F y)
    let fs : ℝ × ℝ → ℂ := fun q => f q.swap
    let u : ℕ → ℝ → ℝ → ℂ := fun n t z => infraredDirectionalJet (1, 0) n fs (t,z)
    have hfs : ContDiff ℝ ∞ fs := by
      let s : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
      have hs (q : ℝ × ℝ) : s q = q.swap := rfl
      have hswap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => s q) := s.contDiff
      have hc := (dressedSourceFastMultiplier_contDiff F y).comp hswap
      have hfun : (fun q => movingFastCovarianceSymbol (sourceFastSetup F y) (s q)) =
          (fun q => movingFastCovarianceSymbol (sourceFastSetup F y) q.swap) := by
        funext q
        rw [hs]
      change ContDiff ℝ ∞ (fun q => movingFastCovarianceSymbol (sourceFastSetup F y) (s q)) at hc
      rw [hfun] at hc
      exact hc
    have hswapjet (n : ℕ) (q : ℝ × ℝ) :
        infraredDirectionalJet (1, 0) n fs q =
          infraredDirectionalJet (0, 1) n f q.swap := by
      have hjet : ∀ n q, infraredDirectionalJet (1, 0) n fs q =
          infraredDirectionalJet (0, 1) n f q.swap := by
        intro n
        induction n with
        | zero => intro q; rfl
        | succ n ih =>
            intro q
            simp only [infraredDirectionalJet]
            have hfun : infraredDirectionalJet (1, 0) n fs =
                fun z => infraredDirectionalJet (0, 1) n f z.swap := funext ih
            rw [hfun]
            let s : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
              (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
            have hs : ∀ z, s z = z.swap := fun z => rfl
            have hcomp := fderiv_comp
              (f := s) (g := infraredDirectionalJet (0, 1) n f) q
              ((infraredDirectionalJet_contDiffAt (0, 1) n
                ((dressedSourceFastMultiplier_contDiff F y).contDiffAt (x := q.swap))).differentiableAt (by simp))
              s.differentiableAt
            have hfun : (infraredDirectionalJet (0, 1) n f) ∘ s =
                fun z => infraredDirectionalJet (0, 1) n f z.swap := by
              funext z
              change infraredDirectionalJet (0, 1) n f (s z) = _
              rw [hs]
            rw [← hfun]
            rw [hcomp]
            rw [s.isBoundedLinearMap.fderiv]
            have hvec : (s.isBoundedLinearMap.toContinuousLinearMap) (1, 0) =
                (0, 1) := by
              change s (1, 0) = (0, 1)
              simp [s]
            simp only [ContinuousLinearMap.comp_apply, hs q, hvec]
      exact hjet n q
    have hf : ContinuousOn fs momentumSquare := hfs.continuous.continuousOn
    have hd (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi)
        (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
        HasDerivAt (fun t => u n t z) (u (n+1) t z) t := by
      have hF := (infraredDirectionalJet_contDiffAt (1, 0) n
        (hfs.contDiffAt (x := (t,z)))).differentiableAt (by simp)
      exact hF.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    have hp (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi) :
        u n Real.pi z = u n (-Real.pi) z := by
      have hper : ∀ q, movingFastCovarianceSymbol (sourceFastSetup F y)
          (q + (0, 2 * Real.pi)) = movingFastCovarianceSymbol (sourceFastSetup F y) q := by
        simpa using dressedSourceFastMultiplier_periodic F y 0 1
      have hfsper : ∀ q, fs (q + (2 * Real.pi, 0)) = fs q := by
        intro q
        change movingFastCovarianceSymbol (sourceFastSetup F y)
            ((q + (2 * Real.pi, 0)).swap) =
          movingFastCovarianceSymbol (sourceFastSetup F y) q.swap
        simpa using hper q.swap
      have hperiod := firstIntegrationDirectionalJet_periodic
        (2 * Real.pi, 0) hfsper
        (1, 0) n (-Real.pi,z)
      have htranslate : (-Real.pi,z) + (2 * Real.pi,0) = (Real.pi,z) := by
        ext <;> simp <;> ring
      rw [htranslate] at hperiod
      exact hperiod
    have hj (n : ℕ) (z : ℝ) (hz : z ∈ Set.Icc (-Real.pi) Real.pi)
        (t : ℝ) (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
        ‖u n t z‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      change ‖infraredDirectionalJet (1, 0) n fs (t,z)‖ ≤ _
      rw [hswapjet]
      have hk : (z,t) ∈ physicalMomentumFundamentalSquare := by
        change z ∈ Set.Icc (-Real.pi) Real.pi ∧ t ∈ Set.Icc (-Real.pi) Real.pi
        exact ⟨hz,ht⟩
      have h := hjet y (z,t) hk 0 n
      simpa only [f, Prod.swap, shellMultiPartial, shellPartialXIterate, Nat.zero_add,
        ← infraredDirectionalJet_eq_partialY] using h
    have hmom := firstIntegrationNormalizedInverse_moment_of_tower fs hf u
      (fun _ _ => rfl) hd hp A B hj (x.2,x.1) r
    have hInv := firstIntegration_normalizedInverse_swap f x
    rw [← hInv]
    simpa [fs] using hmom

/-- The moving fast covariance has a common stretched-exponential spatial envelope at the fixed
initial scale, obtained by optimizing its two uniform coordinate moments. -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_uniformSpatialDecay
    (F : DressedDispersionSourceFastFamily) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ y x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
        C * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2))) := by
  obtain ⟨A, B, hA, hB, hx, hy⟩ := F.movingFastCovariance_uniformSpatialMoments
  let c := (Real.log 4 / 4) / Real.sqrt (Real.sqrt 2 * B)
  have hlog : 0 < Real.log 4 / 4 := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨4 * A, c, by positivity, hc, ?_⟩
  intro y x
  let t := max |(x.1 : ℝ)| |(x.2 : ℝ)|
  have ht : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hm (n : ℕ) : |t| ^ n * ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    rcases le_total |(x.1 : ℝ)| |(x.2 : ℝ)| with h | h
    · simpa only [t, max_eq_right h, abs_abs] using hy y x n
    · simpa only [t, max_eq_left h, abs_abs] using hx y x n
  have hb := firstIntegration_gevrey_decay_at
    (dressedSourceFastSpatialMatrixElement F y x) t A B hA hB hm
  rw [abs_of_nonneg ht] at hb
  have hn : momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ Real.sqrt 2 * t := by
    simpa only [Prod.norm_def, Real.norm_eq_abs] using
      momentumNorm_le_sqrt_two_mul_productNorm ((x.1 : ℝ), (x.2 : ℝ))
  have hs : Real.sqrt (momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) /
      (Real.sqrt 2 * B)) ≤ Real.sqrt (t / B) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * B) hB).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn hB.le]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * A)
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_div (momentumNorm_nonneg _)] at hs
  dsimp [c]
  convert neg_le_neg (mul_le_mul_of_nonneg_left hs hlog.le) using 1 <;> ring

/-!
## Fast part of the aggregate, not the full node

The following helper packages the moving fast multiplier's initial-scale conclusions from
the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]. It is not the aggregate `lem:dressed-dispersion-family`.

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFastFamily.movingFastCovariance_initialScaleConclusion
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B C c G : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ 0 ≤ G ∧
      (∀ y, ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup F y))) ∧
      (∀ y k, k ∈ physicalMomentumFundamentalSquare → ∀ a b,
        ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ x, Continuous (fun y => dressedSourceFastSpatialMatrixElement F y x)) ∧
      (∀ y x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
        C * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) ∧
      (∀ y, ∃ U V : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ x z, dressedSourceFastSpatialMatrixElement F y (x - z) = ⟪U x, V z⟫_ℂ) ∧
        (∀ x, ‖U x‖ ≤ G) ∧ (∀ z, ‖V z‖ ≤ G))
```

* `F` carries only the bare source data and the small scales allowed by §5.4.3 [`sec:physical-matching`].
* The common `A,B` coordinate Gevrey jet bounds and the common `C,c` spatial envelope are the
  uniform fast estimates at the fixed initial scale (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The coefficient-continuity clause is the fast half of the fixed-spatial continuity node.
* The common `G` and the `L²` factorization are the initial-scale Gram clause (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* This helper does not assert the family-uniform adapted-shell and running-curvature clauses in
  the aggregate lemma.
-/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_initialScaleConclusion
    (F : DressedDispersionSourceFastFamily) :
    ∃ A B C c G : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ 0 ≤ G ∧
      (∀ y, ContDiff ℝ ∞ (movingFastCovarianceSymbol (sourceFastSetup F y))) ∧
      (∀ y k, k ∈ physicalMomentumFundamentalSquare → ∀ a b,
        ‖shellMultiPartial (movingFastCovarianceSymbol (sourceFastSetup F y)) (a, b) k‖ ≤
          A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ x, Continuous (fun y => dressedSourceFastSpatialMatrixElement F y x)) ∧
      (∀ y x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤
        C * Real.exp (-c * Real.sqrt (momentumNorm (x.1, x.2)))) ∧
      (∀ y, ∃ U V : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ x z, dressedSourceFastSpatialMatrixElement F y (x - z) = ⟪U x, V z⟫_ℂ) ∧
        (∀ x, ‖U x‖ ≤ G) ∧ (∀ z, ‖V z‖ ≤ G)) := by
  obtain ⟨A, B, hA, hB, hjet⟩ := F.movingFastCovariance_uniform_coordinate_jets
  obtain ⟨C, c, hC, hc, hdecay⟩ := F.movingFastCovariance_uniformSpatialDecay
  obtain ⟨G, hG, hgram⟩ := F.fastCovariance_uniformGram
  refine ⟨A, B, C, c, G, hA, hB, hC, hc, hG, ?_, hjet, ?_, hdecay, hgram⟩
  · intro y
    exact dressedSourceFastMultiplier_contDiff F y
  · intro x
    exact F.fastFixedSpatialContinuity x

end TiltedIsing.Impl.RG


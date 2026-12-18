-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastTorusZero
public import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets

import Mathlib.Tactic
import Mathlib.Topology.Basic

/-!
# Uniform Gevrey control of the moving fast cutoff

The adapted cutoff matrices have uniform bounds on the source parameter ball. Periodic extension
by zero across the centered-chart seams preserves those same Gevrey constants, yielding a uniform
Gevrey family for the full moving cutoff `X_y` (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff
open scoped Topology

private theorem uniformGevreyTwo_periodicChartDifference
    {ι : Type*} (f : ι → ℝ × ℝ → ℂ) (p : ι → ℝ × ℝ)
    (C B R : ℝ) (hC : 0 < C) (hB : 0 < B) (hR : 0 ≤ R)
    (hRpi : R < Real.pi)
    (hsmooth : ∀ i, ContDiff ℝ ∞ (f i))
    (hbound : ∀ i n q,
      ‖iteratedFDeriv ℝ n (f i) q‖ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2)
    (hzero : ∀ i q, R < momentumNorm q → f i q = 0) :
    UniformGevreyTwoFamily ι ℂ
      (fun i k => f i (physicalTorusChartDifference k (p i))) := by
  refine ⟨C, B, hC, hB, ?_, ?_⟩
  · intro i
    let W : ℝ × ℝ → ℂ := fun k => f i (physicalTorusChartDifference k (p i))
    change ContDiff ℝ ∞ W
    have hWAt : ∀ k, ContDiffAt ℝ ∞ W k := by
      intro k
      by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
          (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
      · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) R hR hRpi (hzero i) k (p i) (Or.inl h₁)
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
      · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
            (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
        · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
            (f := f i) R hR hRpi (hzero i) k (p i) (Or.inr h₂)
          exact contDiff_const.contDiffAt.congr_of_eventuallyEq hzeroNear
        · obtain ⟨m, n, _, hwrap⟩ :=
            physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
          let G : ℝ × ℝ → ℂ := fun z => f i
            (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
          have hG : ContDiff ℝ ∞ G := by
            exact (hsmooth i).comp (by fun_prop)
          have hW_eq_G : W =ᶠ[𝓝 k] G := by
            filter_upwards [hwrap] with z hz
            exact congrArg (f i) hz
          exact hG.contDiffAt.congr_of_eventuallyEq hW_eq_G
    exact contDiff_iff_contDiffAt.2 hWAt
  · intro i N k
    let W : ℝ × ℝ → ℂ := fun z => f i (physicalTorusChartDifference z (p i))
    change ‖iteratedFDeriv ℝ N W k‖ ≤ C * B ^ N * (Nat.factorial N : ℝ) ^ 2
    by_cases h₁ : physicalChartFloorCoordinate1 (p i) k =
        (⌊physicalChartFloorCoordinate1 (p i) k⌋ : ℤ)
    · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
        (f := f i) R hR hRpi (hzero i) k (p i) (Or.inl h₁)
      have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
      rw [hderivEq]
      simp
      positivity
    · by_cases h₂ : physicalChartFloorCoordinate2 (p i) k =
          (⌊physicalChartFloorCoordinate2 (p i) k⌋ : ℤ)
      · have hzeroNear := physicalTorusChartDifference_comp_eq_zero_eventually_of_seam
          (f := f i) R hR hRpi (hzero i) k (p i) (Or.inr h₂)
        have hderivEq := (hzeroNear.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
        rw [hderivEq]
        simp
        positivity
      · obtain ⟨m, n, hpoint, hwrap⟩ :=
          physicalTorusChartDifference_eventually_affine k (p i) h₁ h₂
        let G : ℝ × ℝ → ℂ := fun z => f i
          (z - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
        have hW_eq_G : W =ᶠ[𝓝 k] G := by
          filter_upwards [hwrap] with z hz
          exact congrArg (f i) hz
        have hderivEq := (hW_eq_G.iteratedFDeriv (𝕜 := ℝ) N).self_of_nhds
        rw [hderivEq]
        have htranslate : iteratedFDeriv ℝ N G k = iteratedFDeriv ℝ N (f i)
            (k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
          have hG_eq : G = fun z => f i
              (z - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))) := by
            funext z
            dsimp [G]
            congr 1
            simp only [sub_eq_add_neg]
            abel
          rw [hG_eq]
          have harg : k - (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) =
              k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
            simp only [sub_eq_add_neg]
            abel
          rw [← harg]
          exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f i) N
            (p i + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) k
        rw [htranslate]
        exact hbound i N (k - p i - (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))

/-- The moving cutoff `X_y`, complexified, is one uniform Gevrey-two family on the source
parameter ball (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFastFamily.physicalCutoff_uniformGevreyTwo
    (F : DressedDispersionSourceFastFamily) :
    UniformGevreyTwoFamily
      (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) ℂ
      (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)) := by
  let S := F.toSmall
  let Cchart := dressedSourceChartControl F.source
  obtain ⟨C, B, hC, hB, hsm, hbound⟩ := S.adaptedCutoff_uniformGevreyTwo
  let localCut : DressedSourceParameter S.s₀.1 S.bStar → ℝ × ℝ → ℂ :=
    fun y q => (physicalDispersionAdaptedCutoff (sourceFastSetup F y) q : ℂ)
  have hcutEq (y : DressedSourceParameter S.s₀.1 S.bStar) (q : ℝ × ℝ) :
      physicalDispersionAdaptedCutoff (sourceFastSetup F y) q =
        dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q := by
    change physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup S.toSourceFamily (S.sourceParameter y)) q = _
    rw [dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily
      (S.sourceParameter y) q]
    rfl
  have hlocalSmooth : ∀ y, ContDiff ℝ ∞ (localCut y) := by
    intro y
    have hcut := hsm y
    have hsource : ContDiff ℝ ∞ (fun q =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q : ℂ)) := by
      exact (Complex.ofRealCLM.contDiff.comp (hcut))
    have heq : localCut y = fun q =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q : ℂ) := by
      funext q
      dsimp [localCut]
      exact congrArg Complex.ofReal (hcutEq y q)
    rw [heq]
    exact hsource
  have hlocalBound : ∀ y n q,
      ‖iteratedFDeriv ℝ n (localCut y) q‖ ≤
        C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    intro y n q
    have hcut := hbound y n q
    have hcomp := Complex.ofRealCLM.iteratedFDeriv_comp_left
      (i := n) (x := q) ((hsm y).contDiffAt.of_le (by simp)) le_rfl
    have hsource : ‖iteratedFDeriv ℝ n
        (fun z => (dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z : ℂ)) q‖ ≤
          C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      change ‖iteratedFDeriv ℝ n
        (Complex.ofRealCLM ∘ fun z =>
          dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z) q‖ ≤ _
      rw [hcomp]
      calc
        ‖Complex.ofRealCLM.compContinuousMultilinearMap
            (iteratedFDeriv ℝ n
              (fun z => dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z) q)‖ ≤
            ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ n
              (fun z => dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z) q‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ = ‖iteratedFDeriv ℝ n
              (fun z => dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z) q‖ := by
          simp [Complex.ofRealCLM_norm]
        _ ≤ C * B ^ n * (Nat.factorial n : ℝ) ^ 2 := hcut
    have heq : localCut y = fun z =>
        (dressedDispersionFamilyAdaptedCutoff S.source.chart S.s₀ y.1 z : ℂ) := by
      funext z
      dsimp [localCut]
      exact congrArg Complex.ofReal (hcutEq y z)
    rw [heq]
    exact hsource
  let R : ℝ := Cchart.matrixBound * S.s₀.1
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg Cchart.matrixBound_pos.le S.s₀.property.le
  have hRpi : R < Real.pi := by
    have heps := dressedSourceContinuityEpsilon_spec F.source
    have hscale := dressedSourceContinuityEpsilon_support_scale F.source
    have hs₀ : S.s₀.1 ≤ Real.pi / (Cchart.matrixBound + 1) := by
      calc
        S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
        _ ≤ dressedSourceContinuityEpsilon F.source :=
          (dressedDispersionSourceSmallScale_spec F.source).2.1
        _ ≤ Real.pi / (Cchart.matrixBound + 1) := hscale
    have hden : 0 < Cchart.matrixBound + 1 := by
      have hK := Cchart.matrixBound_pos
      linarith
    have hfrac : Cchart.matrixBound / (Cchart.matrixBound + 1) < 1 := by
      rw [div_lt_one hden]
      linarith [Cchart.matrixBound_pos]
    have hmul : Cchart.matrixBound * S.s₀.1 ≤
        Cchart.matrixBound * (Real.pi / (Cchart.matrixBound + 1)) :=
      mul_le_mul_of_nonneg_left hs₀ Cchart.matrixBound_pos.le
    dsimp [R]
    calc
      Cchart.matrixBound * S.s₀.1 ≤
          Cchart.matrixBound * (Real.pi / (Cchart.matrixBound + 1)) := hmul
      _ = Real.pi * (Cchart.matrixBound / (Cchart.matrixBound + 1)) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hfrac Real.pi_pos
      _ = Real.pi := by ring
  have hzero : ∀ y q, R < momentumNorm q → localCut y q = 0 := by
    intro y q hq
    by_contra hnonzero
    have hlocal : physicalDispersionAdaptedCutoff (sourceFastSetup F y) q ≠ 0 := by
      intro hz
      apply hnonzero
      simp [localCut, hz]
    have hε := dressedDispersionSourceSmallScale_spec F.source
    have hsChart : S.s₀.1 ≤ Cchart.scaleBound := by
      calc
        S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
        _ ≤ dressedSourceChartEpsilon F.source :=
          (dressedSourceContinuityEpsilon_spec F.source).2.1
        _ = Cchart.scaleBound := rfl
    have hbChart : S.bStar ≤ Cchart.scaleBound := by
      calc
        S.bStar ≤ dressedDispersionSourceSmallScale F.source := S.bStar_small
        _ ≤ dressedSourceContinuityEpsilon F.source := hε.2.1
        _ ≤ dressedSourceChartEpsilon F.source :=
          (dressedSourceContinuityEpsilon_spec F.source).2.1
        _ = Cchart.scaleBound := rfl
    have hcutChart : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q ≠ 0 := by
      rw [← hcutEq y q]
      exact hlocal
    have hsupport := Cchart.plusSupport S.s₀.1 S.s₀.property hsChart
      S.bStar S.bStar_pos hbChart y.1 y.2 q hcutChart
    exact (not_lt_of_ge (by simpa [R] using hsupport)) hq
  let pPlus : DressedSourceParameter S.s₀.1 S.bStar → ℝ × ℝ :=
    fun y => physicalDispersionPlusCenter (sourceFastSetup F y)
  let pMinus : DressedSourceParameter S.s₀.1 S.bStar → ℝ × ℝ :=
    fun y => physicalDispersionMinusCenter (sourceFastSetup F y)
  have hplus := uniformGevreyTwo_periodicChartDifference localCut pPlus C B R
    hC hB hR hRpi hlocalSmooth hlocalBound hzero
  have hminus := uniformGevreyTwo_periodicChartDifference localCut pMinus C B R
    hC hB hR hRpi hlocalSmooth hlocalBound hzero
  rcases hplus with ⟨Cplus, Bplus, hCplus, hBplus, hplusSmooth, hplusBound⟩
  rcases hminus with ⟨Cminus, Bminus, hCminus, hBminus, hminusSmooth, hminusBound⟩
  let Ctotal : ℝ := Cplus + Cminus
  let Btotal : ℝ := max Bplus Bminus
  have hCtotal : 0 < Ctotal := by dsimp [Ctotal]; linarith
  have hBtotal : 0 < Btotal := by dsimp [Btotal]; exact lt_max_of_lt_left hBplus
  refine ⟨Ctotal, Btotal, hCtotal, hBtotal, ?_, ?_⟩
  · intro y
    change ContDiff ℝ ∞
      (fun k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ))
    have hsum : (fun k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ)) =
        (fun k => localCut y (physicalTorusChartDifference k (pPlus y))) +
        (fun k => localCut y (physicalTorusChartDifference k (pMinus y))) := by
      funext k
      simp [physicalDispersionCutoff, pPlus, pMinus, localCut,
        physicalDispersionPlusCenter, physicalDispersionMinusCenter,
        physicalDispersionPoint, physicalDispersionPlusPoint]
    rw [hsum]
    exact (hplusSmooth y).add (hminusSmooth y)
  · intro y n k
    change ‖iteratedFDeriv ℝ n
      (fun z => (physicalDispersionCutoff (sourceFastSetup F y) z : ℂ)) k‖ ≤
        Ctotal * Btotal ^ n * (Nat.factorial n : ℝ) ^ 2
    have hsum : (fun z => (physicalDispersionCutoff (sourceFastSetup F y) z : ℂ)) =
        (fun z => localCut y (physicalTorusChartDifference z (pPlus y))) +
        (fun z => localCut y (physicalTorusChartDifference z (pMinus y))) := by
      funext z
      simp [physicalDispersionCutoff, pPlus, pMinus, localCut,
        physicalDispersionPlusCenter, physicalDispersionMinusCenter,
        physicalDispersionPoint, physicalDispersionPlusPoint]
    have hplusN : ContDiff ℝ (n : ℕ∞ω)
        (fun z => localCut y (physicalTorusChartDifference z (pPlus y))) :=
      (hplusSmooth y).of_le (by simp)
    have hminusN : ContDiff ℝ (n : ℕ∞ω)
        (fun z => localCut y (physicalTorusChartDifference z (pMinus y))) :=
      (hminusSmooth y).of_le (by simp)
    rw [hsum, iteratedFDeriv_add hplusN hminusN]
    have h₁ := hplusBound y n k
    have h₂ := hminusBound y n k
    have hsumCoeff :
        Cplus * Bplus ^ n + Cminus * Bminus ^ n ≤ Ctotal * Btotal ^ n := by
      calc
        Cplus * Bplus ^ n + Cminus * Bminus ^ n ≤
            Cplus * Btotal ^ n + Cminus * Btotal ^ n := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (by simpa [Btotal] using
                (pow_le_pow_left₀ hBplus.le (le_max_left Bplus Bminus) n)) hCplus.le
          · exact mul_le_mul_of_nonneg_left
              (by simpa [Btotal] using
                (pow_le_pow_left₀ hBminus.le (le_max_right Bplus Bminus) n)) hCminus.le
        _ = Ctotal * Btotal ^ n := by dsimp [Ctotal]; ring
    calc
      ‖iteratedFDeriv ℝ n
          (fun z => localCut y (physicalTorusChartDifference z (pPlus y))) k +
        iteratedFDeriv ℝ n
          (fun z => localCut y (physicalTorusChartDifference z (pMinus y))) k‖ ≤
          ‖iteratedFDeriv ℝ n
            (fun z => localCut y (physicalTorusChartDifference z (pPlus y))) k‖ +
          ‖iteratedFDeriv ℝ n
            (fun z => localCut y (physicalTorusChartDifference z (pMinus y))) k‖ := norm_add_le _ _
      _ ≤ Cplus * Bplus ^ n * (Nat.factorial n : ℝ) ^ 2 +
          Cminus * Bminus ^ n * (Nat.factorial n : ℝ) ^ 2 := add_le_add h₁ h₂
      _ = (Cplus * Bplus ^ n + Cminus * Bminus ^ n) *
          (Nat.factorial n : ℝ) ^ 2 := by ring
      _ ≤ Ctotal * Btotal ^ n * (Nat.factorial n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsumCoeff (by positivity)

/-!
## Uniform moving cutoff Gevrey helper, not the node

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFastFamily.physicalCutoff_uniformGevreyTwo
    (F : DressedDispersionSourceFastFamily) :
    UniformGevreyTwoFamily
      (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) ℂ
      (fun y k => (physicalDispersionCutoff (sourceFastSetup F y) k : ℂ))
```

* The parameter ball is the source quantifier `y` at §5.4.3 [`sec:physical-matching`].
* `physicalDispersionCutoff` is the full periodic sum `X_y` in eq. (5.21) [`eq:physical-dispersion`].
* The common derivative constants arise from the uniform adapted cutoff matrix bounds and the
  integer-periodic zero extension across the centered chart seams (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

end TiltedIsing.Impl.RG


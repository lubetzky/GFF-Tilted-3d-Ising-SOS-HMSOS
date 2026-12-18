-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastPlateau
public import TiltedIsing.Impl.RG.DressedDispersionSourceShellFamily

import Mathlib.Tactic

/-!
# Fast multiplier zero neighborhoods on the torus

The fast multiplier vanishes on a common torus neighborhood of each bare zero. This converts the
moving cutoff plateau statement into the form needed alongside the bare off-zero lower bound
(Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

private noncomputable def fastTorusPeriod (m n : ℤ) : ℝ × ℝ :=
  (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))

private theorem fastFixedChartRadius_pos
    (F : DressedDispersionSourceFastFamily) :
    0 < (dressedSourceChartControl F.source).fixedChartRadius := by
  let S := F.toSmall
  let C := dressedSourceChartControl F.source
  let y : DressedSourceParameter S.s₀.1 S.bStar := ⟨(0, (0, 0)), by
    have hnonneg : 0 ≤ S.bStar * S.s₀.1 :=
      mul_nonneg S.bStar_pos.le S.s₀.property.le
    simpa [physicalChartParameterNorm] using hnonneg⟩
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 (0, 0) = 1 := by
    have hmatrixZero : dressedChartMatrixApply
        (dressedDispersionFamilyCoordinateMatrix F.source.chart S.s₀ y.1) (0, 0) =
          (0, 0) := by
      ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    have hnorm : momentumNorm (0, 0) ≤ 1 := by simp [momentumNorm]
    simpa [dressedDispersionFamilyAdaptedCutoff, hmatrixZero] using
      F.source.chart.chi_one (0, 0) hnorm
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hsChart : S.s₀.1 ≤ C.scaleBound := by
    calc
      S.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := S.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : S.bStar ≤ C.scaleBound := by
    calc
      S.bStar ≤ dressedDispersionSourceSmallScale F.source := S.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hsupport := C.plusSupportInFixedChart S.s₀.1 S.s₀.property hsChart
    S.bStar S.bStar_pos hbChart y.1 y.2 (0, 0) (by rw [hcut]; norm_num)
  obtain ⟨m, n, hm⟩ := hsupport
  exact lt_of_le_of_lt (momentumNorm_nonneg _) hm

/-- Both bare zeros have one common open plateau neighborhood, uniform in the moving parameter.
The radius is the source fast scale's chart margin (Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFastFamily.bareZeros_in_common_cutoffPlateau
    (F : DressedDispersionSourceFastFamily) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ v : ℝ × ℝ, momentumNorm v < r →
        physicalDispersionCutoff (sourceFastSetup F y)
            (Complex.equivRealProd (F.source.chart.p 0) + v) = 1 ∧
          physicalDispersionCutoff (sourceFastSetup F y)
            (Complex.equivRealProd (F.source.chart.p 1) + v) = 1 := by
  let r := min
      (F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound))
      ((dressedSourceChartControl F.source).fixedChartRadius / 2)
  have hr : 0 < r := by
    dsimp [r]
    apply lt_min
    · exact div_pos F.s₀.property
        (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos)
    · exact div_pos (fastFixedChartRadius_pos F) (by norm_num)
  refine ⟨r, hr, ?_⟩
  intro y v hv
  have hplus := F.physicalCutoff_eq_one_near_barePlus y v (by simpa [r] using hv)
  have hminus := F.physicalCutoff_eq_one_near_bareMinus y v (by simpa [r] using hv)
  constructor
  · simpa [sourceFastSetup, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.sourceParameter] using hplus
  · simpa [sourceFastSetup, DressedDispersionSourceFastFamily.toSmall,
      DressedDispersionSourceFamilySmall.sourceParameter] using hminus

/-- If a momentum is within torus distance `r` of either bare zero, its moving fast multiplier
is zero. Periodicity transports the ordinary-coordinate plateau to every integer translate. -/
theorem DressedDispersionSourceFastFamily.movingFastCovariance_zero_torusNeighborhoods
    (F : DressedDispersionSourceFastFamily) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k : ℝ × ℝ,
        (momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 0)) < r ∨
          momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 1)) < r) →
        movingFastCovarianceSymbol (sourceFastSetup F y) k = 0 := by
  obtain ⟨r, hr, hplateau⟩ := F.bareZeros_in_common_cutoffPlateau
  refine ⟨r, hr, ?_⟩
  intro y k hk
  let P := sourceFastSetup F y
  have hdist (p : ℝ × ℝ) (hp : momentumTorusDistance k p < r) :
      ∃ m n : ℤ, momentumNorm
        (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
          k.2 - p.2 - 2 * Real.pi * (n : ℝ)) < r := by
    let S : Set ℝ := {a | ∃ m n : ℤ, a = momentumNorm
      (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
        k.2 - p.2 - 2 * Real.pi * (n : ℝ))}
    have hne : S.Nonempty := by
      refine ⟨momentumNorm (k - p), 0, 0, ?_⟩
      simp [S, momentumNorm]
    have hbl : BddBelow S := ⟨0, by
      intro a ha
      rcases ha with ⟨m, n, rfl⟩
      exact momentumNorm_nonneg _⟩
    obtain ⟨a, ha, halt⟩ := (csInf_lt_iff hbl hne).mp hp
    rcases ha with ⟨m, n, hval⟩
    refine ⟨m, n, ?_⟩
    rw [← hval]
    exact halt
  rcases hk with hplus | hminus
  · let p := Complex.equivRealProd (F.source.chart.p 0)
    obtain ⟨m, n, hq⟩ := hdist p hplus
    let v : ℝ × ℝ :=
      (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
        k.2 - p.2 - 2 * Real.pi * (n : ℝ))
    have hkv : k = p + v + fastTorusPeriod m n := by
      ext <;> simp [v, fastTorusPeriod] <;> ring
    have hcut : physicalDispersionCutoff P k = 1 := by
      rw [hkv, fastTorusPeriod, physicalDispersionCutoff_periodic]
      exact (hplateau y v hq).1
    change movingFastCovarianceSymbol P k = 0
    by_cases hμ : P.mu k = 0
    · simp [movingFastCovarianceSymbol, hμ]
    · rw [movingFastCovariance_sourceFormula P k hμ, hcut]
      simp
  · let p := Complex.equivRealProd (F.source.chart.p 1)
    obtain ⟨m, n, hq⟩ := hdist p hminus
    let v : ℝ × ℝ :=
      (k.1 - p.1 - 2 * Real.pi * (m : ℝ),
        k.2 - p.2 - 2 * Real.pi * (n : ℝ))
    have hkv : k = p + v + fastTorusPeriod m n := by
      ext <;> simp [v, fastTorusPeriod] <;> ring
    have hcut : physicalDispersionCutoff P k = 1 := by
      rw [hkv, fastTorusPeriod, physicalDispersionCutoff_periodic]
      exact (hplateau y v hq).2
    change movingFastCovarianceSymbol P k = 0
    by_cases hμ : P.mu k = 0
    · simp [movingFastCovarianceSymbol, hμ]
    · rw [movingFastCovariance_sourceFormula P k hμ, hcut]
      simp

/-!
## Torus-neighborhood zero helper, not the node

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFastFamily.movingFastCovariance_zero_torusNeighborhoods
    (F : DressedDispersionSourceFastFamily) :
    ∃ r : ℝ, 0 < r ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
      ∀ k : ℝ × ℝ,
        (momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 0)) < r ∨
          momentumTorusDistance k (Complex.equivRealProd (F.source.chart.p 1)) < r) →
        movingFastCovarianceSymbol (sourceFastSetup F y) k = 0
```

* The common radius precedes the parameter quantifier, as required to compare with the bare
  off-zero bound (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The two torus neighborhoods are centered at the bare zeros `p 0` and `p 1` (Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The conclusion is the source extension of `ĝ_{f,y}` by zero through the bare zeros
  (eq. (5.22) [`eq:moving-fast-covariance`]).
-/

end TiltedIsing.Impl.RG


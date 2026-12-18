-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosDiagonalPalmScalarSlutsky
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Tactic

/-! # Finite-vector Slutsky transfer for scalar cell errors

This is the finite-dimensional distribution step used after the scalar interpolation comparison:
the reference vector converges in distribution, and every coordinate of the physical-minus-
reference vector tends to zero in measure. No vector-valued realization of the cell residual is
used (the proof of Theorem 5.58 [`thm:dimer-height-gff`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped ContDiff

private theorem hmsosEuclidean_norm_le_sum_abs {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  classical
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => EuclideanSpace.single i (x i)
  have hx : x = ∑ i, v i := by
    apply PiLp.ext
    intro j
    simp [v]
  calc
    ‖x‖ = ‖∑ i, v i‖ := congrArg norm hx
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [v, EuclideanSpace.single]

/-- Finitely many scalar error terms that converge in measure assemble into the corresponding
Euclidean error vector. This is the coordinate step for the scalar cellwise Slutsky argument. -/
theorem hmsosFiniteVectorTendstoInMeasure_of_coordinateErrors
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (m : ℕ)
    (X Y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hcoord : ∀ i : Fin m,
      TendstoInMeasure μ (fun n sample => (WithLp.ofLp (Y n sample - X n sample)) i)
        (atTop : Filter ℕ) (fun _ => 0)) :
    TendstoInMeasure μ (fun n sample => Y n sample - X n sample)
      (atTop : Filter ℕ) (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let bad : ℕ → Set Ω := fun n => {sample | ε ≤ ‖Y n sample - X n sample‖}
  let badCoord : ℕ → Fin m → Set Ω := fun n i =>
    {sample | δ ≤ ‖(WithLp.ofLp (Y n sample - X n sample)) i - 0‖}
  have hsubset (n : ℕ) : bad n ⊆ ⋃ i, badCoord n i := by
    intro sample hsample
    by_contra hnot
    have hcoordBound : ∀ i : Fin m,
        |(WithLp.ofLp (Y n sample - X n sample)) i| < δ := by
      intro i
      have hi : sample ∉ badCoord n i := by
        intro hmem
        exact hnot (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      have hi' : ¬ δ ≤ |(WithLp.ofLp (Y n sample - X n sample)) i| := by
        simpa [badCoord, Real.norm_eq_abs] using hi
      exact lt_of_not_ge hi'
    have hsum : ∑ i : Fin m, |(WithLp.ofLp (Y n sample - X n sample)) i| < ε := by
      calc
        ∑ i : Fin m, |(WithLp.ofLp (Y n sample - X n sample)) i| ≤ ∑ _i : Fin m, δ :=
          Finset.sum_le_sum fun i _ => (hcoordBound i).le
        _ = (m : ℝ) * δ := by simp
        _ < ε := by
          dsimp [δ]
          have hm : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          calc
            (m : ℝ) * (ε / ((m : ℝ) + 1)) =
                ε * ((m : ℝ) / ((m : ℝ) + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left hm hε
            _ = ε := by ring
    have hnorm : ‖Y n sample - X n sample‖ < ε :=
      (hmsosEuclidean_norm_le_sum_abs (Y n sample - X n sample)).trans_lt hsum
    exact (not_lt_of_ge hsample) hnorm
  have hcoordLimit (i : Fin m) :
      Tendsto (fun n => μ.real (badCoord n i)) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_measureReal_norm.mp (hcoord i)) δ hδ
    simpa [badCoord, Real.norm_eq_abs] using h
  have hsum : Tendsto (fun n => ∑ i : Fin m, μ.real (badCoord n i))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ)
      (fun i hi => hcoordLimit i)
  have hupper (n : ℕ) : μ.real (bad n) ≤
      ∑ i : Fin m, μ.real (badCoord n i) := by
    calc
      μ.real (bad n) ≤ μ.real (⋃ i, badCoord n i) :=
        measureReal_mono (hsubset n) (by finiteness)
      _ ≤ ∑ i : Fin m, μ.real (badCoord n i) :=
        measureReal_iUnion_fintype_le (μ := μ) (f := fun i => badCoord n i)
  have hnonneg : ∀ n, 0 ≤ μ.real (bad n) := fun n => measureReal_nonneg
  have hlim : Tendsto (fun n => μ.real (bad n)) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall hnonneg)
      (Filter.Eventually.of_forall hupper) hsum
  simpa [bad, sub_zero] using hlim

/-- For a finite family of smooth integral-zero tests, the actual diagonal-surface pairing vector
and the frozen scalar `testPairing` vector differ by a quantity tending to zero in measure under
the physical Palm restriction. The coordinate errors are precisely the scalar finite-cell
Chebyshev estimates; this theorem assembles them without a vector-valued residual integral. -/
theorem hmsosDiagonalSurfaceInterpolationVector_sub_testPairing_tendstoInMeasure_restrictPalm
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L) (m : ℕ)
    (F : Fin m → DiagonalPoint → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hcompact : ∀ i, HasCompactSupport (F i))
    (hzero : ∀ i, ∫ t, F i t = 0) :
    TendstoInMeasure (L.measure.restrict physicalPalmSection)
      (fun n M =>
        (WithLp.toLp 2 (fun i => hmsosDiagonalSurfaceInterpolationPairing L M (F i)
            ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ)) : EuclideanSpace ℝ (Fin m)) -
          (WithLp.toLp 2 (fun i => TiltedIsing.testPairing
            (L.measure.map matchingHeight) ⟨n + 1, Nat.succ_pos n⟩
            (coordinateChangeProductTest (F i)) (matchingHeight M)) :
              EuclideanSpace ℝ (Fin m)))
      (atTop : Filter ℕ) (fun _ => 0) := by
  let X : ℕ → Dimers.PlaneHoneycombMatching → EuclideanSpace ℝ (Fin m) := fun n M =>
    WithLp.toLp 2 (fun i => TiltedIsing.testPairing
      (L.measure.map matchingHeight) ⟨n + 1, Nat.succ_pos n⟩
      (coordinateChangeProductTest (F i)) (matchingHeight M))
  let Y : ℕ → Dimers.PlaneHoneycombMatching → EuclideanSpace ℝ (Fin m) := fun n M =>
    WithLp.toLp 2 (fun i => hmsosDiagonalSurfaceInterpolationPairing L M (F i)
      ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ))
  have hcoord : ∀ i : Fin m,
      TendstoInMeasure (L.measure.restrict physicalPalmSection)
        (fun n M => (WithLp.ofLp (Y n M - X n M)) i)
        (atTop : Filter ℕ) (fun _ => 0) := by
    intro i
    simpa [X, Y, WithLp.ofLp_toLp] using
      hmsosDiagonalSurfaceInterpolationPairing_sub_testPairing_tendstoInMeasure_restrictPalm
        L hMix (F i) (hF i) (hcompact i) (hzero i)
  letI : IsProbabilityMeasure L.measure := L.probability
  simpa [X, Y] using
    hmsosFiniteVectorTendstoInMeasure_of_coordinateErrors
      (L.measure.restrict physicalPalmSection) m X Y hcoord

/-- Slutsky transfer for a finite vector of scalar tests. Its error premise is a vector of
finitely many scalar differences assembled from the cell estimates; the distribution argument
uses Mathlib's bounded-Lipschitz form of Slutsky. -/
theorem hmsosFiniteVectorTendstoInDistribution_of_vectorError
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    [SeminormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → E) (Z : Ω' → E) (ν : Measure Ω') [IsProbabilityMeasure ν]
    [IsCountablyGenerated (atTop : Filter ℕ)]
    (hX : TendstoInDistribution X atTop Z (fun _ => μ) ν)
    (herror : TendstoInMeasure μ (fun n sample => Y n sample - X n sample)
      (atTop : Filter ℕ) (fun _ => 0))
    (hY : ∀ n, AEMeasurable (Y n) μ) :
    TendstoInDistribution Y atTop Z (fun _ => μ) ν := by
  exact MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub
    (X := X) (Y := Y) (Z := Z) (μ'' := μ) (μ' := ν) (l := atTop) hX herror hY

end TiltedIsing.Impl.Transfer

end

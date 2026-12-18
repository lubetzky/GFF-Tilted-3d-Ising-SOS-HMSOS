-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalImages
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPairedGauge
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVLocalFourier
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # Weighted quotient mass at the physical UV scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ContDiff

/-- The local absorbed multiplier admits a twisted-grid row bound at the
physical scale. Its weighted line mass is of order inverse scale. The
constants precede the chart, twist, volume, and shape. -/
theorem physicalTorusUVLocalCorrection_gridRow_of_rescaledJets
    {ι : Type*} (O : ι → AdaptedInfraredCutoffData)
    (P : ι → PhysicalDispersionSetup) (j : Fin 2)
    (I A B : ℝ) (hI : 0 < I) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(O i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, infraredScale (O i).shell 0 ≤ 1)
    (hseam : ∀ i, Real.sqrt 2 * (infraredScale (O i).shell 0 * (2*I)) < Real.pi)
    (hreg : ∀ i w,
      ContDiff ℝ ∞ (physicalTorusUVLocalCorrection (P i) (O i) j w) ∧
      ∀ q ∈ Function.support (physicalTorusUVLocalCorrection (P i) (O i) j w),
        momentumNorm ((O i).A q) ≤ 2 * infraredScale (O i).shell 0)
    (hjets : ∀ i w, ShellRescaledGevreyJets (physicalTorusUVLocalCorrection (P i) (O i) j w)
      (infraredScale (O i).shell 0) A B) :
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ i w T y,
      let s := infraredScale (O i).shell 0
      let g := physicalTorusUVLocalCorrection (P i) (O i) j w
      ∀ a' : ℝ, 0 ≤ a' → a' ≤ a * Real.sqrt s →
        firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) a'
          (torusFirstStepMovingPeriodicRow T y (fun k => g (physicalTorusChartDifference k ((O i).shell.p w)))) ≤ L / s := by
  obtain ⟨C,c,hC,hc,hdec⟩ := physicalTorusUVLocalCorrection_pointwise_of_rescaledJets
    O P j I A B hI hA hB hinv hreg hjets 0 0
  obtain ⟨K,hK,hmass⟩ := infraredWeightedL1_le_of_decay c 1 hc one_pos
  refine ⟨K*C,c/2,by positivity,by positivity,?_⟩
  intro i w T y s g a' ha' ha
  have hs : 0 < s := div_pos (O i).shell.dStar.property (by positivity)
  let p := (O i).shell.p w
  let f (x : HexCoord) := Complex.exp (Complex.I * (momentumPairing p (x.1,x.2) : ℂ)) *
    shellInverseFourierInterpolation g (x.1,x.2)
  have hf (x : HexCoord) :
      ‖f x‖ = ‖shellInverseFourierInterpolation g (x.1,x.2)‖ := by
    simp only [f, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have hd (x : HexCoord) : ‖f x‖ ≤ C*s *
      Real.exp (-c * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    rw [hf]
    simpa only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      Nat.add_zero, pow_one] using hdec i w (x.1,x.2)
  obtain ⟨hfs, hfm⟩ := hmass s (C*s) hs (hscale i) (by positivity) f hd
  have hweight (x : HexCoord) : firstIntegrationSpatialWeight a' x ≤ Real.exp
      ((c/2) * Real.sqrt (s * momentumNorm (x.1,x.2))) := by
    rw [firstIntegrationSpatialWeight, Real.sqrt_mul hs.le]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)).trans_eq
      (mul_assoc _ _ _))
  have hb (x : HexCoord) : firstIntegrationSpatialWeight a' x * ‖f x‖ ≤
      Real.exp ((c/2) * Real.sqrt (s * momentumNorm (x.1,x.2))) * ‖f x‖ :=
    mul_le_mul_of_nonneg_right (hweight x) (norm_nonneg _)
  have hsum := hfs.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hb
  have habs : Summable (fun x : HexCoord => ‖shellInverseFourierInterpolation g (x.1,x.2)‖) := by
    simp_rw [← hf]
    exact hsum.of_nonneg_of_le (fun _ => norm_nonneg _) fun x =>
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha' (Real.sqrt_nonneg _)))
  obtain ⟨hball, _⟩ := localCorrection_support_radius (O i) I hI (hinv i) (hreg i w).2
  let R := Real.sqrt 2 * (s * (2*I))
  have hz (q : ℝ × ℝ) (hq : R < momentumNorm q) : g q = 0 := by
    by_contra! hn
    have hq' := hball (Function.mem_support.mpr hn)
    rw [Metric.mem_closedBall, dist_zero_right] at hq'
    exact hq.not_ge ((momentumNorm_le_sqrt_two_mul_productNorm q).trans
      (mul_le_mul_of_nonneg_left hq' (Real.sqrt_nonneg _)))
  have hfourier k (_ : |k.1| ≤ Real.pi ∧ |k.2| ≤ Real.pi) :
      (∑' x : HexCoord, f x * Complex.exp (-Complex.I * (momentumPairing k (x.1,x.2) : ℂ))) =
        g (physicalTorusChartDifference k p) :=
    physicalTorusUVLocalCorrection_latticeFourier_of_decay g (hreg i w).1.continuous
      (hseam i) hz habs p k
  unfold torusFirstStepMovingPeriodicRow
  refine (torusFirstStep_movingGrid_weightedMass_le_of_latticeFourier (T := T)
    f _ hfourier ha' hsum y).trans ?_
  exact (hsum.tsum_le_tsum hb hfs).trans (hfm.trans_eq (by field_simp [hs.ne'] <;> ring))

end TiltedIsing.Impl.RG.Packet3


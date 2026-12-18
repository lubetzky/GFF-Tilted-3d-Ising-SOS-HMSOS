-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityMixedHistoryMomentExpansion
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeRoutedShellLimit
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Dividing one native receiving contraction by its torus area gives the
continuum shell line used by the routed fixed-graph limit. -/
theorem nativeReceivingCovariance_div_area_eq_shellMultiplier
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (b : ↥(irModes (packet7InitialRadius D) L)) (w : ℤˣ) :
    nativeReceivingCovariance D g L j
        (irEquiv (packet7InitialRadius D) L (b,w)) / ((L : ℂ)^2) =
      (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
        (nativeStepRatio D g j) w (adaptedMode L b.val) := by
  rw [nativeReceivingCovariance,
    shellCovariance_irEquiv_eq_mul_shellMultiplier]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  field_simp [hLc]

/-- The exact finite-volume Wick-subset expansion separates one inverse
area per contracted line from the continuum shell multipliers. The
remaining area power records the number of closed covariance pairs. -/
theorem nativeReceivingMoment_eq_area_counted_shellProducts
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    (j : ℕ) (Z : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let shell (i : Fin m) :=
      let b := (irEquiv c L).symm i
      (packet7C3Parameters D).shellMultiplier c j
        (nativeStepRatio D g j) b.2 (adaptedMode L b.1.val)
    nativeReceivingMoment D g L j Z =
      (∑ S : Finset (Fin (4*m)), (basis m).repr (nativeReceivingWeight D g L j * Z) S *
        (if XiPairClosed S ∧ S.filter InPhiBlock = ∅ then
          ((L : ℂ)^2)^(xiPairs S).card * ∏ i ∈ xiPairs S, shell i
         else 0)) / nativeReceivingVacuum D g L j := by
  intro c m shell
  rw [nativeReceivingMoment_eq_shellProducts D g L j Z]
  apply congrArg (fun z : ℂ => z / nativeReceivingVacuum D g L j)
  apply Finset.sum_congr rfl
  intro S hS
  by_cases h : XiPairClosed S ∧ S.filter InPhiBlock = ∅
  · rw [if_pos h, if_pos h]
    have hprod :
        (∏ i ∈ xiPairs S, (L : ℂ)^2 * shell i) =
          ((L : ℂ)^2)^(xiPairs S).card * ∏ i ∈ xiPairs S, shell i := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const]
    rw [hprod]
  · rw [if_neg h, if_neg h]

end TiltedIsing.Impl.Reference.Packet7R1

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalUVJetPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The cutoff-zero jet pressure on the native member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- The cutoff-zero compensation in the native pressure is uniformly small
on the complete matching ball when its common cutoff is small. The pressure
and the physical UV chart use the same setup (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalT3_nativeUVJetDensity_small_on_member
    (support ε : ℝ) (hSupport : 0 < support) (hε : 0 < ε) :
    ∃ cap > (0 : ℝ), ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap → b ≤ 1 →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        ‖physicalT3NativeUVJetDensity (P.O i y) (sourceFastSetup (P.fast i) y)‖ ≤ ε := by
  obtain ⟨I, U, K, A₀, R, E, Q, hI, _, hK, _, _, hE, _, hjets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hSupport
  let M := 4 * E
  let C := ((2 * Real.pi)^2)⁻¹ * (2 * (4 * I)^2)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let cap := min K (min ((1/8) / (M * (2*I)^2))
    (min ((1/16) / (1+4*I)) (Real.sqrt (ε/C))))
  have hcap : 0 < cap := lt_min hK (lt_min (by positivity)
    (lt_min (by positivity) (Real.sqrt_pos.2 (div_pos hε hC))))
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs hb i y
  let O := P.O i y
  let D := sourceFastSetup (P.fast i) y
  have hchart := P.chart i y
  have hScale : O.shell.dStar = s := hchart.1
  have hsK : s.val ≤ K := hs.trans (min_le_left ..)
  obtain ⟨hInv, _, hJets, _⟩ := hjets i.val (P.fast i) rfl (P.support_eq i).le hsK y O hchart
  have hHess (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 O.shell.D x‖ ≤ M := by
    have h := hJets 0 x
    norm_num [Nat.factorial] at h
    dsimp only [M]
    linarith
  have hD : M * (2 * I)^2 * s.val ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hs.trans ((min_le_right ..).trans (min_le_left ..)))
  have hJ : (1 + 4 * I) * s.val ≤ 1/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hs.trans
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hy : physicalChartParameterNorm D.y ≤ O.shell.dStar.val := by
    rw [hScale]
    exact y.property.trans (mul_le_of_le_one_left s.property.le hb)
  have hJet := physicalT3_nativeUVJetDensity_le_of_chartBounds O D hScale.symm I M hI hM.le
    hInv hHess (hScale.symm ▸ hD) (hScale.symm ▸ hJ) hy
  rw [hScale] at hJet
  have hSq := pow_le_pow_left₀ s.property.le (hs.trans
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))) 2
  rw [Real.sq_sqrt (div_nonneg hε.le hC.le)] at hSq
  calc
    _ ≤ C * s.val^2 := hJet.trans_eq (by dsimp only [C]; ring)
    _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_left hSq hC.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

end TiltedIsing.Impl.RG.Packet3

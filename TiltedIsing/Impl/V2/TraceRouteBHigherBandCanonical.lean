-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBHigherBandCanonical
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBHigherBandCancellation

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply

import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedAtPrices
import TiltedIsing.Impl.RG.RouteBCalibrationUnscaledSectors

import TiltedIsing.Impl.RG.RouteBProjectedUnitShellsOn

import TiltedIsing.Impl.RG.StoppedRemergeScaleCap

import TiltedIsing.Impl.Reference.W4OrdinarySeedCap

import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

import all TiltedIsing.Impl.RG.RouteBHigherBandStopped

public import TiltedIsing.Impl.RG.RouteBHigherBandCancellation

import all TiltedIsing.Impl.RG.RouteBHigherBandCancellation

import all TiltedIsing.Impl.RG.RouteBSampledBand

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Packet3 FiniteWindow.TwoRun Filter

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- Trace selection variant of the declaration at `RouteBHigherBandCanonical.lean`. -/
theorem higherBandCancellation_of_shortLag_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    HigherBandCancellation_forTrace hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall := by
  apply higherBandCancellation_of_unscaled_forTrace
  intro h P r hr hBand
  let sp := P.hRun.support
  have hAt := h.choose_spec
  have hCap := hAt.2.2.1
  obtain ⟨C, _, hDensity, hCapsDisc, hDisc,
    ⟨B, M, K, cPlanar, Cp, _, hM, _, hPlanar, hCp, hDegree, hFlow⟩, hUnitDegree, _⟩ :=
    hAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hCaps := hCapsDisc.toCausalFlowCaps
  have hCurvature := hCap.trans
    (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  have hShellPrices := packet8RouteBProjected_unitShellsOn_of_curvatureCap P C hCaps hFlow hCurvature
  let c := min cPlanar C.cΓ
  let k := min K C.κ
  have hc : 0 < c := lt_min hPlanar C.cΓ_pos
  have hDegree' : 50 * Real.sqrt c ≤ C.ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_left ..)) (by norm_num)).trans hDegree
  have hFlow' : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M k c Cp) := by
    filter_upwards [hFlow] with β hAt
    intro hb ξ i sites
    obtain ⟨hT, hFlowAt, hScale, hRatio, hPairs, hPlanarPairs, hPoint, hNorm⟩ := hAt hb ξ i sites
    refine ⟨hT, hFlowAt, hScale, hRatio, ?_, ?_, hPoint, hNorm⟩
    · intro j
      obtain ⟨hK, hWide, hStandard⟩ := hPairs j
      refine ⟨?_, hWide, hStandard⟩
      have hNonneg := (Classical.choice hK.1.2).kappa_nonneg
      by_cases hle : cPlanar ≤ C.cΓ
      · simpa only [c, min_eq_left hle] using
          sourceRGShellBounds_kappa_mono hK (le_min hNonneg C.κ_pos.le)
            (min_le_left ..)
      · simpa only [c, min_eq_right (le_of_not_ge hle)] using
          sourceRGShellBounds_kappa_mono hStandard (le_min hNonneg C.κ_pos.le)
            (min_le_right ..)
    · intro j
      by_cases hle : cPlanar ≤ C.cΓ
      · simpa only [c, min_eq_left hle] using hPlanarPairs j
      · simpa only [c, min_eq_right (le_of_not_ge hle)] using (hPairs j).2.2
  let R := min Real.pi (P.hRun.selection.s.val / sp.val)
  have hR : 0 < R := lt_min Real.pi_pos (div_pos P.hRun.selection.s.property sp.property)
  have hrR : r ≤ R := le_min hr hBand
  have hCancel := higherCancellationOn_of_unitShellPrices P C hDensity hCaps
    hM hc hDegree' (min_le_right ..) hFlow' hDisc hR (min_le_left ..) (min_le_right ..)
    hUnitDegree hShellPrices
  exact hCancel.mono fun β₀ hM hbase β hβ hb x y hx m hm A hA j hj => by
    obtain ⟨l,rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1,by omega⟩
    exact hM hbase β hβ hb x y hx l A
      (fun i t => ⟨(hA i t).1, fun θ hθ => (hA i t).2 θ
        (fun G hG => hrR.trans_lt (hθ G hG))⟩) j hj

/-- Trace selection variant of the declaration at `RouteBHigherBandCanonical.lean`. -/
theorem higherSampledBandCancellation_of_shortLag_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    let h := traceShortLagPickV2_1_of_approvedInputs
      hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
    let P := h.choose
    ∀ {r : ℝ}, 0 < r → r ≤ Real.pi → r ≤ P.hRun.selection.s.val / P.hRun.support.val →
      ∃ k₀ : ℝ → ℕ+, Packet8AtomicEventuallyOn P fun M _ =>
        let U := packet8NativeRunYPhysical M.trajectory
        ∀ (lam : ℝ), 0 < lam → ∀ (m : ℕ), 3 ≤ m →
        ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ) (a : Fin m → EdgeSourceProfiles),
          Packet10UniformAnnularEdgeProfiles ε R S a →
          ∀ k : ℕ+, k₀ R ≤ k →
            let A := packet9LatticeProfiles a k
            ∀ j : ℕ, 0 < j →
              HasSum (fun e => testedContribution U A lam j e -
                testedContribution U.withoutLocalMass A lam j e) 0 := by
  intro h P r hr₀ hr hBand
  choose N hN using fun R : ℝ => exists_nat_ge (R / r)
  let k₀ (R : ℝ) : ℕ+ := ⟨N R + 1, Nat.succ_pos (N R)⟩
  refine ⟨k₀, ?_⟩
  have hCancel := higherBandCancellation_of_shortLag_forTrace hF hL hP hBulk hBrouwer hksw
    hPrinted ε hε hsmall hr hBand
  exact hCancel.mono fun β₀ hM hbase β hβ hb x y hx => by
    intro lam hlam m hm ε' R S a ha k hk A j hj
    have hk₀ : 0 < ((k : ℕ) : ℝ) := Nat.cast_pos.mpr k.pos
    have hNk : (N R : ℝ) ≤ (k : ℕ) := by
      exact_mod_cast (Nat.le_succ (N R)).trans (show N R + 1 ≤ (k : ℕ) from hk)
    have hRk : R / ((k : ℕ) : ℝ) ≤ r := by
      have h := (div_le_iff₀ hr₀).mp ((hN R).trans hNk)
      exact (div_le_iff₀ hk₀).mpr (by rwa [mul_comm])
    exact hM hbase β hβ hb x y hx lam hlam m hm ε' R S a ha k
      (fun i t => sampledProfiles_band_of_scale ha k hRk i t) j hj

end TiltedIsing.Impl.RG.Weak51

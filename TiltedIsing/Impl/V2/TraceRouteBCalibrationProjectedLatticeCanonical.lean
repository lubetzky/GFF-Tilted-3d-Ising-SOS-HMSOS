-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import all TiltedIsing.Impl.RG.RouteBCalibrationProjectedLatticeCanonical
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceRouteBHigherBandCanonical
public import TiltedIsing.Impl.V2.TraceRouteBPhysicalShortLagReadout

public import TiltedIsing.Impl.RG.RouteBPhysicalShortLagReadout

public import TiltedIsing.Impl.RG.RouteBCalibrationProjectedLattice

import all TiltedIsing.Impl.RG.AtomicCovarianceOn

import TiltedIsing.Impl.RG.RouteBHigherBandCanonical

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Packet3 FiniteWindow.TwoRun TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBCalibrationProjectedLatticeCanonical.lean`. -/
theorem packet9RouteBProjectedLatticeScalar_hasSum_on_shortLagSelection_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (traceShortLagPickV2_1_of_approvedInputs
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    ∀ {r : ℝ}, 0 < r → r ≤ Real.pi → r ≤ P.hRun.selection.s.val / P.hRun.support.val →
      ∃ k₀ : ℝ → ℕ+, @Packet8AtomicEventuallyOn F hF P (fun A _ =>
        ∀ (B₀ : HmsosCanonicalAnalyticBulkResponse)
          (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
          (hShell : ∀ E j,
            (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
        let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
        ∀ (m : ℕ), 3 ≤ m + 1 → ∀ (η R : ℝ) (S : ℕ × ℕ → ℝ)
          (a : Fin (m + 1) → EdgeSourceProfiles), Packet10UniformAnnularEdgeProfiles η R S a →
          ∀ (k : ℕ+), k₀ R ≤ k → ∀ (lam : ℝ), 0 < lam → ∀ j : ℕ,
          let test := packet9LatticeProfiles a k
          let U := packet8NativeRunYPhysical A.trajectory
          HasSum (testedContribution U.withoutLocalMass (m := m + 1) test lam j)
            (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) test)) := by
  intro ε hε hsmall P r hr₀ hr hBand
  obtain ⟨k₀, hCancel⟩ := higherSampledBandCancellation_of_shortLag_forTrace
    hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
    hksw hPrinted ε hε hsmall hr₀ hr hBand
  have hFull := packet9RouteBLatticeScalar_hasSum_on_shortLagSelection_forTrace hBulk hL hksw hPrinted F hF
  refine ⟨k₀, ?_⟩
  filter_upwards [hFull, hCancel] with β₀ hFullAt hCancelAt
  intro hbase β hβ hb x y hx B₀ hUV hShell B m hm η R S a ha k hk lam hlam j test U
  have hLattice := hFullAt hbase β hβ hb x y hx B₀ hUV hShell m hm η R S a ha k lam hlam j
  have hRemoved := hCancelAt hbase β hβ hb x y hx lam hlam (m + 1) hm η R S a ha k hk j
  exact packet9RouteB_projectedLatticeRead_of_cancel U test lam j hLattice hRemoved

end TiltedIsing.Impl.RG.Weak51

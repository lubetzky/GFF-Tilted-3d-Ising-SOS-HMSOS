-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBHigherBandCancellation
import all TiltedIsing.Impl.RG.RouteBHigherBandCancellation
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.AtomicDensityShortLagSupply

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests

public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale

public import TiltedIsing.Impl.RG.StatementCards

public import TiltedIsing.Impl.RG.JointConvergenceCards

import all TiltedIsing.Impl.RG.AtomicCovarianceOn

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Dimers TiltedIsing.Impl.Reference.GMT17Printed

/-- Trace selection variant of the declaration at `RouteBHigherBandCancellation.lean`. -/
@[expose] def HigherBandCancellation_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hsmall : Real.sqrt 1000 * ε₀ ≤ 1 / 64) : Prop :=
  let h := traceShortLagPickV2_1_of_approvedInputs
    hF hL hP hBulk hBrouwer hksw hPrinted ε₀ hε₀ hsmall
  let P := h.choose
  ∀ {r : ℝ}, r ≤ Real.pi → r ≤ P.hRun.selection.s.val / P.hRun.support.val →
    Packet8AtomicEventuallyOn P fun M _ =>
      let U := packet8NativeRunYPhysical M.trajectory
      ∀ (lam : ℝ), 0 < lam → ∀ (m : ℕ), 3 ≤ m →
      ∀ (ε R : ℝ) (S : ℕ × ℕ → ℝ) (a : Fin m → EdgeSourceProfiles),
        Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
        let A := packet9LatticeProfiles a k
        (∀ i t, RouteBBandProfile r (fun z => A i (z,t))) →
        ∀ j : ℕ, 0 < j →
          HasSum (fun e => testedContribution U A lam j e -
            testedContribution U.withoutLocalMass A lam j e) 0

/-- Trace selection variant of the declaration at `RouteBHigherBandCancellation.lean`. -/
theorem higherBandCancellation_of_unscaled_forTrace
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hsmall : Real.sqrt 1000 * ε₀ ≤ 1 / 64)
    (hCancel :
      let h := traceShortLagPickV2_1_of_approvedInputs
        hF hL hP hBulk hBrouwer hksw hPrinted ε₀ hε₀ hsmall
      let P := h.choose
      ∀ {r : ℝ}, r ≤ Real.pi → r ≤ P.hRun.selection.s.val / P.hRun.support.val →
        Packet8AtomicEventuallyOn P fun M _ =>
          let U := packet8NativeRunYPhysical M.trajectory
          ∀ (m : ℕ), 3 ≤ m → ∀ (A : Fin m → CoefficientRgEdge → ℂ),
            (∀ i t, RouteBBandProfile r (fun z => A i (z,t))) →
            ∀ j : ℕ, 0 < j →
              HasSum (fun e : Fin m → CoefficientRgEdge =>
                (U.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
                  U.withoutLocalMass.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0) *
                    ∏ i, A i (e i)) 0) :
    HigherBandCancellation_forTrace hF hL hP hBulk hBrouwer hksw hPrinted ε₀ hε₀ hsmall := by
  intro r hr hBand
  exact (hCancel hr hBand).mono fun β₀ hM hbase β hβ hb x y hx => by
    intro lam hlam m hm ε R S a ha k A hA j hj
    have h := (hM hbase β hβ hb x y hx m hm A hA j hj).mul_left (m.factorial : ℂ)
    simp only [mul_zero] at h
    refine h.congr_fun fun e => ?_
    have hm₀ : 0 < m := by omega
    rw [testedContribution_eq_unscaled _ hm₀ A hlam j e,
      testedContribution_eq_unscaled _ hm₀ A hlam j e,
      ← mul_sub, ← sub_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

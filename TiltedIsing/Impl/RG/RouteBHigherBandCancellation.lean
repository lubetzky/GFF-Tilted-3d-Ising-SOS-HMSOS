-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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

/-- The tested scalar of an all-order run in the unscaled source units. -/
@[expose] noncomputable def testedContribution {G : KernelChart}
    (Z : Item5PrescribedExpansion G) {m : ℕ} (A : Fin m → CoefficientRgEdge → ℂ)
    (lam : ℝ) (j : ℕ) (e : Fin m → CoefficientRgEdge) : ℂ :=
  (m.factorial : ℂ) * (((lam ^ m)⁻¹ : ℝ) : ℂ) *
    (Z.routeBAllOrderScale lam).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
      ∏ i, A i (e i)

/-- Positive-shell contribution in the physical half of the low-shell calibration. -/
@[expose] def HigherBandCancellation
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hsmall : Real.sqrt 1000 * ε₀ ≤ 1 / 64) : Prop :=
  let h := packet8_shortLagSelected_of_approvedInputs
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

private theorem testedContribution_eq_unscaled {G : KernelChart}
    (U : Item5PrescribedExpansion G) {m : ℕ} (hm : 0 < m)
    (A : Fin m → CoefficientRgEdge → ℂ) {lam : ℝ} (hlam : 0 < lam)
    (j : ℕ) (e : Fin m → CoefficientRgEdge) :
    testedContribution U A lam j e =
      (m.factorial : ℂ) *
        (U.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)) := by
  have he : List.ofFn e ≠ [] := by
    intro h
    have hz : m = 0 := by simpa only [List.length_ofFn, List.length_nil] using congrArg List.length h
    omega
  have h := U.routeBAllOrderScale_restore hlam j (List.ofFn e) he 0 Fin.elim0 Fin.elim0
  rw [List.length_ofFn] at h
  unfold testedContribution
  rw [mul_assoc (m.factorial : ℂ), h, mul_assoc]

private theorem higherBandCancellation_of_unscaled
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hsmall : Real.sqrt 1000 * ε₀ ≤ 1 / 64)
    (hCancel :
      let h := packet8_shortLagSelected_of_approvedInputs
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
    HigherBandCancellation hF hL hP hBulk hBrouwer hksw hPrinted ε₀ hε₀ hsmall := by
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

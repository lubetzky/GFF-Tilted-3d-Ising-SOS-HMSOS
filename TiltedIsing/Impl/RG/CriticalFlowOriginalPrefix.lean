-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMatchedSampledReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTrialProduction
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import Mathlib.Tactic

/-! # Match the actual outgoing divisors from the incoming local prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A fixed finite prefix of matched original readouts identifies every
pairing through that prefix and the next field divisor. Only the incoming
quartics are used to find the ratios (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_originalSettings_of_localPrefix
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (H : SourceCriticalHistory) (j : ℕ) :
    let D := physicalNativeShellChart A
    let D' := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
    let g := criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    (∀ k, criticalComplexScalarHistory D (fun n => (H.lambda n : ℂ)) k = (R.z k : ℂ)) →
    (∀ k ≤ j, (PhysicalT2BulkHistory.prescription A V).localCoefficients k =
      P.localCoefficients k) →
    ∀ k ≤ j, PhysicalT2BulkHistory.shells A V k = g k ∧
      PhysicalT2BulkHistory.divisor A V k = ζ k := by
  intro D D' R ζ P g hzReal hLocal
  let z₀ k := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  let q k := ((PhysicalT2BulkHistory.state A V k).1 (Fin.last k)).1.2.2
  let l k := (H.lambda k : ℂ)
  have hq (k : ℕ) (hk : k ≤ j) : q k = l k := by
    have h := congrArg JetLocalCoefficients.quartic (hLocal k hk)
    cases k with
    | zero => exact h
    | succ k => exact h
  have hPrefix (k : ℕ) (hk : k ≤ j+1) :
      criticalComplexScalarHistory D q k = criticalComplexScalarHistory D l k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [criticalComplexScalarHistory,criticalComplexScalarHistory]
      | succ k =>
        rw [criticalComplexScalarHistory_succ_eq_prefix, criticalComplexScalarHistory_succ_eq_prefix]
        have hQ : (fun i : Fin (k+1) => q i.val) = fun i => l i.val :=
          funext fun i => hq i.val ((Nat.le_of_lt_succ i.isLt).trans (Nat.le_of_succ_le_succ hk))
        have hZ : (fun i : Fin (k+1) => criticalComplexScalarHistory D q i.val) =
            fun i => criticalComplexScalarHistory D l i.val :=
          funext fun i => ih i.val i.isLt (i.isLt.le.trans hk)
        rw [hQ,hZ]
  have hz (k : ℕ) (hk : k ≤ j+1) : z₀ k = (R.z k : ℂ) :=
    (physicalItem4_causalRatios_eq_generated A V k).symm.trans
      ((hPrefix k hk).trans (hzReal k))
  have hShell (k : ℕ) (hk : k ≤ j) : criticalComplexShells D z₀ false k =
      criticalComplexShells D (fun n => (R.z n : ℂ)) false k := by
    have hs (n : ℕ) (hn : n ≤ k) := hz n ((hn.trans hk).trans (Nat.le_succ j))
    have hCum := criticalComplexCumulativeNormalization_congr_prefix (j := k-1)
      (fun n hn => hs n (hn.trans (Nat.sub_le _ _)))
    funext w p
    simp only [criticalComplexShells,hs k le_rfl,hCum]
  intro k hk
  have h := congrFun (physicalItem4_trialShells_eq_production A V) k
  have hReal := criticalComplexShells_ofReal D R.z R.z_zero false k
  refine ⟨h.symm.trans ((hShell k hk).trans hReal),?_⟩
  change 1 + z₀ (k+1) = 1 + (R.z (k+1) : ℂ)
  rw [hz (k+1) (Nat.succ_le_succ hk)]

end TiltedIsing.Impl.RG.Packet3

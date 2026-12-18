-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnary
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBranchClasses
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import Mathlib.Tactic

/-! # Substitution of a prepared class at an inherited unary vertex -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual unary fibre may use any finite-norm representative of
the assembled child on the common incoming plateau. The carry and all
signed self-contraction data use that same representative. -/
theorem printedPreparedOutputUnary_hasSum_of_preparedClass {j : ℕ}
    (D : InfraredShellData) (s : ShellHistory (j + 1))
    (hz : ‖KernelChart.z (preparedParentCellFiniteHistory s)‖ < 1)
    (R : KernelRoots chartCellFermi)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ)
    (hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (child : R.Ix → ShellTree j) (τ : ShellTree j)
    (hMass : (∑' i : {i : R.Ix // child i = τ},
      (R.term i.val).normAt Q.κ Q.ρ Q.s) < ⊤)
    (L : JetKernel chartCellFermi) (hL : L.FiniteAt Q.κ Q.ρ Q.s)
    (hCL : (JetKernel.tsum (fun i : {i : R.Ix // child i = τ} => R.term i.val)).LowEquivalent
      (chartCellSamplingRadius D (j + 1)) L)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let fresh := preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1
    let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let O := (R.insert fresh).contract g
    let φ := preparedParentCellProbe D q
    HasSum (fun i : {i : O.Ix // printedPreparedOutputTree child i = .inr (.inl τ)} =>
      (O.term i.val).lowForm (2 * d) φ)
      (L.lowForm (2 * d) φ + ∑' k : JetKernelOneStepCanonicalSelfIndex,
        (JetKernel.oneStepCanonicalSelf g k L).lowForm (2 * d) φ) := by
  intro fresh g O φ
  let C := JetKernel.tsum (fun i : {i : R.Ix // child i = τ} => R.term i.val)
  have hC : C.FiniteAt Q.κ Q.ρ Q.s := (JetKernel.tsum_normAt_le _ _ _ _).trans_lt hMass
  have hφ := preparedParentCellProbe_summableFirst D (by omega) q
  have h := printedPreparedOutputUnary_hasSum_of_childMass R fresh g Q S hκ hreserve child τ
    hMass (2 * d) φ hφ
  have hcarry : C.lowForm (2 * d) φ = L.lowForm (2 * d) φ :=
    (hCL.mono (receivingSamplingRadius_succ_le D (j + 1) (Nat.succ_pos j))) (2 * d) φ hφ
  have hfast (k : JetKernelOneStepCanonicalSelfIndex) :
      (JetKernel.oneStepCanonicalSelf g k C).lowForm (2 * d) φ =
        (JetKernel.oneStepCanonicalSelf g k L).lowForm (2 * d) φ :=
    positiveShell_datum_lowForm_congr (k := 0) D (preparedParentCellFiniteHistory s) hz Q S
      k.datum (fun _ => C) (fun _ => L) (fun _ => hC) (fun _ => hL) (fun _ => hCL) d q
  change HasSum _ (C.lowForm (2 * d) φ + ∑' k : JetKernelOneStepCanonicalSelfIndex,
    (JetKernel.oneStepCanonicalSelf g k C).lowForm (2 * d) φ) at h
  rwa [hcarry, tsum_congr hfast] at h

end TiltedIsing.Impl.Reference.GMT17Printed

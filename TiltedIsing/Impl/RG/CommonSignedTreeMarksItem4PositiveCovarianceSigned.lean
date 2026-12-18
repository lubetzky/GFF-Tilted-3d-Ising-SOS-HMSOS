-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFreshCovarianceSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksShellChildDifferential

import Mathlib.Tactic

/-! # Signed covariance reassembly at a positive shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_sineFreshSelfInput_term_eq (D : KernelChart) {k : ℕ}
    (H : Hist (k + 1)) (R : KernelRoots D.p) :
    (show Unit ⊕ Unit ⊕ Unit ⊕ R.Ix → JetKernel D.p from (D.sineFreshSelfInput H R).term) =
      (D.taylorMarkInput H R).term := by
  funext a
  rcases a with a | a | a | a
  · exact (oldUnitQuartic_eq D.p (1 + KernelChart.z H) (H (Fin.last (k + 1))).1.2.2).symm
  · rfl
  · rfl
  · rfl

/-- Positive unary covariance births use the same old-unit input as the
grouped differential. The selected occurrence and normalization are
retained by the signed regrouping. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_positiveUnary_hasSum_of_oldUnitMass
    (D : KernelChart) {k : ℕ} (H : Hist (k + 1)) (R : KernelRoots D.p)
    (Q : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData D.p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ))
    (hd : 0 < d)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let ζ := 1 + KernelChart.z H
    let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let F (w : FreshSelfMarkIndex (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)) :=
      (wickFreshSelfRoot g dg Q.s ζ (D.sineFreshSelfInput H R).term w).value (n + 2) α x
    (∑' i, (U.term i).normAt Q.κ Q.ρ Q.s) < ⊤ →
    Summable F →
    HasSum (fun a : JetKernelOneStepCanonicalSelfIndex =>
      ζ⁻¹ ^ ((n + 2) / 2) * signedCovarianceDatumCoefficient a.datum g dg Q.s cΓ
        (fun _ => JetKernel.tsum U.term) (n + 2) α x) (∑' w, F w) := by
  intro ζ U F hU hF
  have hterm :
      (show Unit ⊕ Unit ⊕ Unit ⊕ R.Ix → JetKernel D.p from (D.sineFreshSelfInput H R).term) =
        U.term := item4_sineFreshSelfInput_term_eq D H R
  have hF' : F = fun w => (wickFreshSelfRoot g dg Q.s ζ U.term w).value (n + 2) α x := by
    exact congrArg (fun K : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix → JetKernel D.p =>
      fun w => (wickFreshSelfRoot g dg Q.s ζ K w).value (n + 2) α x) hterm
  rw [hF'] at hF ⊢
  exact wickFreshSelf_hasSum_signedCovariance_of_finiteMass Q S T hd U.term hU ζ n α x hF

/-- Taylor branching births regroup at the actual old-unit input with the
ordered tuples and the marked Wick datum kept until summation.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_positiveTaylorBranch_hasSum_of_oldUnitMass
    (D : KernelChart) {k : ℕ} (H : Hist (k + 1)) (R : KernelRoots D.p)
    (Q : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData D.p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ))
    (hd : 0 < d)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let ζ := 1 + KernelChart.z H
    let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let F (w : PlainBranchMarkIndex (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)) :=
      (wickMarkedRoot g dg Q.s ζ w.1.2.1.family w.1.2.1.mask
        (fun i => (D.taylorMarkInput H R).term (w.1.2.2 i)) w.2).value (n + 2) α x
    (∑' i, (U.term i).normAt Q.κ Q.ρ Q.s) < ⊤ →
    Summable F →
    HasSum (fun a : (r : ℕ) × JetKernelOneStepColorDatum (r + 2) =>
      ζ⁻¹ ^ ((n + 2) / 2) * signedCovarianceDatumCoefficient a.2 g dg Q.s cΓ
        (fun _ => JetKernel.tsum U.term) (n + 2) α x) (∑' w, F w) := by
  intro ζ U F hU hF
  exact wickMarkedPlainBranch_hasSum_signedCovariance_of_finiteMass Q S T hd U.term hU ζ n α x hF

end TiltedIsing.Impl.RG.Packet3

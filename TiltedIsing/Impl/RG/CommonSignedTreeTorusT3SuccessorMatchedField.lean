-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMatchedPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrefixRestriction
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Tactic

/-! # Equality of the canonical field choices on a matched native prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

private theorem nativePrefix_quartic_ratio
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ) (i : Fin (j+1)) :
    quarticPrefix (PhysicalT2BulkHistory.state A V j).1 i =
      ((PhysicalT2BulkHistory.prescription A V).localCoefficients i.val).quartic ∧
    ratioPrefix (PhysicalT2BulkHistory.state A V j).1 i =
      if i.val = 0 then 0 else PhysicalT2BulkHistory.divisor A V (i.val-1) - 1 := by
  let C := physicalKernelChart A false
  let seed := jetFlowLocalEncode (V.localReadout (infraredScale C.shell 0))
  have h := C.referenceGenerated_prefix_eq (physicalT2ReferenceScalar A) V seed j i
  have hLast := C.referenceGenerated_prefix_eq (physicalT2ReferenceScalar A) V seed
    i.val (Fin.last i.val)
  have hRestrict : (PhysicalT2BulkHistory.state A V j).1 i =
      (PhysicalT2BulkHistory.state A V i.val).1 (Fin.last i.val) := h.trans hLast.symm
  simp only [quarticPrefix, ratioPrefix, hRestrict]
  generalize i.val = k
  cases k with
  | zero =>
    simp only [ite_true]
    exact ⟨rfl, rfl⟩
  | succ k =>
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    change _ = 1 + KernelChart.z (PhysicalT2BulkHistory.state A V (k+1)).1 - 1
    rw [add_sub_cancel_left]
    rfl

private theorem nativeReferenceRatio_eq_real_of_prefix
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (l : ℕ → ℝ)
    (j : ℕ) (hField : FieldUnitsAt A V j) :
    let D := physicalNativeShellChart A
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    let u := PhysicalT2BulkHistory.state A V j
    (∀ i : Fin (j+1), quarticPrefix u.1 i = (l i.val : ℂ)) →
    (∀ i : Fin (j+1), ratioPrefix u.1 i = (R.z i.val : ℂ)) →
    PhysicalT2BulkHistory.divisor A V j = 1 + (R.z (j+1) : ℂ) := by
  intro D R u hQuartic hRatio
  let C := physicalKernelChart A false
  let Q := physicalT2ExtendPrefix (quarticPrefix u.1)
  let Z := physicalT2ExtendPrefix (ratioPrefix u.1)
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory Q)
    (JetKernel.zero D.shell.p) Z true j
  let z := KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1
  let s := infraredScale D.shell (j+1)
  have hU : U = criticalCanonicalReferenceUnrescaled D l R.z j := by
    rw [criticalCanonicalReferenceUnrescaled_eq_complex D l R.z R.z_zero j]
    have hQ (k : ℕ) (hk : k ≤ j) : Q k = (l k : ℂ) := by
      simpa only [Q, physicalT2ExtendPrefix, dite_eq_left hk] using hQuartic ⟨k, Nat.lt_succ_of_le hk⟩
    have hZ (k : ℕ) (hk : k ≤ j) : Z k = (R.z k : ℂ) := by
      simpa only [Z, physicalT2ExtendPrefix, dite_eq_left hk] using hRatio ⟨k, Nat.lt_succ_of_le hk⟩
    change criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory Q)
      (JetKernel.zero D.shell.p) Z true j = _
    rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D Z j hQ,
      criticalComplexCanonicalUnrescaled_congr_prefix D _ _ true j hZ]
  have hCommon (w a : Fin 2) : (U.localReadout s).slope w a =
      z * linearDispersion D.shell w (jetMomentumBasis a) :=
    hField.2.2.1 w a
  have hIm := coefficientRgReferenceScalar_im_eq_zero_of_commonSlope D l R.z j
    ⟨z, fun w => hU ▸ hCommon w 0⟩
  have hL : linearDispersion D.shell 0 (jetMomentumBasis 0) ≠ 0 := (physicalSlopeUnit A).ne_zero
  have hRead : ((criticalCanonicalReferenceUnrescaled D l R.z j).localReadout s).slope 0 0 /
      linearDispersion D.shell 0 (jetMomentumBasis 0) = z := by
    rw [← hU, hCommon, mul_div_cancel_right₀ _ hL]
  have hz : R.z (j+1) = z.re := by
    have hp (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j+1) => f i.val) k = f k := by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    rw [(R.step j).1]
    change criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D (criticalExtendPrefix (fun i : Fin (j+1) => l i.val))
        (criticalExtendPrefix (fun i : Fin (j+1) => R.z i.val)) j) = _
    rw [criticalCanonicalReferenceUnrescaled_congr_prefix D j (hp l) (hp R.z)]
    exact congrArg Complex.re hRead
  have hzi : z.im = 0 := hRead ▸ hIm
  have hzc : (R.z (j+1) : ℂ) = z :=
    Complex.ext (by rw [Complex.ofReal_re, hz]) (by rw [Complex.ofReal_im, hzi])
  change 1 + z = _
  rw [hzc]

private theorem nativeShell_eq_matched_of_divisors
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput (physicalNativeShellChart A) κFlow ρFlow)
    (hCausal : O.FlowIsCausal)
    (hDiv : ∀ k < j, PhysicalT2BulkHistory.divisor A V k = O.prescribedHistory.normalization k) :
    PhysicalT2BulkHistory.shells A V j = O.normalizedShells j := by
  let D := physicalNativeShellChart A
  obtain ⟨t, x, _, _, _, _, _, _, hShell, hHist, _⟩ := hCausal
  let H := sourceCriticalHistoryOfCoordinates t x
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let u := (PhysicalT2BulkHistory.state A V j).1
  have hz (k : ℕ) (hk : k ≤ j) : physicalShellRatio u k = (R.z k : ℂ) := by
    have hi := (nativePrefix_quartic_ratio A V j ⟨k, Nat.lt_succ_of_le hk⟩).2
    simp only [ratioPrefix] at hi
    rw [physicalShellRatio, dite_eq_left hk, hi]
    cases k with
    | zero => simp only [ite_true, R.z_zero, Complex.ofReal_zero]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hDiv k (Nat.lt_of_succ_le hk)]
      have hη : O.prescribedHistory.normalization k = 1 + (R.z (k+1) : ℂ) :=
        congrArg (fun P : JetKernelPrescribedHistory => P.normalization k) hHist
      rw [hη, add_sub_cancel_left]
  have hCum (k : ℕ) :
      criticalComplexCumulativeNormalization (fun i => (R.z i : ℂ)) k = (R.Z k : ℂ) := by
    induction k with
    | zero => simp only [criticalComplexCumulativeNormalization, R.Z_zero, Complex.ofReal_one]
    | succ k ih =>
      rw [criticalComplexCumulativeNormalization, ih, (R.step k).2,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  have hZ : criticalComplexCumulativeNormalization (physicalShellRatio u) (j-1) =
      (R.Z (j-1) : ℂ) :=
    (criticalComplexCumulativeNormalization_congr_prefix (j-1)
      (fun k hk => hz k (hk.trans (Nat.sub_le _ _)))).trans (hCum _)
  change O.normalizedShells = criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
    at hShell
  rw [hShell, criticalCausalShells_eq_outer D R.z R.Z R.z_zero R.Z_zero false j]
  funext w q
  change criticalComplexShells D (physicalShellRatio u) false j w q = _
  simp only [criticalComplexShells, hz j le_rfl, hZ]

/-- Align the native and matched histories on a finite prefix.
The common reference slope makes the native complex scalar real.
The cumulative normalization of those ratios then fixes each shell. -/
theorem physicalT3_matched_prefix_of_seed_and_dictionary
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (J : ℕ)
    {κFlow ρFlow : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput (physicalNativeShellChart A) κFlow ρFlow)
    (hCausal : O.FlowIsCausal) (hV : V.PhysicalReal) (hSeed : O.initialInteraction = V)
    (hField : ∀ j < J, FieldUnitsAt A V j) (hAction : ∀ j ≤ J, SlowQuotientAt A V j) :
    (∀ j ≤ J, (PhysicalT2BulkHistory.prescription A V).localCoefficients j =
      O.prescribedHistory.localCoefficients j) ∧
    (∀ j ≤ J, PhysicalT2BulkHistory.shells A V j = O.normalizedShells j) ∧
    ∀ j < J, PhysicalT2BulkHistory.divisor A V j = O.prescribedHistory.normalization j
    := by
  let D := physicalNativeShellChart A
  have hDiv (j : ℕ) (hj : j < J) :
      PhysicalT2BulkHistory.divisor A V j = O.prescribedHistory.normalization j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hd (k : ℕ) (hk : k < j) := ih k hk (hk.trans hj)
      have hLoc := physicalT3_prescription_eq_matched_of_seed_and_prefix A V j O hCausal hV hSeed
        (fun k hk => nativeShell_eq_matched_of_divisors A V k O hCausal
          (fun n hn => hd n (hn.trans hk))) hd
        (fun k hk => hAction k (hk.trans hj.le))
      obtain ⟨t, x, _, _, _, _, _, _, _, hHist, _⟩ := hCausal
      let H := sourceCriticalHistoryOfCoordinates t x
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      have hNorm (k : ℕ) : O.prescribedHistory.normalization k = 1 + (R.z (k+1) : ℂ) :=
        congrArg (fun P : JetKernelPrescribedHistory => P.normalization k) hHist
      rw [hNorm]
      apply nativeReferenceRatio_eq_real_of_prefix A V H.lambda j (hField j hj)
      · intro i
        rw [(nativePrefix_quartic_ratio A V j i).1, hLoc i.val (Nat.le_of_lt_succ i.isLt)]
        exact congrArg (fun P : JetKernelPrescribedHistory => (P.localCoefficients i.val).quartic) hHist
      · intro i
        rw [(nativePrefix_quartic_ratio A V j i).2]
        have hi := i.isLt
        generalize i.val = k at hi ⊢
        cases k with
        | zero =>
          change (0 : ℂ) = (R.z 0 : ℂ)
          rw [R.z_zero, Complex.ofReal_zero]
        | succ k =>
          rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hd k (by omega),
            hNorm, add_sub_cancel_left]
  have hShell (j : ℕ) (hj : j ≤ J) := nativeShell_eq_matched_of_divisors A V j O hCausal
    (fun k hk => hDiv k (hk.trans_le hj))
  exact ⟨physicalT3_prescription_eq_matched_of_seed_and_prefix A V J O hCausal hV hSeed
    (fun k hk => hShell k hk.le) hDiv hAction, hShell, hDiv⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

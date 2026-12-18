-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexMarkedComparison
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvexControl
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Summing replacements of the actual complex reference shells

See the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. Vary one covariance at a time inside the canonical
recursion. All intermediate histories use the same quartic endpoints
and the same scalar field changes, including the terminal field change.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Prescribed endpoints and the field ratios before the terminal readout. -/
@[expose] noncomputable def criticalComplexCurvatureHistory
    (l z : ℕ → ℂ) (j : ℕ) : JetKernelPrescribedHistory :=
  ⟨fun i => ⟨fun w => ((criticalComplexPureHistory l).q i).1 w / 2,
    ((criticalComplexPureHistory l).q i).2, l i⟩,
    fun i => if i < j then 1 + z (i + 1) else 1⟩

/-- The pure quartic recursion with specified pairings, read in the
terminal normalized fields. -/
@[expose] noncomputable def criticalComplexPureOutputOfPairings
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p) : JetFlowLocalVector :=
  letI _sampling : JetSamplingKernel := jetF54SamplingKernel D
  let H := criticalComplexCurvatureHistory l z j
  let G := jetKernelCanonicalIntegration g
  let U := G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j)
  jetFlowLocalEncode ((U.normalize (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1)))

/-- The curvature comparison path at step `k`, with full covariances
already installed below `k` and reference covariances above `k`. -/
@[expose] noncomputable def criticalComplexCurvaturePath
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j k : ℕ) (t : ℂ) :
    JetFlowLocalVector :=
  let ref i := sourceRGShellPairing D (criticalComplexShells D z true i)
  let full i := sourceRGShellPairing D (criticalComplexShells D z false i)
  criticalComplexPureOutputOfPairings D l z j fun i =>
    if i < k then full i else if i = k then jetPropagatorMarkConvex (ref i) (full i) t else ref i

private theorem criticalComplexPureOutputOfPairings_congr_prefix
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
    {g g' : ℕ → JetKernelOneStepPairingData D.shell.p} (hg : ∀ i ≤ j, g i = g' i) :
    criticalComplexPureOutputOfPairings D l z j g =
      criticalComplexPureOutputOfPairings D l z j g' := by
  let sampling : JetSamplingKernel := jetF54SamplingKernel D
  let H := criticalComplexCurvatureHistory l z j
  let G := jetKernelCanonicalIntegration g
  let G' := jetKernelCanonicalIntegration g'
  let V := JetKernel.zero D.shell.p
  have hout : G.integration j (G.flowInput D.shell H V j) =
      G'.integration j (G'.flowInput D.shell H V j) := by
    change (jetKernelCanonicalIntegration g).integration j (G.flowInput D.shell H V j) =
      (jetKernelCanonicalIntegration g').integration j (G'.flowInput D.shell H V j)
    rw [canonicalIntegration_congr_step j (hg j le_rfl)]
    have hflow := canonicalIrrelevantFlow_congr_prefix D.shell V j
      (g := g) (g' := g') (H := H) (H' := H)
      (fun i hi => hg i hi.le) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [JetKernelIntegration.flowInput, G, G', hflow]
  change jetFlowLocalEncode (((G.integration j (G.flowInput D.shell H V j)).normalize
    (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1))) =
      jetFlowLocalEncode (((G'.integration j (G'.flowInput D.shell H V j)).normalize
        (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1)))
  rw [hout]

private theorem criticalComplexPureOutputOfPairings_eq_outputReadout
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (ref : Bool) :
    criticalComplexPureOutputOfPairings D l z j
      (fun i => sourceRGShellPairing D (criticalComplexShells D z ref i)) =
      criticalComplexOutputReadout D (criticalComplexPureHistory l) (JetKernel.zero D.shell.p)
        z ref j := by
  simp only [criticalComplexPureOutputOfPairings, criticalComplexOutputReadout,
    criticalComplexCanonicalUnrescaled, sourceRGIntegration, sourceRGShellPairing,
    criticalComplexPureHistory, criticalComplexCurvatureHistory]

private theorem criticalComplexCurvatureConvex_zero_one
    {p : Fin 2 → ℝ × ℝ} (g h : JetKernelOneStepPairingData p) :
    jetPropagatorMarkConvex g h 0 = g ∧ jetPropagatorMarkConvex g h 1 = h := by
  constructor <;> apply jetPropagatorMark_pairing_ext <;>
    funext l m <;> simp [jetPropagatorMarkConvex_value]

/-- The steps of the curvature comparison join at the intermediate
histories. This identity concerns the full normalized readout. -/
theorem criticalComplexCurvaturePath_join
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j k : ℕ) :
    criticalComplexCurvaturePath D l z j k 1 =
      criticalComplexCurvaturePath D l z j (k + 1) 0 := by
  unfold criticalComplexCurvaturePath
  have h (g h : JetKernelOneStepPairingData D.shell.p) :=
    criticalComplexCurvatureConvex_zero_one g h
  simp only [(h _ _).1, (h _ _).2]
  have hp : (fun i => if i < k then sourceRGShellPairing D (criticalComplexShells D z false i)
      else if i = k then sourceRGShellPairing D (criticalComplexShells D z false i)
      else sourceRGShellPairing D (criticalComplexShells D z true i)) =
      (fun i => if i < k + 1 then sourceRGShellPairing D (criticalComplexShells D z false i)
      else if i = k + 1 then sourceRGShellPairing D (criticalComplexShells D z true i)
      else sourceRGShellPairing D (criticalComplexShells D z true i)) := by
    funext i
    split_ifs <;> first | rfl | omega
  rw [hp]

/-- Restart a suffix with the sampling operator of the actual history.
The initial irrelevant kernel has already been trimmed. -/
@[expose] noncomputable def jetFlowSampledSuffix [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) : ℕ → JetKernel p
  | 0 => I
  | n + 1 => ((G.integration (k + n)
      ((JetKernel.localize p (infraredScale D (k + n)) (H.localCoefficients (k + n))).add
        (jetFlowSampledSuffix G D H k I n))).normalize (H.normalization (k + n))).trim
          D (k + n + 1)

private theorem jetFlowSampledSuffix_eq_irrelevantFlow [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (G R : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (Z : JetKernel p) (k n : ℕ)
    (hg : ∀ i, k ≤ i → ∀ V, G.integration i V = R.integration i V) :
    G.irrelevantFlow D H Z (k + n) =
      jetFlowSampledSuffix R D H k (G.irrelevantFlow D H Z k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_succ, JetKernelIntegration.irrelevantFlow_succ,
      JetKernelIntegration.flowOutput, JetKernelIntegration.flowInput, ih,
      jetFlowSampledSuffix, hg (k + n) (Nat.le_add_right _ _)]

/-- Every curvature mark strictly before the terminal scale enters the
reference suffix through one normalized, trimmed shell output. The incoming
kernel on the marked shell is independent of the interpolation parameter. -/
theorem criticalComplexCurvaturePath_eq_referenceSuffix
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (k n : ℕ) (t : ℂ) :
    letI _sampling : JetSamplingKernel := jetF54SamplingKernel D
    let j := k + 1 + n
    let H := criticalComplexCurvatureHistory l z j
    let r i := sourceRGShellPairing D (criticalComplexShells D z true i)
    let f i := sourceRGShellPairing D (criticalComplexShells D z false i)
    let R := jetKernelCanonicalIntegration r
    let F := jetKernelCanonicalIntegration f
    let M := jetKernelCanonicalIntegration (fun _ => jetPropagatorMarkConvex (r k) (f k) t)
    let V := F.flowInput D.shell H (JetKernel.zero D.shell.p) k
    let I := ((M.integration k V).normalize (H.normalization k)).trim D.shell (k + 1)
    let U := R.integration j ((JetKernel.localize D.shell.p (infraredScale D.shell j)
      (H.localCoefficients j)).add (jetFlowSampledSuffix R D.shell H (k + 1) I n))
    criticalComplexCurvaturePath D l z j k t =
      jetFlowLocalEncode ((U.normalize (1 + z (j + 1))).localReadout
        (infraredScale D.shell (j + 1))) := by
  let sampling : JetSamplingKernel := jetF54SamplingKernel D
  intro j H r f R F M V I U
  let a i := if i < k then f i else if i = k then jetPropagatorMarkConvex (r i) (f i) t else r i
  let A := jetKernelCanonicalIntegration a
  let Z := JetKernel.zero D.shell.p
  have hap (i : ℕ) (hi : i < k) : a i = f i := if_pos hi
  have har (i : ℕ) (hi : k + 1 ≤ i) : a i = r i := by
    dsimp only [a]
    rw [if_neg (by omega), if_neg (by omega)]
  have hak : a k = jetPropagatorMarkConvex (r k) (f k) t := by simp [a]
  have hV : A.flowInput D.shell H Z k = V := by
    unfold V JetKernelIntegration.flowInput
    rw [canonicalIrrelevantFlow_congr_prefix D.shell Z k (g := a) (g' := f) hap
      (fun _ _ => rfl) (fun _ _ => rfl)]
  have hI : A.irrelevantFlow D.shell H Z (k + 1) = I := by
    unfold I
    rw [A.irrelevantFlow_succ, JetKernelIntegration.flowOutput, hV]
    rw [canonicalIntegration_congr_step (g := a)
      (g' := fun _ => jetPropagatorMarkConvex (r k) (f k) t) k hak]
  have hJ : A.irrelevantFlow D.shell H Z j = jetFlowSampledSuffix R D.shell H (k + 1) I n :=
    (jetFlowSampledSuffix_eq_irrelevantFlow A R D.shell H Z (k + 1) n
      (fun i hi => canonicalIntegration_congr_step (g := a) (g' := r) i (har i hi))).trans
      (congrArg (fun J => jetFlowSampledSuffix R D.shell H (k + 1) J n) hI)
  have hU : A.integration j (A.flowInput D.shell H Z j) = U := by
    unfold U JetKernelIntegration.flowInput
    rw [hJ]
    exact canonicalIntegration_congr_step (g := a) (g' := r) j
      (har j (Nat.le_add_right _ _)) _
  change jetFlowLocalEncode (((A.integration j (A.flowInput D.shell H Z j)).normalize
    (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1))) = _
  exact congrArg (fun W : JetKernel D.shell.p => jetFlowLocalEncode
    ((W.normalize (1 + z (j + 1))).localReadout (infraredScale D.shell (j + 1)))) hU

/-- The curvature part of the complex local jet comparison is bounded
by the sum of derivative bounds for the actual single-shell paths.
The named derivative hypothesis is the remaining analytic estimate
on each path in the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. -/
theorem criticalComplexCurvatureComparison_le_of_shellMarks
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (B : ℕ → ℝ)
    (hmarks : ∀ k ≤ j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ v : JetFlowLocalVector,
        HasDerivWithinAt (fun x : ℝ => criticalComplexCurvaturePath D l z j k (x : ℂ))
          v (Set.Icc 0 1) t ∧ ‖v‖ ≤ B k) :
    ‖criticalComplexOutputReadout D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z false j -
      criticalComplexOutputReadout D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j‖ ≤ ∑ k ∈ Finset.range (j + 1), B k := by
  classical
  let V := JetKernel.zero D.shell.p
  let P k := criticalComplexCurvaturePath D l z j k 0
  have hstart : P 0 = criticalComplexOutputReadout D (criticalComplexPureHistory l) V z true j := by
    rw [← criticalComplexPureOutputOfPairings_eq_outputReadout]
    unfold P criticalComplexCurvaturePath
    apply criticalComplexPureOutputOfPairings_congr_prefix
    intro i _
    simp only [Nat.not_lt_zero, ite_false, (criticalComplexCurvatureConvex_zero_one _ _).1, ite_self]
  have hend : P (j + 1) = criticalComplexOutputReadout D (criticalComplexPureHistory l) V z false j := by
    rw [← criticalComplexPureOutputOfPairings_eq_outputReadout]
    unfold P criticalComplexCurvaturePath
    apply criticalComplexPureOutputOfPairings_congr_prefix
    intro i hi
    rw [ite_eq_left (Nat.lt_succ_of_le hi)]
  have hstep (k : ℕ) (hk : k ≤ j) : ‖P (k + 1) - P k‖ ≤ B k := by
    let v (t : ℝ) := if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      Classical.choose (hmarks k hk t ht) else 0
    have hv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun x : ℝ => criticalComplexCurvaturePath D l z j k (x : ℂ))
          (v t) (Set.Icc 0 1) t ∧ ‖v t‖ ≤ B k := by
      simpa only [v, dite_eq_left ht] using (Classical.choose_spec (hmarks k hk t ht))
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hv t ht).1) (fun t ht => (hv t ⟨ht.1, ht.2.le⟩).2)
    change ‖criticalComplexCurvaturePath D l z j (k + 1) 0 -
      criticalComplexCurvaturePath D l z j k 0‖ ≤ _
    rw [← criticalComplexCurvaturePath_join D l z j k]
    simpa only [Complex.ofReal_one, Complex.ofReal_zero] using hb
  change ‖_ - _‖ ≤ _
  rw [← hend, ← hstart, ← Finset.sum_range_sub P (j + 1)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk =>
    hstep k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- The direction bounds of Proposition 5.21 [`prop:conditional-beta-comparison`] assemble on the concrete
complex history. The mark assumption is on derivatives of the actual
single-shell paths. The remaining named estimates are the initial
endpoint contribution, the quadratic endpoint contribution after
removing the outer-chart carry, and the scalar reference jet and field
ratio. The conversion to beta units doubles the marked bound. -/
theorem sourceCriticalComplexNonreferenceBeta_le_of_shellMarks
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalComplexHistory) (j : ℕ)
    (a ε δ C B : ℝ) (d : ℕ → ℝ) :
    let z := criticalComplexScalarHistory D H.lambda
    let ζ := 1 + z (j + 1)
    let ref := criticalComplexPureHistory H.lambda
    let E := JetKernel.zero D.shell.p
    let F := criticalComplexOutputReadout D H V z false j
    let F₀ := criticalComplexOutputReadout D H E z false j
    let Fᵣ := criticalComplexOutputReadout D ref E z false j
    let R := criticalComplexOutputReadout D ref E z true j
    let Q : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
    ‖z (j + 1)‖ ≤ 1 / 2 →
    4 * ‖z (j + 1)‖ ≤ B * ε ^ 2 →
    R.1 = 0 →
    (∀ w i, R.2.1 w i = z (j + 1) * linearDispersion D.shell w (jetMomentumBasis i) / ζ) →
    ‖F - F₀‖ ≤ C * (δ * a ^ j) →
    ‖F₀ - Fᵣ - Q‖ ≤ C * ε * (∑ k ∈ Finset.range (j + 1), a ^ (j - k) * ‖H.q k‖) →
    (∀ k ≤ j, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ v : JetFlowLocalVector,
        HasDerivWithinAt (fun x : ℝ => criticalComplexCurvaturePath D H.lambda z j k (x : ℂ))
          v (Set.Icc 0 1) t ∧ ‖v‖ ≤ C * ε * (a ^ (j - k) * d k)) →
    ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
      2 * C * (δ * a ^ j + ε * ∑ k ∈ Finset.range (j + 1), a ^ (j - k) * (‖H.q k‖ + d k)) +
        B * ε ^ 2 * ‖H.q j‖ := by
  intro z ζ ref E F F₀ Fᵣ R Q hz hratio hmass hslope hinit hquad hmark
  let S := Finset.range (j + 1)
  have hcurv : ‖Fᵣ - R‖ ≤ C * ε * ∑ k ∈ S, a ^ (j - k) * d k := by
    rw [Finset.mul_sum]
    exact criticalComplexCurvatureComparison_le_of_shellMarks D H.lambda z j
      (fun k => C * ε * (a ^ (j - k) * d k)) hmark
  have hbound := sourceCriticalComplexNonreferenceBeta_le_of_direction_bounds D V H j
    _ _ _ hz hmass hslope hinit hquad hcurv
  refine hbound.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hratio (norm_nonneg (H.q j)))).trans_eq ?_)
  simp only [S, mul_add, Finset.sum_add_distrib]
  ring

end TiltedIsing.Impl.RG

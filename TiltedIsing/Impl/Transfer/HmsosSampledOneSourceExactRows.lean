-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # Position summability and readout for exact one-source coefficient rows -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory

/-- A weighted source chart gives absolute summability of each fixed
positive even coefficient row. At a zero-jet bilinear contact the
weight vanishes and only a single finite coefficient must be restored
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRow_norm_summable_of_weightedCoordinates
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      K (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (α : Fin (2 * k + 2) → JetLeg) :
    Summable fun x => ‖K (2 * k + 2) α x‖ := by
  let row (x : Fin (2 * k + 2) → ℤ × ℤ) : SourceRGRawSourceIndex := ⟨k, α, x⟩
  have hrow : Function.Injective row := fun _ _ h =>
    congrArg Prod.snd (Sigma.mk.inj h).2.eq
  obtain ⟨C, -, hC⟩ := sourceRGRawOutgoingTest_le_of_bounded hκ hρ
    (show 0 < 2 * s by positivity) k α
    (fun x => if x = 0 then 0 else 1) (B := 1) zero_le_one
    (fun x => by split <;> simp) (by simp)
  have hs' : 2 * s / 2 = s := by ring
  simp only [hs'] at hC
  have hvsum : Summable (fun i => ‖v i‖) := by simpa using v.2.summable
  have hsum : Summable fun x => C * ‖v (row x)‖ :=
    (hvsum.comp_injective hrow).mul_left C
  have hoff : Summable (fun x => if x = 0 then 0 else ‖K (2 * k + 2) α x‖) := by
    refine hsum.of_nonneg_of_le (fun x => by split <;> positivity) ?_
    intro x
    have hw : 0 ≤ sourceRGRawAnchoredRemainderWeight 0 κ ρ s (row x) := by
      unfold row sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
        sourceRGRawSourceWeight jetPositionWeight
      split <;> positivity
    rw [hv (row x), norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    have hb := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (K (2 * k + 2) α x))
    by_cases hx : x = 0 <;> simpa only [row, hx, ite_true, ite_false, norm_zero,
      norm_one, zero_mul, one_mul, mul_assoc] using hb
  have hcontact : Summable (fun x : Fin (2 * k + 2) → ℤ × ℤ =>
      if x = 0 then ‖K (2 * k + 2) α 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun _ hx => ite_eq_right (by simpa using hx)
  have hadd := hoff.add hcontact
  exact hadd.congr fun x => by by_cases hx : x = 0 <;> simp [hx]

/-- Exact weighted coefficients determine all outgoing low-field pairings.
The omitted contact is killed by the outgoing test at its subtraction
point. This applies at each scale without using the spectral restriction
of the physical consumer (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawOutgoingLowTest_pairing_of_weightedCoordinates
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K L : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hK : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      K (2 * i.1 + 2) i.2.1 i.2.2)
    (hL : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      L (2 * i.1 + 2) i.2.1 i.2.2)
    (k : ℕ) (φ : JetLowFamily R (2 * k + 2)) :
    let ψ := sourceRGRawOutgoingLowTest φ
    (∀ α, Summable (fun x => K (2 * k + 2) α x * ψ α x) ∧
      Summable (fun x => L (2 * k + 2) α x * ψ α x)) ∧
    (∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, K (2 * k + 2) α x * ψ α x) =
      ∑ α : Fin (2 * k + 2) → JetLeg, ∑' x, L (2 * k + 2) α x * ψ α x := by
  classical
  intro ψ
  have htest (α : Fin (2 * k + 2) → JetLeg) :
      ∃ B ≥ 0, ∀ x, ‖ψ α x‖ ≤ B := by
    let A := ∏ i, ∫ p, ‖((φ i (α i).1).jet (α i).2).density p‖
      ∂((φ i (α i).1).jet (α i).2).spectralMeasure
    have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => integral_nonneg (fun _ => norm_nonneg _)
    have hn (x : Fin (2 * k + 2) → ℤ × ℤ) : ‖∏ i, φ.jetValue i (α i) (x i)‖ ≤ A := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => ((φ i (α i).1).jet (α i).2).norm_value_le _)
    refine ⟨A + A, add_nonneg hA hA, fun x => ?_⟩
    unfold ψ sourceRGRawOutgoingLowTest
    split
    · exact (norm_sub_le _ _).trans (add_le_add (hn x) (hn 0))
    · rw [sub_zero]
      exact (hn x).trans (le_add_of_nonneg_right hA)
  have hsum (U : SourceRGRawKernel)
      (hU : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        U (2 * i.1 + 2) i.2.1 i.2.2) (α : Fin (2 * k + 2) → JetLeg) :
      Summable fun x => U (2 * k + 2) α x * ψ α x := by
    obtain ⟨B, -, hB⟩ := htest α
    apply Summable.of_norm
    have hU' := sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ hs U v hU k α
    refine (hU'.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  refine ⟨fun α => ⟨hsum K hK α, hsum L hL α⟩, ?_⟩
  apply Finset.sum_congr rfl
  intro α _
  apply tsum_congr
  intro x
  obtain ⟨B, hB₀, hB⟩ := htest α
  obtain ⟨C, hC₀, hC⟩ := sourceRGRawOutgoingTest_le_of_bounded hκ hρ
    (show 0 < 2 * s by positivity) k α (ψ α) hB₀ hB (by
      intro h
      simp [ψ, sourceRGRawOutgoingLowTest, h])
  have hs' : 2 * s / 2 = s := by ring
  rw [hs'] at hC
  let i : SourceRGRawSourceIndex := ⟨k, α, x⟩
  by_cases hw : sourceRGRawAnchoredRemainderWeight 0 κ ρ s i = 0
  · have hψ : ψ α x = 0 := norm_le_zero_iff.mp (by simpa only [← show
        i = ⟨k, α, x⟩ from rfl, hw, mul_zero] using hC x)
    rw [hψ, mul_zero, mul_zero]
  · have he := (hK i).symm.trans (hL i)
    have hn : (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) ≠ 0 := by exact_mod_cast hw
    exact congrArg (· * ψ α x) (mul_left_cancel₀ hn he)

private theorem sourceRGRawOneSource_hasDerivAt_succ
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (hδ : DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀ δ₀ j (t • a) n α x) 0)
    (hc : CoefficientRgPhysicalSourceContractedDerivative D shells H V₀ δ₀ a j) :
    DifferentiableAt ℂ
      (fun t : ℂ => sourceRGSourceFieldDifference D shells H V₀ δ₀ (j + 1) (t • a) n α x) 0 := by
  let V := (sourceRGSourceFreeInput D shells H V₀ j).value
  let g := sourceRGPairing D shells j
  have hfree := hδ.hasDerivAt.const_add (V n α x)
  have hsum := (hfree.add (hc n α x)).sub_const (V n α x + sourceRGRawContractedStep g V n α x)
  have hnormalize := hsum.const_mul ((H.normalization j)⁻¹ ^ (n / 2))
  simpa only [sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawAdd,
    sourceRGRawSub, sourceRGRawGaussianStep, sourceRGRawContractedStep, Pi.add_apply, add_assoc] using
    hnormalize.differentiableAt

/-- Absolute summability of the running physical bilinear rows and the
contracted derivative identities give the physical readout inputs.
The marked row is the difference of two successive running rows after
undoing the causal normalization (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceReadoutInputs_of_summableRows
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F)
    (hnorm : ∀ j, O.prescribedHistory.normalization j ≠ 0)
    (h₀ : ∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ₀ (t • a) n α x) 0)
    (hc : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j)
    (hrows : ∀ j (α : Fin 2 → JetLeg), Summable (fun x =>
      sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) a 2 α x)) :
    CoefficientRgPhysicalSourceReadoutInputs D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a := by
  let U (j : ℕ) := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
    O.prescribedHistory O.initialInteraction δ₀ j) a
  have hδ j n α x : DifferentiableAt ℂ (fun t : ℂ =>
      sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory
        O.initialInteraction δ₀ j (t • a) n α x) 0 := by
    induction j with
    | zero => exact h₀ n α x
    | succ j ih =>
      exact sourceRGRawOneSource_hasDerivAt_succ D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ a j n α x ih (hc j)
  refine ⟨hδ, hc, fun j w w' => hrows j _, fun j w w' => ?_⟩
  let α : Fin 2 → JetLeg :=
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
  let mark := sourceRGRawMarkedContraction (sourceRGPairing D O.normalizedShells j)
    (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j).value
    (U j)
  change Summable fun x => mark 2 α x
  have hstep : U (j + 1) = sourceRGRawNormalize (O.prescribedHistory.normalization j)
      (sourceRGRawAdd (U j) mark) :=
    sourceRGSourceFieldDifference_oneSource_succ_of_contractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j (hδ j) (hc j)
  refine (((hrows (j + 1) α).mul_left (O.prescribedHistory.normalization j)).sub (hrows j α)).congr ?_
  intro x
  change O.prescribedHistory.normalization j * U (j + 1) 2 α x - U j 2 α x = mark 2 α x
  rw [hstep]
  simp only [sourceRGRawNormalize, sourceRGRawAdd, Nat.reduceDiv, pow_one, ← mul_assoc,
    mul_inv_cancel₀ (hnorm j), one_mul]
  exact add_sub_cancel_left _ _

/-- On the actual raw source recursion, initial differentiability and the
contracted derivative identities give differentiability at every scale.
An exact centered chart at each scale gives both summability fields of
the physical readout. Reindex the absolutely summable positions back
to the physical coordinates. For the marked row, subtract the
uncontracted row from the successor divided by the causal field ratio
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceReadoutInputs_of_centeredCoordinates
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hnorm : ∀ j, O.prescribedHistory.normalization j ≠ 0)
    (h₀ : ∀ n α x, DifferentiableAt ℂ (fun t : ℂ => δ₀ (t • a) n α x) 0)
    (hc : ∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a j)
    (origin : ℤ × ℤ) (v : ℕ → SourceRGRawSourceSpace) :
    let U (j : ℕ) := sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ j) a
    (∀ j i, v j i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      U j (2 * i.1 + 2) i.2.1 (fun l => i.2.2 l + origin)) →
    CoefficientRgPhysicalSourceReadoutInputs D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a := by
  intro U hv
  have hsum j (α : Fin 2 → JetLeg) : Summable fun x => U j 2 α x := by
    let centered : SourceRGRawKernel := fun n a x => U j n a (fun l => x l + origin)
    have hs := (sourceRGRawRow_norm_summable_of_weightedCoordinates hκ hρ
      (div_pos D.shell.dStar.property (by positivity)) centered (v j) (hv j) 0 α).of_norm
    let t : Fin 2 → ℤ × ℤ := fun _ => origin
    exact (Equiv.addRight t).summable_iff.mp hs
  exact coefficientRgPhysicalSourceReadoutInputs_of_summableRows D O δ₀ a hnorm h₀ hc hsum

/-- Under the causal smallness bound, every prescribed field ratio is
nonzero (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.prescribedNormalization_ne_zero_of_causal
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (hflow : O.FlowIsCausal) (hC : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 2) (j : ℕ) :
    O.prescribedHistory.normalization j ≠ 0 := by
  let z := (criticalCausalNormalization
    (criticalCanonicalNormalizationJet D O.flow.history.lambda)).z (j + 1)
  have hratio : O.referenceNormalization (j + 1) / O.referenceNormalization j - 1 = z :=
    hC.ratio_eq_scalarJet j
  have hz : |z| ≤ C * O.dBeta ^ 2 := hratio ▸ hC.2.2 j
  have hz' : 0 < 1 + z := by linarith [(abs_le.mp hz).1]
  rw [O.prescribedNormalization_eq_of_flowIsCausal hflow j]
  change 1 + (z : ℂ) ≠ 0
  exact_mod_cast hz'.ne'

/-- The actual moving first-step marked norm and causal scalar bounds
supply the initial differentiability and the nonzero field ratios.
On the exact coefficient route the readout inputs then require only
the running centered chart and differentiation through the contracted
sums (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgPhysicalSourceReadoutInputs_of_markedNorm_and_centeredCoordinates
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow C : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (r : NNReal) (hr : 0 < r)
    (hUV : firstBulkSourceMarkedNorm w a c r < ⊤)
    (hflow : O.FlowIsCausal) (hC : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 2)
    (e : CoefficientRgEdge) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (origin : ℤ × ℤ) (v : ℕ → SourceRGRawSourceSpace) :
    let δ₀ := coefficientRgFirstStepSourceField (F := {e}) w D.shell.p
    let u : CoefficientRgFiniteSource {e} := fun _ => 1
    (∀ j, CoefficientRgPhysicalSourceContractedDerivative D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ u j) →
    (∀ j i, v j i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell j) i : ℂ) *
      sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells O.prescribedHistory
        O.initialInteraction δ₀ j) u (2 * i.1 + 2) i.2.1 (fun l => i.2.2 l + origin)) →
    CoefficientRgPhysicalSourceReadoutInputs D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ u := by
  intro δ₀ u hderiv hv
  exact coefficientRgPhysicalSourceReadoutInputs_of_centeredCoordinates D O δ₀ u hκ hρ
    (O.prescribedNormalization_ne_zero_of_causal hflow hC hsmall)
    (coefficientRgPhysicalSource_differentiable_zeroScale_of_markedNorm D O.normalizedShells
      O.prescribedHistory O.initialInteraction w a c r hr hUV u) hderiv origin v hv

end TiltedIsing.Impl.RG

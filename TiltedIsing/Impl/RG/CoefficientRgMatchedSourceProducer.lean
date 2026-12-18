-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceFirstStepTie
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceSummable

import Mathlib.Tactic

/-!
# The source producer of the matched member 

The producer of `thm:bulk-source-functional` uses the MATCHED member of
the moving dressed family (§5.5.1 [`sec:bulk-sources`]): its first-step source kernel is the
moving first-step kernel of the tied family `K` at the tied chart parameter `y`
(Lemma 5.27 [`lem:moving-first-integration`]), its Fermi data `p^±(y)`, and its
outer scale the moving chart's `s₀` (§5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`]).

`coefficientRgMatchedSourceActionAt` is the producer (`sourceRGSourceActionAt`)
with `bulkKernel := movingFirstStepBulkKernel Q K L T sites y`. The zero-source
initial interaction `V₀` is held fixed when sources vary (§5.5.1 [`sec:bulk-sources`]); at
the matched member it is the flow's initial interaction `U_{β,y} + J_y`, and the
`m = 0` coefficient of the bulk kernel is the zero-source kernel from which
`U_{β,y}` is built (`movingFirstStepBulkKernel_zero_index`).

The chain uses the MOVING node only: every object
is built from the `FirstStepFamilyData` `K` of the tie, whose covariance is the
moving fast covariance at every chart parameter; no endpoint-verification
interaction (the bare `y = 0` member) enters.
-/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG

open Lozenge

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Under the expansion, the producer's source part of the moving bulk kernel is
the moving signed source part. -/
theorem coefficientRgFirstStepSourcePart_moving_eq
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) {r : ℝ} {F : Finset CoefficientRgEdge}
    (hexp : MovingFirstStepSignedSourceExpansion Q K L T sites y r F)
    (A : CoefficientRgFiniteSource F) (hA : ∀ e, ‖A e‖ < r) (S : Finset FieldOccurrence) :
    coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel Q K L T sites y) A S =
      movingFirstStepSignedSourcePartAt Q K L T sites y F A S :=
  (hexp A hA S).tsum_eq

/-- **The producer**: the source-dependent action of the matched member at
step `j`, with the moving first-step bulk kernel of `K` at `y`. -/
noncomputable def coefficientRgMatchedSourceActionAt
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (F : Finset CoefficientRgEdge) (j : ℕ) :
    SourceRGSourceAction D.shell.p F :=
  sourceRGSourceActionAt D shells H V₀
    (coefficientRgFirstStepSourceField (movingFirstStepBulkKernel Q K L T sites y) D.shell.p)
    (coefficientRgFirstStepUltravioletSource (movingFirstStepBulkKernel Q K L T sites y) F) j

/-- **Step 0 of the producer** (PROVEN UNDER the expansion): on the source
polydisc, the field part is `V₀` plus the zero-jet embedding of the ordered moving
signed source part, and the source-only scalar is the field-free value of that
source part (the source constant `C(A) - C(0)`). -/
theorem coefficientRgMatchedSourceActionAt_zero
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) {r : ℝ} {F : Finset CoefficientRgEdge}
    (hexp : MovingFirstStepSignedSourceExpansion Q K L T sites y r F)
    (A : CoefficientRgFiniteSource F) (hA : ∀ e, ‖A e‖ < r) :
    (coefficientRgMatchedSourceActionAt Q K L T sites y D shells H V₀ F 0).field A =
      sourceRGRawAdd V₀.value (coefficientRgZeroJetRaw
        (coefficientRgTorusFirstStepOrderedBulkKernel
          (movingFirstStepSignedSourcePartAt Q K L T sites y F A) D.shell.p)) ∧
    (coefficientRgMatchedSourceActionAt Q K L T sites y D shells H V₀ F 0).sourceOnly A =
      movingFirstStepSignedSourcePartAt Q K L T sites y F A ∅ := by
  have hpart : coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel Q K L T sites y) A =
      movingFirstStepSignedSourcePartAt Q K L T sites y F A :=
    funext fun S => coefficientRgFirstStepSourcePart_moving_eq Q K L T sites y hexp A hA S
  constructor
  · simp only [coefficientRgMatchedSourceActionAt, SourceRGSourceAction.field,
      sourceRGSourceActionAt, coefficientRgSampledIntegratedKernel, sourceRGSourceFieldDifference,
      coefficientRgFirstStepSourceField, hpart]
  · simp only [coefficientRgMatchedSourceActionAt, sourceRGSourceActionAt,
      coefficientRgSourceTruncation, Finset.range_zero, Finset.sum_empty, add_zero,
      coefficientRgFirstStepUltravioletSource, hpart]

/-- **The producer of a matched-member tie** (§5.5.1 [`sec:bulk-sources`]; §5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]). From `TiedToMatchedMember` there are the moving
family `K` (moving fast covariance at every chart parameter, weights `w`), packing
data `L, T` and the tied chart parameter `y` such that: the flow chart's Fermi
points are `p^±(y)` and its scales `s₀ 2^{-j}`; for every split certificate `Q` and
site enumeration, the `m = 0` coefficient of the producer's bulk kernel is the
moving zero-source kernel, the flow's initial interaction is `U_{β,y} + J_y` with
`U_{β,y}` built from that kernel, and, wherever the moving source expansion holds,
the producer `coefficientRgMatchedSourceActionAt … O.initialInteraction` at step 0
is `U_{β,y} + J_y` plus the source part, with the source constant as scalar. -/
theorem CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMember.sourceProducer
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} {w : LiquidHoneycombWeights}
    (h : O.TiedToMatchedMember Fa β hβ ξ hξ w) :
    ∃ (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b)
      (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
      (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
      (C : FirstStepFamilyConstants) (K : FirstStepFamilyData (DressedSourceParameter s.val b) C)
      (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (a c r : {x : ℝ // 0 < x})
      (y : DressedSourceParameter s.val b),
      K.weights = w ∧
      (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
        (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y' x) ∧
      movingFirstStepFermiPoints (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y = D.shell.p ∧
      (∀ j : ℕ, infraredScale D.shell j = s.val / 2 ^ j) ∧
      ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
      ∀ (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
        (∀ S, movingFirstStepBulkKernel Q K L T sites y S 0 =
          movingFirstStepSignedKernel Q K L T 1 sites y S) ∧
        (∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
          O.InitialFromCompensated
            (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
            s.val y.val) ∧
        ∀ (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
          (F : Finset CoefficientRgEdge) (r₀ : ℝ),
          MovingFirstStepSignedSourceExpansion Q K L T sites y r₀ F →
          ∀ A : CoefficientRgFiniteSource F, (∀ e, ‖A e‖ < r₀) →
            (coefficientRgMatchedSourceActionAt Q K L T sites y D shells H
                O.initialInteraction F 0).field A =
              sourceRGRawAdd O.initialInteraction.value (coefficientRgZeroJetRaw
                (coefficientRgTorusFirstStepOrderedBulkKernel
                  (movingFirstStepSignedSourcePartAt Q K L T sites y F A) D.shell.p)) ∧
            (coefficientRgMatchedSourceActionAt Q K L T sites y D shells H
                O.initialInteraction F 0).sourceOnly A =
              movingFirstStepSignedSourcePartAt Q K L T sites y F A ∅ := by
  obtain ⟨s, b, a, c, r, C, K, hb, W, hs, hbsmall, L, T, y, _, _, _, hw, hcov, _hext, hd, hp, _, _,
    _, _, hp2, hrest⟩ := h
  refine ⟨s, b, hb, W, hs, hbsmall, C, K, L, T, a, c, r, y, hw, hcov, hp,
    fun j => by simp only [infraredScale, hd], hp2, fun Q sites => ⟨fun S => ?_, hrest Q sites,
      fun shells H F r₀ hexp A hA => ?_⟩⟩
  · exact movingFirstStepBulkKernel_zero_index Q K L T sites y S
  · exact coefficientRgMatchedSourceActionAt_zero Q K L T sites y D shells H
      O.initialInteraction hexp A hA

omit [LinearOrder FieldOccurrence] in
theorem firstStepFamilyExternalCostConstant_mono (C : FirstStepFamilyConstants) {c c' : ℝ}
    (h : c ≤ c') :
    firstStepFamilyExternalCostConstant C c ≤ firstStepFamilyExternalCostConstant C c' := by
  unfold firstStepFamilyExternalCostConstant
  exact mul_le_mul_of_nonneg_right h (by have := C.externalMass_pos; positivity)

/-- **The fat-node margin at unit field weight from the C pin of the tie**: the tie
records the margin at its field weight `c ≥ 1`, hence at `1`. -/
theorem CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAt.unitMargin
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} {w : LiquidHoneycombWeights}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}} {C : FirstStepFamilyConstants}
    {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (h : O.TiedToMatchedMemberAt Fa β hβ ξ hξ w s b a c r C K) :
    firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
      freeDimerPressure K.weights / 32 := by
  obtain ⟨_, _, _, _, _, _, _, hc, _, hmargin, hw, _⟩ := h
  rw [hw]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hmargin
  exact firstStepFamilyExternalCostConstant_mono C
    (mul_le_mul_of_nonneg_left hc (by positivity))

/-- **The moving source expansion of the tied family** (PROVEN UNDER the free-liquid and honeycomb-parity
inputs; Theorem 5.13 [`thm:bulk-first-step`] with Lemma 5.27 [`lem:moving-first-integration`]): for the cutoff family `K` of a matched-member
tie and any admissible family `G`, there is a source radius `R > 0` such that for
all large `β'` the expansion of the moving source part in source monomials
(`MovingFirstStepSignedSourceExpansion`) holds for every certificate, packing,
site enumeration, family member and finite source set. -/
theorem CoefficientRgMatchedBulkFlowOutput.TiedToMatchedMemberAt.sourceExpansion_of_externalInputs
    (hexistence : Dimers.FreeLiquidLawExistenceInput)
    (hparity : Dimers.HoneycombTorusParitySignInput)
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    {Ξ : Type} [TopologicalSpace Ξ] {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange} {w : LiquidHoneycombWeights}
    {s : {x : ℝ // 0 < x}} {b : ℝ} {a c r : {x : ℝ // 0 < x}} {C : FirstStepFamilyConstants}
    {K : FirstStepFamilyData (DressedSourceParameter s.val b) C}
    (h : O.TiedToMatchedMemberAt Fa β hβ ξ hξ w s b a c r C K)
    {Ξ' : Type} [TopologicalSpace Ξ'] (G : RGAdmissible Ξ') :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β' : ℝ in Filter.atTop, ∀ hβ' : β' ∈ G.betaRange,
      ∀ ξ' : Ξ', ∀ hξ' : ξ' ∈ G.parameterRange, ∀ Q : RGCoefficientSplitCertificate G β' hβ' ξ' hξ',
      ∀ (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
        (y : DressedSourceParameter s.val b) (J : Finset FirstSourceEdge),
        MovingFirstStepSignedSourceExpansion Q K L T sites y R J := by
  obtain ⟨R, hR, hev⟩ := movingFirstStepSourceDoubleSummable_of_smallScale_and_externalInputs
    hexistence hparity K G h.unitMargin
  refine ⟨R, hR, ?_⟩
  filter_upwards [hev] with β' h'
  intro hβ' ξ' hξ' Q L T sites y J
  exact movingFirstStepSignedSourceExpansion_of_summable Q K L T sites y R J
    (h' hβ' ξ' hξ' Q L T sites y J)

end TiltedIsing.Impl.RG

/-!
## `TiedToMatchedMember.sourceProducer` (PROVEN from the tie)

* Source: ; §5.5.1 [`sec:bulk-sources`] (fix the matched dispersion; zero-source
 counterterms held fixed), §5.4.3 [`sec:physical-matching`]; §5.4.1 [`sec:infrared-scales`] (scales `s₀ 2^{-j}`),
 the proof of Theorem 5.29 [`thm:matched-bulk-flow`] (initial interaction `U_{β,y} + J_y`), Lemma 5.27 [`lem:moving-first-integration`] (moving first
 integration).
* Quantifier order: the moving data `s, b, K, L, T, a, c, r, y` are those of the tie
 (existential, from `O.TiedToMatchedMember`); then `∀ Q sites`; then, for the step-0
 identity, `∀ shells H F r₀`, the expansion at `(F, r₀)` as a HYPOTHESIS of that
 clause only, `∀ A` in the polydisc.
* The producer's `V₀` is `O.initialInteraction` (= `U_{β,y} + J_y` by the tie); the
 bulk kernel's `m = 0` coefficient is the moving zero-source kernel from which
 `U_{β,y}` is built. Only the moving node enters.
* Not included: the expansion itself (`MovingFirstStepSignedSourceExpansion`, open
 under `MovingFirstStepSourceDoubleSummable`), and `lem:source-shell-summability`
 for this bulk kernel.
-/

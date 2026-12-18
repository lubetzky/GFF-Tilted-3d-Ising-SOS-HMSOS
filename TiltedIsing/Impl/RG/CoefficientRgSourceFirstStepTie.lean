-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges

import Mathlib.Tactic

/-!
# The inputs of the source-dependent recursion from the first step

The source-dependent recursion `sourceRGSourceActionAt D g H V₀ δ₀ Suv` of
`CoefficientRgSourceAction` has three inputs: the source-free first-step kernel
`V₀`, the source-dependent part `δ₀(A)` of the first-step field kernel, and the
source-dependent constant `S_UV(A)` of the first integration "with its value at
zero subtracted" (§5.5.1 [`sec:bulk-sources`]). This file defines `δ₀` and `S_UV` from the
first-step bulk kernel `bulkKernel S m` of `CoefficientRgTorusFirstStepFamilyOutput`
(field set `S`, source multi-index `m`; the coefficient of `A^m` includes the
multi-index factorial, Theorem 5.13 [`thm:bulk-first-step`]), characterizes `V₀` by the same kernel at
`m = 0`, and proves that at step `0` the recursion carries the actual signed
first-step expansion at `A` on the source polydisc (Theorem 5.13 [`thm:bulk-first-step`]).

* The edge-type map (`coefficientRgEdgeFirstSource`). The edges of the source
  functional (`CoefficientRgEdge`) and the first-step source edges
  (`FirstSourceEdge`) are both `HexCoord × Fin 3` with the same convention:
  `(x, r)` joins the black vertex at `x` to the white vertex at
  `honeycombNeighborCoord x r` (§5.5.1 [`sec:bulk-sources`], "For the edge `e=(x,r)` from `x` to `x+d_r` of weight `K_r`"). The map is the identity, and
  `coefficientRgEdgeIndicator_eq_one_iff` proves that the edge indicator of the
  law is the indicator of that edge in the matching.
* `δ₀(A)` is the zero-jet embedding of the ordered kernel of the multi-indices
  `m ≠ 0`; `S_UV(A)` is the `S = ∅` value of the same series.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open Lozenge

/-! ## The edge-type map -/

/-- **The edge-type map** from the edges of the source functional to the
first-step source edges. Both are `HexCoord × Fin 3` with the same convention
(black vertex at `x`, white vertex at `honeycombNeighborCoord x r`), so the
map is the identity. -/
def coefficientRgEdgeFirstSource (e : CoefficientRgEdge) : FirstSourceEdge := e

theorem honeycombNeighborCoord_injective (x : HexCoord) :
    Function.Injective (honeycombNeighborCoord x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [honeycombNeighborCoord, Prod.ext_iff]
  omega

/-- The edge indicator of the law at `e` is the indicator that the matching
contains the first-step source edge `coefficientRgEdgeFirstSource e`, i.e. matches
its black vertex to its white vertex (`firstSourceFreeSupport`). -/
theorem coefficientRgEdgeIndicator_eq_one_iff (M : Dimers.PlaneHoneycombMatching)
    (e : CoefficientRgEdge) :
    coefficientRgEdgeIndicator M e = 1 ↔
      M.mate (blackVertex (coefficientRgEdgeFirstSource e).1) =
        whiteVertex (honeycombNeighborCoord (coefficientRgEdgeFirstSource e).1
          (coefficientRgEdgeFirstSource e).2) := by
  unfold coefficientRgEdgeIndicator coefficientRgEdgeFirstSource
  have hmate : M.mate (blackVertex e.1) =
      whiteVertex (honeycombNeighborCoord e.1 (M.val (blackVertex e.1))) := by
    simp [PeriodicHoneycombMatching.mate, lozengeNeighbor, blackVertex]
  rw [hmate]
  constructor
  · intro h
    split_ifs at h with h'
    · rw [h']
    · norm_num at h
  · intro h
    have hw : honeycombNeighborCoord e.1 (M.val (blackVertex e.1)) =
        honeycombNeighborCoord e.1 e.2 := by
      simpa [whiteVertex] using h
    simp only [honeycombNeighborCoord_injective e.1 hw, ↓reduceIte]

/-- The edge indicator vanishes off the edge. -/
theorem coefficientRgEdgeIndicator_eq_zero_or_one (M : Dimers.PlaneHoneycombMatching)
    (e : CoefficientRgEdge) :
    coefficientRgEdgeIndicator M e = 0 ∨ coefficientRgEdgeIndicator M e = 1 := by
  unfold coefficientRgEdgeIndicator
  split_ifs <;> simp

/-! ## Source monomials and the source-dependent part of the first-step kernel -/

/-- The source monomial `A^m` of a first-step multi-index for a source vector
supported on `F`: the monomials of `coefficientRgTorusFirstStepSignedBulkExpansion`
(Theorem 5.13 [`thm:bulk-first-step`]), read through the edge-type map. -/
noncomputable def coefficientRgFirstStepSourceMonomial {F : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource F) (m : CoefficientRgFirstStepPlanarMultiIndex) : ℂ :=
  ∏ e ∈ m.support, (if h : e ∈ F then A ⟨e, h⟩ else 0) ^ m e

@[simp] theorem coefficientRgFirstStepSourceMonomial_zero_index {F : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource F) : coefficientRgFirstStepSourceMonomial A 0 = 1 := by
  simp [coefficientRgFirstStepSourceMonomial]

/-- Every monomial with `m ≠ 0` vanishes at zero source. -/
theorem coefficientRgFirstStepSourceMonomial_zero_source {F : Finset CoefficientRgEdge}
    (m : CoefficientRgFirstStepPlanarMultiIndex) (hm : m ≠ 0) :
    coefficientRgFirstStepSourceMonomial (0 : CoefficientRgFiniteSource F) m = 0 := by
  obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hm
  have hem : m e ≠ 0 := Finsupp.mem_support_iff.mp he
  unfold coefficientRgFirstStepSourceMonomial
  refine Finset.prod_eq_zero he ?_
  split_ifs <;> simp [hem]

/-- **The source-dependent part of the first-step support kernel** at the
source vector `A`: the multi-indices `m ≠ 0` of the signed bulk expansion. -/
noncomputable def coefficientRgFirstStepSourcePart
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource F)
    (S : Finset FieldOccurrence) : ℂ :=
  ∑' m : CoefficientRgFirstStepPlanarMultiIndex,
    if m = 0 then 0 else bulkKernel S m * coefficientRgFirstStepSourceMonomial A m

/-- **`S_UV(A)`** (§5.5.1 [`sec:bulk-sources`]): the source-dependent constant of the first
integration with its value at zero subtracted, i.e. the field-free (`S = ∅`)
value of the source-dependent part. -/
noncomputable def coefficientRgFirstStepUltravioletSource
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) : CoefficientRgFiniteSource F → ℂ :=
  fun A => coefficientRgFirstStepSourcePart bulkKernel A ∅

/-- The zero-jet embedding of an ordered kernel family as a raw kernel: the
values of `RenormalizedQuasiparticleInteraction.toJetKernel`. -/
noncomputable def coefficientRgZeroJetRaw (W : ConditionalRGOrderedKernelFamily) :
    SourceRGRawKernel :=
  fun n a x => if 2 ≤ n ∧ ∀ i, (a i).2 = JetMultiIndex.zero then
    W n (fun i => (a i).1) x else 0

/-- **`δ₀(A)`**: the source-dependent part of the first-step field kernel at the
source vector `A`, as a raw kernel: the zero-jet embedding of the ordered kernel
of the source-dependent support kernel, with the external fermion positions
reflected in the signed coefficient and the Fermi phases of `p` at the chart
positions. The monomial uses the prescribed source edges and their amplitudes. -/
noncomputable def coefficientRgFirstStepSourceField [LinearOrder FieldOccurrence]
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) {F : Finset CoefficientRgEdge} :
    CoefficientRgFiniteSource F → SourceRGRawKernel :=
  fun A => coefficientRgZeroJetRaw
    (coefficientRgTorusFirstStepOrderedBulkKernel (coefficientRgFirstStepSourcePart bulkKernel A) p)

/-- **The tie of `V₀`**: the source-free first-step jet kernel has the values of
the zero-jet embedding of the corrected ordered first-step bulk kernel at zero
source. In a compensated flow, this tie uses the uncompensated interaction. -/
def CoefficientRgFirstStepSourceFreeTied [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (V₀ : JetKernel p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ) : Prop :=
  V₀.value = coefficientRgZeroJetRaw
    (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => bulkKernel S 0) p)

/-- The uncompensated quasiparticle interaction supplies the tie of `V₀` when its
kernel is the corrected ordered lift of the zero-source coefficients. -/
theorem coefficientRgFirstStepSourceFreeTied_toJetKernel [LinearOrder FieldOccurrence]
    (W : RenormalizedQuasiparticleInteraction)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (hW : W.kernel = coefficientRgTorusFirstStepOrderedBulkKernel
      (fun S => bulkKernel S 0) W.fermiPoint) :
    CoefficientRgFirstStepSourceFreeTied W.toJetKernel bulkKernel := by
  funext n a x
  simp only [RenormalizedQuasiparticleInteraction.toJetKernel, coefficientRgZeroJetRaw]
  split_ifs
  · exact congrFun (congrFun (congrFun hW n) _) x
  · rfl

/-! ## Vanishing at zero source -/

theorem coefficientRgFirstStepSourcePart_zero
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    {F : Finset CoefficientRgEdge} (S : Finset FieldOccurrence) :
    coefficientRgFirstStepSourcePart bulkKernel (0 : CoefficientRgFiniteSource F) S = 0 := by
  unfold coefficientRgFirstStepSourcePart
  refine (tsum_congr fun m => ?_).trans tsum_zero
  split_ifs with hm
  · rfl
  · rw [coefficientRgFirstStepSourceMonomial_zero_source m hm, mul_zero]

/-- `S_UV(0) = 0`. -/
theorem coefficientRgFirstStepUltravioletSource_zero
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) :
    coefficientRgFirstStepUltravioletSource bulkKernel F 0 = 0 :=
  coefficientRgFirstStepSourcePart_zero bulkKernel ∅

/-- `δ₀(0) = 0`. -/
theorem coefficientRgFirstStepSourceField_zero [LinearOrder FieldOccurrence]
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) (F : Finset CoefficientRgEdge) :
    coefficientRgFirstStepSourceField bulkKernel p (0 : CoefficientRgFiniteSource F) =
      fun _ _ _ => 0 := by
  funext n a x
  simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
    coefficientRgTorusFirstStepOrderedBulkKernel,
    initialEndpoint_orderedSupport, coefficientRgFirstStepSourcePart_zero]
  split_ifs <;> simp

/-- **The source-only scale terms of the tied recursion vanish at zero source.** -/
theorem sourceRGSourceOnlyScaleTerm_firstStep_zero [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (F : Finset CoefficientRgEdge) (j : ℕ) :
    sourceRGSourceOnlyScaleTerm D shells H V₀
      (coefficientRgFirstStepSourceField bulkKernel D.shell.p (F := F)) j 0 = 0 :=
  sourceRGSourceOnlyScaleTerm_zero D shells H V₀ _
    (coefficientRgFirstStepSourceField_zero bulkKernel D.shell.p F) j

/-! ## The step-0 action is the signed first-step expansion -/

/-- Splitting off the multi-index `m = 0` of a convergent source expansion. -/
theorem coefficientRgFirstStepSourcePart_hasSum
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {F : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource F}
    {S : Finset FieldOccurrence} {K : ℂ}
    (h : HasSum (fun m => bulkKernel S m * coefficientRgFirstStepSourceMonomial A m) K) :
    HasSum (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else bulkKernel S m * coefficientRgFirstStepSourceMonomial A m)
      (K - bulkKernel S 0) := by
  have hu := h.update 0 0
  have hf : (Function.update
      (fun m => bulkKernel S m * coefficientRgFirstStepSourceMonomial A m) 0 0) =
      fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else bulkKernel S m * coefficientRgFirstStepSourceMonomial A m := by
    funext m
    by_cases hm : m = 0
    · subst hm; simp
    · simp [Function.update, hm]
  rw [hf] at hu
  convert hu using 1
  simp
  ring

theorem coefficientRgFirstStepSourcePart_eq
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {F : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource F}
    {S : Finset FieldOccurrence} {K : ℂ}
    (h : HasSum (fun m => bulkKernel S m * coefficientRgFirstStepSourceMonomial A m) K) :
    coefficientRgFirstStepSourcePart bulkKernel A S = K - bulkKernel S 0 :=
  (coefficientRgFirstStepSourcePart_hasSum h).tsum_eq

/-- **Step-0 tie, abstract form.** If at the source vector `A` the bulk kernel
expands to `K S` for every field set `S`, then the step-`0` source-dependent
action has field part the zero-jet embedding of the ordered kernel of `K`, and
source-only scalar `K ∅ − bulkKernel ∅ 0`. -/
theorem sourceRGSourceActionAt_zero_of_hasSum [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hV₀ : CoefficientRgFirstStepSourceFreeTied V₀ bulkKernel)
    {F : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource F}
    {K : Finset FieldOccurrence → ℂ}
    (h : ∀ S, HasSum (fun m => bulkKernel S m * coefficientRgFirstStepSourceMonomial A m) (K S)) :
    (sourceRGSourceActionAt D shells H V₀ (coefficientRgFirstStepSourceField bulkKernel D.shell.p)
        (coefficientRgFirstStepUltravioletSource bulkKernel F) 0).field A =
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K D.shell.p) ∧
    (sourceRGSourceActionAt D shells H V₀ (coefficientRgFirstStepSourceField bulkKernel D.shell.p)
        (coefficientRgFirstStepUltravioletSource bulkKernel F) 0).sourceOnly A =
      K ∅ - bulkKernel ∅ 0 := by
  have hV : V₀.value = coefficientRgZeroJetRaw
      (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => bulkKernel S 0) D.shell.p) := hV₀
  constructor
  · funext n a x
    simp only [SourceRGSourceAction.field, sourceRGSourceActionAt, coefficientRgSampledIntegratedKernel,
      sourceRGSourceFieldDifference, sourceRGRawAdd]
    rw [hV]
    simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
      coefficientRgTorusFirstStepOrderedBulkKernel,
      initialEndpoint_orderedSupport, coefficientRgFirstStepSourcePart_eq (h _)]
    split_ifs <;> ring
  · simp only [sourceRGSourceActionAt, coefficientRgSourceTruncation, Finset.range_zero,
      Finset.sum_empty, add_zero, coefficientRgFirstStepUltravioletSource]
    exact coefficientRgFirstStepSourcePart_eq (h ∅)

/-- **Step-0 tie, source-part form.** If at the source vector `A` the monomials
`m ≠ 0` of the bulk kernel sum to `P S` for every field set `S`, then the
step-`0` source-dependent action has field part the zero-jet embedding of the
ordered kernel of `S ↦ bulkKernel S 0 + P S`, and source-only scalar `P ∅`. -/
theorem sourceRGSourceActionAt_zero_of_sourcePart_hasSum [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hV₀ : CoefficientRgFirstStepSourceFreeTied V₀ bulkKernel)
    {F : Finset CoefficientRgEdge} {A : CoefficientRgFiniteSource F}
    {P : Finset FieldOccurrence → ℂ}
    (h : ∀ S, HasSum (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
      if m = 0 then 0 else bulkKernel S m * coefficientRgFirstStepSourceMonomial A m) (P S)) :
    (sourceRGSourceActionAt D shells H V₀ (coefficientRgFirstStepSourceField bulkKernel D.shell.p)
        (coefficientRgFirstStepUltravioletSource bulkKernel F) 0).field A =
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
        (fun S => bulkKernel S 0 + P S) D.shell.p) ∧
    (sourceRGSourceActionAt D shells H V₀ (coefficientRgFirstStepSourceField bulkKernel D.shell.p)
        (coefficientRgFirstStepUltravioletSource bulkKernel F) 0).sourceOnly A = P ∅ := by
  have hP : ∀ S, coefficientRgFirstStepSourcePart bulkKernel A S = P S :=
    fun S => (h S).tsum_eq
  have hV : V₀.value = coefficientRgZeroJetRaw
      (coefficientRgTorusFirstStepOrderedBulkKernel (fun S => bulkKernel S 0) D.shell.p) := hV₀
  constructor
  · funext n a x
    simp only [SourceRGSourceAction.field, sourceRGSourceActionAt, coefficientRgSampledIntegratedKernel,
      sourceRGSourceFieldDifference, sourceRGRawAdd]
    rw [hV]
    simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw,
      coefficientRgTorusFirstStepOrderedBulkKernel,
      initialEndpoint_orderedSupport, hP]
    split_ifs <;> ring
  · simp only [sourceRGSourceActionAt, coefficientRgSourceTruncation, Finset.range_zero,
      Finset.sum_empty, add_zero, coefficientRgFirstStepUltravioletSource]
    exact hP ∅

/-- **Step-0 tie for the first-step family output.** Along a cofinal admissible
torus sequence, there are packing data `L, M, sites` such that for every finite
edge set `F` and every source vector `A` in the open source polydisc of the
first step, the step-`0` source-dependent action built from the output's bulk
kernel has field part the zero-jet embedding of the actual zero-source signed
kernel plus the termwise source part at `A`
(`coefficientRgFirstStepSignedSourcePartAt`), and source-only scalar the
field-free value of that source part (`S_UV(A)`, §5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgTorusFirstStepFamilyOutput_sourceActionAt_zero_of_cofinal
    {Ξ : Type} [TopologicalSpace Ξ]
    {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange}
    {w : LiquidHoneycombWeights} {c : {x : ℝ // 0 < x}}
    {P : CoefficientRgTorusFirstStepParameters w} {n₀ : ℕ}
    [LinearOrder FieldOccurrence]
    (O : CoefficientRgTorusFirstStepFamilyOutput Fa β hβ ξ hξ w c P n₀)
    (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ)
    (T : ℕ → RGTorusShape)
    (hT : ∀ N, T N ∈ Fa.tori)
    (hscale : Filter.Tendsto (fun N => ((T N).scale : ℕ)) Filter.atTop Filter.atTop)
    (hn₀ : ∀ N, n₀ ≤ ((T N).scale : ℕ)) :
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching, ∃ sites : ℕ ≃ HexCoord,
      ∀ (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F),
        (∀ e, ‖A e‖ < P.sourceRadius) →
        ∀ (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
          (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p),
          CoefficientRgFirstStepSourceFreeTied V₀ O.bulkKernel →
          (sourceRGSourceActionAt D shells H V₀
              (coefficientRgFirstStepSourceField O.bulkKernel D.shell.p)
              (coefficientRgFirstStepUltravioletSource O.bulkKernel F) 0).field A =
            coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
              (fun S => initialEndpoint_bulkSignedKernel Q L M P.cutoff.cutoff (fun _ => 1)
                  P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites S +
                coefficientRgFirstStepSignedSourcePartAt Q L M P.cutoff.cutoff
                  P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites F A S) D.shell.p) ∧
          (sourceRGSourceActionAt D shells H V₀
              (coefficientRgFirstStepSourceField O.bulkKernel D.shell.p)
              (coefficientRgFirstStepUltravioletSource O.bulkKernel F) 0).sourceOnly A =
            coefficientRgFirstStepSignedSourcePartAt Q L M P.cutoff.cutoff
              P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites F A ∅ := by
  rcases O.physicalOutput with ⟨L, M, sites, hphysical⟩
  refine ⟨L, M, sites, fun F A hA D shells H V₀ hV₀ => ?_⟩
  rcases hphysical Q F T hT hscale hn₀ with ⟨_sec, _terms, _slow, _rooted, hexpansion⟩
  have h := sourceRGSourceActionAt_zero_of_sourcePart_hasSum D shells H V₀ hV₀
    (fun S => (hexpansion.2 A hA S).2)
  refine ⟨h.1.trans ?_, h.2⟩
  unfold coefficientRgZeroJetRaw
  funext n a x
  split_ifs with hn
  · rw [coefficientRgTorusFirstStepOrderedBulkKernel_congr_pos
      (K₂ := fun S => initialEndpoint_bulkSignedKernel Q L M P.cutoff.cutoff (fun _ => 1)
          P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites S +
        coefficientRgFirstStepSignedSourcePartAt Q L M P.cutoff.cutoff
          P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites F A S)
      (fun S hS => by rw [hexpansion.1 S hS]) _ n (by omega)]
  · rfl

end TiltedIsing.Impl.RG

/-!
## `coefficientRgTorusFirstStepFamilyOutput_sourceActionAt_zero_of_cofinal`

```lean
theorem coefficientRgTorusFirstStepFamilyOutput_sourceActionAt_zero_of_cofinal
    {Ξ : Type} [TopologicalSpace Ξ]
    {Fa : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ Fa.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ Fa.parameterRange}
    {w : LiquidHoneycombWeights} {c : {x : ℝ // 0 < x}}
    {P : CoefficientRgTorusFirstStepParameters w} {n₀ : ℕ}
    [LinearOrder FieldOccurrence]
    (O : CoefficientRgTorusFirstStepFamilyOutput Fa β hβ ξ hξ w c P n₀)
    (Q : RGCoefficientSplitCertificate Fa β hβ ξ hξ)
    (T : ℕ → RGTorusShape)
    (hT : ∀ N, T N ∈ Fa.tori)
    (hscale : Filter.Tendsto (fun N => ((T N).scale : ℕ)) Filter.atTop Filter.atTop)
    (hn₀ : ∀ N, n₀ ≤ ((T N).scale : ℕ)) :
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching, ∃ sites : ℕ ≃ HexCoord,
      ∀ (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F),
        (∀ e, ‖A e‖ < P.sourceRadius) →
        ∀ (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
          (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p),
          CoefficientRgFirstStepSourceFreeTied V₀ O.bulkKernel →
          (sourceRGSourceActionAt D shells H V₀
              (coefficientRgFirstStepSourceField O.bulkKernel D.shell.p)
              (coefficientRgFirstStepUltravioletSource O.bulkKernel F) 0).field A =
            coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
              (fun S => initialEndpoint_bulkSignedKernel Q L M P.cutoff.cutoff (fun _ => 1)
                  P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites S +
                coefficientRgFirstStepSignedSourcePartAt Q L M P.cutoff.cutoff
                  P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites F A S) D.shell.p) ∧
          (sourceRGSourceActionAt D shells H V₀
              (coefficientRgFirstStepSourceField O.bulkKernel D.shell.p)
              (coefficientRgFirstStepUltravioletSource O.bulkKernel F) 0).sourceOnly A =
            coefficientRgFirstStepSignedSourcePartAt Q L M P.cutoff.cutoff
              P.cutoff.profile.toFun P.cutoff.cutoff.d.val sites F A ∅
```

* Source: `thm:torus-first-step` / the first-step output (Theorem 5.13 [`thm:bulk-first-step`]: the
  signed bulk expansion, coefficients of `A^m` including `1/m!`, Theorem 5.13 [`thm:bulk-first-step`]; analytic on
  the open source polydisc, Theorem 5.13 [`thm:bulk-first-step`]); §5.5.1 [`sec:bulk-sources`] ("`S_UV(A)` … the source-dependent constant from the first
  integration, with its value at zero subtracted").
* Inputs: the inputs `δ₀` and `S_UV` of `sourceRGSourceActionAt` are now DEFINED
  from the output's own `bulkKernel` (`coefficientRgFirstStepSourceField`,
  `coefficientRgFirstStepUltravioletSource`); `V₀` is characterized by
  `CoefficientRgFirstStepSourceFreeTied`. Its values are the zero-jet embedding of
  the reflected ordered `m = 0` kernel of the uncompensated interaction
  (`coefficientRgFirstStepSourceFreeTied_toJetKernel`). The cofinal field
  identity uses the signed expansion on nonempty supports since the embedding
  has `n ≥ 2`. The source-only scalar uses the source-part expansion at `∅`.
* Content: at step `0` and every source vector in the polydisc, the field part of
  the source-dependent action is the zero-jet embedding of the ordered kernel of
  the actual zero-source signed kernel plus the TERMWISE source part at `A`, and
  its source-only scalar is the field-free value of that source part.
* The termwise source part runs over the clusters meeting the sources only. The full kernel at `A`
  (as in `coefficientRgFirstStepSignedBulkAt … A` and `… A ∅ - bulkKernel ∅ 0`) is not used: its
  field-free value is a `tsum` over every translate of each vacuum cluster (not summable; Lean's default `0`).
* Edge-type map: `coefficientRgEdgeFirstSource` is the identity of
  `HexCoord × Fin 3`; `coefficientRgEdgeIndicator_eq_one_iff` proves that the
  law's edge indicator at `(x, r)` is the indicator of the edge from the black
  vertex at `x` to the white vertex at `honeycombNeighborCoord x r`, the edge of
  the first-step source (`firstSourceFreeSupport`, §5.2 [`sec:grassmann-input`]; §5.5.1 [`sec:bulk-sources`]).
* The Fermi points: the ordered kernels carry the flow chart's `D.shell.p`; the
  first-step packaging carries `initialEndpoint_fermiPoints` of the cutoff
  weights. Equality of the two is the chart choice of the matched flow (the
  moving centers, `TiedToMovingFirstStep`); it is not proved here.
-/

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
public import TiltedIsing.Impl.RG.FirstSourcesCombinedInputs
public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration

public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Tactic

/-!
# The moving first step with per-edge sources 

The bulk source functional uses the MATCHED member of the moving
dressed family (§5.5.1 [`sec:bulk-sources`]), so the first-step source kernel of the
producer is the moving first-step kernel at the tied chart parameter `y`
(Lemma 5.27 [`lem:moving-first-integration`]: "the proof of
`thm:bulk-first-step` applies uniformly to the fast part"), with the original
logarithmic edge sources of Remark 4.5 [`rem:rg-sources`] (§5.5.1 [`sec:bulk-sources`]).

The moving family `FirstStepFamilyData` so far had only a translation-invariant
twist per edge TYPE (`firstStepFamilyCanonicalSourceSeriesTerm`). This file adds
the per-EDGE sources, on the same combined input carrier as the fixed first step
(`FirstSourceCombinedInput`, Step 6 of the proof of Proposition 5.12 [`st:first-sources`]):

* `movingFirstSourceCombinedCumulant`: the connected Gaussian coefficient with
 the moving fast covariance and slow convolutions of the member `y`, the
 interaction vertices carrying their pattern source multipliers and the pure
 source vertices `K_e (e^{A(e)} - 1) ψ_b ψ_w`;
* `movingFirstStepSignedBulkAt`: the signed kernel at a finite source `A` on `J`
 (the moving analogue of `coefficientRgFirstStepSignedBulkAt`);
* `movingFirstStepSignedSourcePartAt`: its source-dependent part, taken TERMWISE
 (`term_i(A) - term_i(0)`), so that the field-free coefficient (`S = ∅`, the
 source constant `C(A) - C(0)`) is a sum over the tuples whose coefficient
 depends on `A` only;
* `movingFirstStepBulkKernel`: the coefficient of `A^m` (Theorem 5.13 [`thm:bulk-first-step`]: "the
 coefficient of `A^m` includes `1/m!`"), explicit per input tuple: the
 coefficient of a tuple is the product of its vertex coefficients, each an
 exponential polynomial of the sources (`κ_p ∏_{e ∈ P} e^{A_e}` for an
 interaction vertex, `K_e(e^{A_e} - 1)` for a pure source vertex); its `A^m`
 coefficient is the `m`-th coefficient of the product of the vertex series
 (`movingSourceVertexSeries`, `movingSourceTupleTaylor`). At `m = 0` the
 coefficient is the zero-source kernel `movingFirstStepSignedKernel … 1`.

The tuples run over the complete carrier `FirstSourceCombinedInput` (pure source
vertices off `J` have coefficient zero), so the coefficients do not depend on `J`.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-! ## The moving combined cumulant -/

/-- The actual mixed Gaussian connected coefficient of the moving member
`member`: the moving fast covariance and slow convolutions, interaction and pure
source vertices with their original paired words (the moving analogue of
`firstSourceCombinedCumulant`, Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
noncomputable def movingFirstSourceCombinedCumulant
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) : Algebra d :=
  let S := fun v => (firstSourceCombinedData L T (p v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S K member c site
  gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S K member)
    (fun v => coefficient v • ((firstSourceCombinedWord L T (p v)).map
      (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod)

omit [LinearOrder FieldOccurrence] in
/-- The vertex coefficients factor out of the cumulant (multilinearity). -/
theorem movingFirstSourceCombinedCumulant_coefficient
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ) :
    movingFirstSourceCombinedCumulant L T K member c site p coefficient =
      (∏ v, coefficient v) • movingFirstSourceCombinedCumulant L T K member c site p 1 := by
  unfold movingFirstSourceCombinedCumulant
  simp only [Pi.one_apply, one_smul]
  exact firstTreeCovarianceCumulant_smul_inputs _ _ _

/-- The source assignment on the complete carrier for a finite source `A` on
`J`: pattern edges see the physical edge source, pure source vertices only those
of `J` (the coefficient of `coefficientRgFirstStepSignedBulkAt`). -/
noncomputable def movingFirstSourceCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset FirstSourceEdge) (A : J → ℂ) :
    FirstSourceCombinedInput → ℂ :=
  firstSourceCombinedCoefficient Q w (fun _ => 1)
    (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0)
    J (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0)

/-- The logarithmic summand of one input tuple at the source `A`, with its
`(r+1)!` symmetry factor (as `firstSourceCombinedSeriesTerm`). -/
noncomputable def movingFirstSourceSeriesTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (member : ι)
    (J : Finset FirstSourceEdge) (A : J → ℂ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    movingFirstSourceCombinedCumulant L T K member 1 site i.2
      (movingFirstSourceCoefficient Q K.weights J A ∘ i.2)

/-- The unit-coefficient summand of one input tuple. -/
noncomputable def movingFirstSourceUnitTerm
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (member : ι)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ • movingFirstSourceCombinedCumulant L T K member 1 site i.2 1

theorem movingFirstSourceSeriesTerm_eq_smul
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (K : FirstStepFamilyData ι C) (member : ι)
    (J : Finset FirstSourceEdge) (A : J → ℂ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :
    movingFirstSourceSeriesTerm Q L T K member J A site i =
      (∏ v, movingFirstSourceCoefficient Q K.weights J A (i.2 v)) •
        movingFirstSourceUnitTerm L T K member site i := by
  unfold movingFirstSourceSeriesTerm movingFirstSourceUnitTerm
  rw [movingFirstSourceCombinedCumulant_coefficient, smul_comm]
  rfl

/-! ## The signed kernel at a finite source and its source-dependent part -/

/-- **The moving signed bulk kernel at a finite source** `A` on `J`: the
physical-basis coefficient of the support `S` (window convention of
`movingFirstStepSignedKernel`), summed over all input tuples. The moving
analogue of `coefficientRgFirstStepSignedBulkAt` (Theorem 5.13 [`thm:bulk-first-step`] with the
moving fast covariance, Lemma 5.27 [`lem:moving-first-integration`]). -/
noncomputable def movingFirstStepSignedBulkAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    initialEndpoint_supportSign sites S *
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
          (movingFirstSourceSeriesTerm Q L T K y J A
            (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
  else 0

/-- **The source-dependent part of the moving signed kernel**, termwise: each
tuple contributes `term_i(A) - term_i(0)`. Tuples whose coefficient does not
depend on `A` contribute zero, so the field-free value (`S = ∅`) is the source
constant `C(A) - C(0)` (Theorem 5.13 [`thm:bulk-first-step`], "including terms with no remaining
fermion field"). -/
noncomputable def movingFirstStepSignedSourcePartAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (S : Finset FieldOccurrence) : ℂ :=
  if FirstTreePhysicalSupport S then
    initialEndpoint_supportSign sites S *
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
          (movingFirstSourceSeriesTerm Q L T K y J A
              (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i -
            movingFirstSourceSeriesTerm Q L T K y J 0
              (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
  else 0

/-- At zero source the source-dependent part vanishes. -/
theorem movingFirstStepSignedSourcePartAt_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (J : Finset FirstSourceEdge) (S : Finset FieldOccurrence) :
    movingFirstStepSignedSourcePartAt Q K L T sites y J 0 S = 0 := by
  unfold movingFirstStepSignedSourcePartAt
  split_ifs <;> simp

/-! ## The coefficients of the source monomials -/

omit [LinearOrder FieldOccurrence] in
theorem movingSourceNeighbor_injective (x : HexCoord) :
    Function.Injective (honeycombNeighborCoord x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [honeycombNeighborCoord, Prod.ext_iff]
  omega

omit [LinearOrder FieldOccurrence] in
/-- The physical source edge map is injective. -/
theorem torusFirstStepSourceEdge_injective : Function.Injective torusFirstStepSourceEdge := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ h
  simp only [torusFirstStepSourceEdge, blackVertex, whiteVertex, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, -⟩, h2, -⟩ := h
  exact Prod.ext rfl (movingSourceNeighbor_injective x h2)

/-- The source edges whose physical edge lies in a planar pattern: the variables
of its source multiplier `∏_{edge ∈ P} e^{A(edge)}`. -/
noncomputable def movingSourcePatternEdges (P : RGPlanarPattern) : Finset FirstSourceEdge :=
  (rgPlanarPatternEdges P).preimage torusFirstStepSourceEdge
    torusFirstStepSourceEdge_injective.injOn

/-- The exponential series `e^{X_e}` in the variable of the edge `e`. -/
noncomputable def movingSourceExpSeries (e : FirstSourceEdge) : MvPowerSeries FirstSourceEdge ℂ :=
  fun n => if n = Finsupp.single e (n e) then (((n e).factorial : ℂ))⁻¹ else 0

/-- **The source series of one combined input**: `κ_p ∏_{e ∈ P} e^{X_e}` for an
interaction vertex (pattern source multiplier, `rgPlanarPatternSourceMultiplier`),
`K_e (e^{X_e} - 1)` for a pure source vertex (`firstSourceFreeCoefficient`), with
the zero-twist coefficients. -/
noncomputable def movingSourceVertexSeries
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) : FirstSourceCombinedInput → MvPowerSeries FirstSourceEdge ℂ
  | .inl p => MvPowerSeries.C (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p) *
      ∏ e ∈ movingSourcePatternEdges p.1, movingSourceExpSeries e
  | .inr e => MvPowerSeries.C (rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (torusFirstStepSourceEdge e)) * (movingSourceExpSeries e - 1)

/-- The coefficient of `A^m` of the tuple coefficient `∏_v c_v(A)`: the `m`-th
coefficient of the product of the vertex source series. -/
noncomputable def movingSourceTupleTaylor
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (m : CoefficientRgFirstStepPlanarMultiIndex)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) : ℂ :=
  MvPowerSeries.coeff m (∏ v, movingSourceVertexSeries Q w (i.2 v))

/-- **The coefficient of `A^m` of the moving first-step kernel** (Theorem 5.13 [`thm:bulk-first-step`];
the coefficient includes `1/m!`): at `m = 0` the zero-source kernel
`movingFirstStepSignedKernel … 1`; at `m ≠ 0` the signed sum over input tuples of
the tuple's `A^m` coefficient times its unit-coefficient summand. -/
noncomputable def movingFirstStepBulkKernel
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence)
    (m : CoefficientRgFirstStepPlanarMultiIndex) : ℂ :=
  if m = 0 then movingFirstStepSignedKernel Q K L T 1 sites y S
  else if FirstTreePhysicalSupport S then
    initialEndpoint_supportSign sites S *
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        movingSourceTupleTaylor Q K.weights m i *
          (monomialBasis (firstTreeSupportWindowSize sites S)).coord
            (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
            (movingFirstSourceUnitTerm L T K y
              (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
  else 0

/-- The zero-source coefficient is the moving zero-source kernel. -/
@[simp] theorem movingFirstStepBulkKernel_zero_index
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence) :
    movingFirstStepBulkKernel Q K L T sites y S 0 =
      movingFirstStepSignedKernel Q K L T 1 sites y S := by
  simp [movingFirstStepBulkKernel]

/-- **The expansion of the moving source part in source monomials** (the moving
analogue of `coefficientRgTorusFirstStepSignedBulkExpansion` (ii), Theorem 5.13 [`thm:bulk-first-step`]): on the
open source polydisc of radius `sourceRadius`, for every support `S`, the
monomials `m ≠ 0` sum to the source-dependent part. A statement; see
`movingFirstStepSignedSourcePartExpansion_of_summable`. -/
def MovingFirstStepSignedSourceExpansion
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (sourceRadius : ℝ) (J : Finset FirstSourceEdge) : Prop :=
  ∀ A : J → ℂ, (∀ e, ‖A e‖ < sourceRadius) → ∀ S : Finset FieldOccurrence,
    HasSum (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else movingFirstStepBulkKernel Q K L T sites y S m *
          ∏ e ∈ m.support, (if h : e ∈ J then A ⟨e, h⟩ else 0) ^ m e)
      (movingFirstStepSignedSourcePartAt Q K L T sites y J A S)

end TiltedIsing.Impl.RG

/-!
## `movingFirstStepSignedBulkAt`, `movingFirstStepSignedSourcePartAt`

```lean
noncomputable def movingFirstStepSignedBulkAt Q K L T sites (y: ι) (J: Finset FirstSourceEdge)
 (A: J → ℂ) (S: Finset FieldOccurrence): ℂ
-- if physical S: supportSign S * ∑' i, coord_S (movingFirstSourceSeriesTerm Q L T K y J A site_S i)
noncomputable def movingFirstStepSignedSourcePartAt … : ℂ
-- the same with the termwise difference term_i(A) - term_i(0)
```

* Source: Step 6 of the proof of Proposition 5.12 [`st:first-sources`] (interaction and pure source vertices in one Gaussian
 cumulant), Theorem 5.13 [`thm:bulk-first-step`] (the signed bulk kernel with sources), Lemma 5.27 [`lem:moving-first-integration`]
 (the first step with the moving fast covariance
 `g_{f,y}`), (the producer uses the matched member).
* Objects: the moving fast covariance and slow convolutions of the member `y`
 (`firstStepFamilyPatchOriginalCovariance`, `firstStepFamilyPatchOriginalExternal`),
 the combined input carrier and paired words of the fixed first step
 (`firstSourceCombinedData`, `firstSourceCombinedWord`), the source coefficient of
 `coefficientRgFirstStepSignedBulkAt` (`movingFirstSourceCoefficient`, zero twist),
 the window/sign convention of `movingFirstStepSignedKernel`.
* Modelling choices: (1) the tuples run over the complete carrier
 `FirstSourceCombinedInput`; pure source vertices off `J` have coefficient `0`
 (`firstSourceCombinedCoefficient`), so this equals the sum over the finite inputs
 `FirstSourceFiniteInput J` of the fixed kernel (reindexing not proved here);
 (2) the field-free support `S = ∅` is kept (the source constant). The FULL
 kernel at `S = ∅` contains the source-free vacuum, a sum over all translates
 of each connected vacuum cluster, which is not summable in infinite volume
 (HEURISTIC), so `movingFirstStepSignedBulkAt … ∅` is a junk value; the
 source-dependent part is therefore taken TERMWISE
 (`movingFirstStepSignedSourcePartAt`), where every tuple not touching the
 sources cancels.

## `movingFirstStepBulkKernel`

```lean
noncomputable def movingFirstStepBulkKernel Q K L T sites y (S: Finset FieldOccurrence)
 (m: CoefficientRgFirstStepPlanarMultiIndex): ℂ :=
 if m = 0 then movingFirstStepSignedKernel Q K L T 1 sites y S
 else if FirstTreePhysicalSupport S then
 supportSign S * ∑' i, movingSourceTupleTaylor Q K.weights m i * coord_S (unit term i)
 else 0
```

* Source: Theorem 5.13 [`thm:bulk-first-step`] (`C(A) + V(ψ) = Σ_{S,m} w(S;m) ψ_S A^m`; "the coefficient
 of `A^m` includes `1/m!`").
* `movingSourceTupleTaylor m i` is the `m`-th coefficient of the product of the
 vertex source series (`κ_p ∏_{e ∈ P} e^{X_e}`, `K_e (e^{X_e} - 1)`); that this
 product converges absolutely to the actual tuple coefficient at every source is
 PROVEN (`movingSourceTupleTaylor_absEval`, `CoefficientRgMovingSourceTaylor`).
* At `m = 0` the coefficient is the zero-source kernel of the moving node
 (`movingFirstStepSignedKernel … 1`, vacuum suppressed), from which the tied
 `U_{β,y}` is built; this is the only `m = 0` value the producer reads.
* Independent of the edge set `J` (the coefficients are formal).

## `MovingFirstStepSignedSourceExpansion`

```lean
def MovingFirstStepSignedSourceExpansion Q K L T sites y (sourceRadius: ℝ)
 (J: Finset FirstSourceEdge): Prop :=
 ∀ A: J → ℂ, (∀ e, ‖A e‖ < sourceRadius) → ∀ S,
 HasSum (fun m => if m = 0 then 0 else movingFirstStepBulkKernel … S m *
 ∏ e ∈ m.support, (if h: e ∈ J then A ⟨e, h⟩ else 0) ^ m e)
 (movingFirstStepSignedSourcePartAt Q K L T sites y J A S)
```

* Source: Theorem 5.13 [`thm:bulk-first-step`] (analytic on the open source polydisc), Theorem 5.13 [`thm:bulk-first-step`].
* The target is the source-dependent part (monomials `m ≠ 0`), so the clause at
 `S = ∅` is the source constant and not the junk value of a divergent vacuum sum.
 The fixed `coefficientRgTorusFirstStepSignedBulkExpansion` is stated in the same form (its clause (ii), against
 `coefficientRgFirstStepSignedSourcePartAt`; the `m = 0` coefficient separately).
* PROVEN UNDER `MovingFirstStepSourceDoubleSummable`
 (`movingFirstStepSignedSourceExpansion_of_summable`).
-/

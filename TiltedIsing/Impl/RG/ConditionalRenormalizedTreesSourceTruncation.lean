-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceInitialMemory
public import TiltedIsing.Impl.RG.JetKernelChartTruncation
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling

/-! # Truncation-limit clauses on source interactions and local betas

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The joint degree and range cutoff acts on the initial
representative before taking the source remainder. Output errors are
measured on the physical classes, in the dimensionless root units.
-/

public section
open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- The ordered symbol of a source action at a physical momentum. -/
@[expose] noncomputable def SourceRGAction.physicalSymbol
    {D : AdaptedInfraredCutoffData} {j : ℕ} (A : SourceRGAction D j)
    (n : ℕ) (α : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ)
    (hq : SourceRGPhysicalMomenta D j α q) : ℂ :=
  Quotient.liftOn A (fun K => K.symbol n α q) (fun _ _ h => h n α q hq)

/-- The size of the difference of two physical actions. The infimum is
over kernels representing the difference of their symbols on the slow
fields. This formulation needs no summability of a particular pair of
raw representatives. -/
@[expose] noncomputable def SourceRGAction.rootDifferenceSize
    {D : AdaptedInfraredCutoffData} {j : ℕ} (κ ρ : ℝ) (A B : SourceRGAction D j) : ℝ≥0∞ :=
  ⨅ K : {K : JetKernel D.shell.p // ∀ n α q (hq : SourceRGPhysicalMomenta D j α q),
      K.symbol n α q = A.physicalSymbol n α q hq - B.physicalSymbol n α q hq},
    K.val.normAt κ ρ (infraredScale D.shell j)

/-- The difference of two finite-norm representatives bounds the
class difference. Summability is used only for these representatives. -/
theorem sourceRGAction_rootDifferenceSize_le_representatives
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ)
    (A B : SourceRGAction D j) (K L : JetKernel D.shell.p)
    (hK : Quotient.mk (sourceRGActionSetoid D j) K = A)
    (hL : Quotient.mk (sourceRGActionSetoid D j) L = B)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hKn : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hLn : L.FiniteAt κ ρ (infraredScale D.shell j)) :
    A.rootDifferenceSize κ ρ B ≤ (K.add (L.smul (-1))).normAt κ ρ (infraredScale D.shell j) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  let P := K.add (L.smul (-1))
  have hzero (G : JetKernel D.shell.p) (α : Fin 1 → Fin 4) (q : Fin 1 → ℝ × ℝ) :
      G.symbol 0 α q = 0 := by
    unfold JetKernel.symbol
    have hv (a : Fin 1 → JetLeg) (x : Fin 1 → ℤ × ℤ) : G.value 1 a x = 0 :=
      G.support 1 a (fun h => by omega) x
    simp only [hv, zero_mul, tsum_zero, Finset.sum_const_zero]
  have hsym (n : ℕ) (α : Fin (n+1) → Fin 4) (q : Fin (n+1) → ℝ × ℝ)
      (hq : SourceRGPhysicalMomenta D j α q) :
      P.symbol n α q = A.physicalSymbol n α q hq - B.physicalSymbol n α q hq := by
    rw [← hK, ← hL]
    change P.symbol n α q = K.symbol n α q - L.symbol n α q
    cases n with
    | zero => rw [hzero, hzero, hzero, sub_zero]
    | succ n =>
      change (K.add (L.smul (-1))).symbol (n+1) α q = _
      rw [hKn.symbol_add (hLn.smul (-1)) hκ hρ hs n, JetKernel.symbol_smul]
      ring
  let I := {K' : JetKernel D.shell.p // ∀ n α q (hq : SourceRGPhysicalMomenta D j α q),
    K'.symbol n α q = A.physicalSymbol n α q hq - B.physicalSymbol n α q hq}
  let f (K' : I) := K'.val.normAt κ ρ (infraredScale D.shell j)
  exact iInf_le f (⟨P, hsym⟩ : I)

/-- The source root-norm convergence clause for a family of prescribed
histories on a smaller parameter domain `U`. The initial representative
is fixed and every member of the family uses its same truncation. -/
@[expose] noncomputable def ConditionalRenormalizedTreesRootTruncationStatement
    {E : Type*} (D : AdaptedInfraredCutoffData)
    (shells : E → SourceRGNormalizedShells)
    (H : E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ : ℝ) (j : ℕ) (U : Set E) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ x ∈ U,
    SourceRGAction.rootDifferenceSize (D := D) (j := j) κ ρ
      (coefficientRgSampledIntegratedAction D (shells x) (H x) (V₀.truncate N) j)
      (coefficientRgSampledIntegratedAction D (shells x) (H x) V₀ j) ≤ ENNReal.ofReal η

/-- The localized beta and its first parameter derivative converge
uniformly on the smaller domain. The limit is the analytic beta of
the untruncated source interaction. -/
@[expose] noncomputable def ConditionalRenormalizedTreesBetaTruncationStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData)
    (shells : E → SourceRGNormalizedShells)
    (H : E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (j : ℕ) (U : Set E) : Prop :=
  let B := fun x : E => jetFlowLocalEncode (sourceRGSampledGeneratedBeta D (shells x) (H x) V₀ j)
  let Bₙ := fun (N : ℕ) (x : E) =>
    jetFlowLocalEncode (sourceRGSampledGeneratedBeta D (shells x) (H x) (V₀.truncate N) j)
  AnalyticOnNhd ℂ B U ∧
    TendstoUniformlyOn Bₙ B atTop U ∧
    TendstoUniformlyOn (fun N => fderiv ℂ (Bₙ N)) (fderiv ℂ B) atTop U

/-- The initial-scale clause follows from absolute summability before
any shell integration. The same cutoff works for the whole parameter
domain because the source input is fixed. -/
theorem sourceRGRootTruncation_zero_of_finiteAt
    {E : Type*} (D : AdaptedInfraredCutoffData)
    (shells : E → SourceRGNormalizedShells) (H : E → JetKernelPrescribedHistory)
    (V₀ : JetKernel D.shell.p) (κ ρ : ℝ) (U : Set E)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV₀ : V₀.FiniteAt κ ρ (infraredScale D.shell 0)) :
    ConditionalRenormalizedTreesRootTruncationStatement D shells H V₀ κ ρ 0 U := by
  intro η hη
  have ht := hV₀.truncationTail_tendsto_zero
  have hh : ∀ᶠ N : ℕ in atTop,
      (V₀.truncationTail N).normAt κ ρ (infraredScale D.shell 0) < ENNReal.ofReal η :=
    (tendsto_order.1 ht).2 _ (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [hh] with N hN x _
  have hVN : (V₀.truncate N).FiniteAt κ ρ (infraredScale D.shell 0) :=
    (V₀.truncate_normAt_le N _ _ _).trans_lt hV₀
  apply (sourceRGAction_rootDifferenceSize_le_representatives D 0 κ ρ
    _ _ (V₀.truncate N) V₀ rfl rfl hκ hρ hVN hV₀).trans
  have he : (V₀.truncate N).add (V₀.smul (-1)) = (V₀.truncationTail N).smul (-1) := by
    apply JetKernel.ext_value
    funext n a y
    have hh₀ := congrArg (fun K : JetKernel D.shell.p => K.value n a y)
      (V₀.truncate_add_tail N)
    change (V₀.truncate N).value n a y + (V₀.truncationTail N).value n a y =
      V₀.value n a y at hh₀
    change (V₀.truncate N).value n a y + (-1) * V₀.value n a y =
      (-1) * (V₀.truncationTail N).value n a y
    rw [← hh₀]
    ring
  rw [he, JetKernel.smul_normAt]
  simpa using hN.le

end TiltedIsing.Impl.RG

/-!
## Statements

### `ConditionalRenormalizedTreesRootTruncationStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesRootTruncationStatement
    {E : Type*} (D : AdaptedInfraredCutoffData)
    (shells : E → SourceRGNormalizedShells)
    (H : E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ : ℝ) (j : ℕ) (U : Set E) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ x ∈ U,
    SourceRGAction.rootDifferenceSize (D := D) (j := j) κ ρ
      (coefficientRgSampledIntegratedAction D (shells x) (H x) (V₀.truncate N) j)
      (coefficientRgSampledIntegratedAction D (shells x) (H x) V₀ j) ≤ ENNReal.ofReal η
```

* The initial action is truncated in degree and spatial diameter before taking its remainder.
* One cutoff threshold works for each positive error tolerance and all parameters in U.
* The bound is on the dimensionless weighted size of the difference class at the output scale.

### `ConditionalRenormalizedTreesBetaTruncationStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesBetaTruncationStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData)
    (shells : E → SourceRGNormalizedShells)
    (H : E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (j : ℕ) (U : Set E) : Prop :=
  let B := fun x : E => jetFlowLocalEncode (sourceRGSampledGeneratedBeta D (shells x) (H x) V₀ j)
  let Bₙ := fun (N : ℕ) (x : E) =>
    jetFlowLocalEncode (sourceRGSampledGeneratedBeta D (shells x) (H x) (V₀.truncate N) j)
  AnalyticOnNhd ℂ B U ∧
    TendstoUniformlyOn Bₙ B atTop U ∧
    TendstoUniformlyOn (fun N => fderiv ℂ (Bₙ N)) (fderiv ℂ B) atTop U
```

* The fixed initial representative and its truncations use the same parameter-dependent history.
* The limit is the beta computed by zero-momentum localization of the untruncated interaction.
* The three conjuncts assert analyticity and uniform convergence of the values and first derivatives.

-/

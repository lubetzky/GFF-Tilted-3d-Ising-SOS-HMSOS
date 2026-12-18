-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesStatements
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelInitialRepresentation

/-! # Uniform scopes for the source-free tree estimates, Theorem 5.17 [`thm:conditional-renormalized-trees`] -/

public section
open Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Small prescribed local jets and ratios through the root step, with
one fixed set of shell constants. -/
@[expose] noncomputable def SourceRGHistoryBounds
    (D : AdaptedInfraredCutoffData) (κ c₁ cΓ ε : ℝ) (j : ℕ)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) : Prop :=
  ∀ k ≤ j, ‖jetFlowLocalEncode (H.localCoefficients k)‖ ≤ ε ∧
    ‖H.normalization k - 1‖ ≤ ε ∧ SourceRGShellBounds D k κ c₁ cΓ (g k)

/-- The signed normally summable root series represent the source
-trimmed remainder and generated beta. The beta root is read at the
untrimmed output scale. -/
@[expose] noncomputable def ConditionalRenormalizedTreesSourceRepresentationStatement
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ : ℝ) (j : ℕ) : Prop :=
  ConditionalRenormalizedTreesSampledRepresentationStatement D g H V₀ κ ρ j

/-- Shared quantifiers for source initial and local endpoint memory at
irrelevant and beta roots, and the signed one-propagator derivative.
The true endpoint budget is imposed on the kernel before subtraction. -/
@[expose] noncomputable def ConditionalRenormalizedTreesUniformShortMemoryStatement
    (D : AdaptedInfraredCutoffData) (κ c₁ cΓ : {x : ℝ // 0 < x}) : Prop :=
  ∃ (ρ : {x : ℝ // 0 < x}) (ε₀ C : ℝ),
    1 ≤ ρ.val ∧ 0 < ε₀ ∧ ε₀ ≤ ρ.val⁻¹ ∧ 0 < C ∧
    ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
    ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
      (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
    conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
    ∀ (j : ℕ) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory),
    SourceRGHistoryBounds D κ c₁ cΓ ε.val j g H →
    let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
    ConditionalRenormalizedTreesInitialMemoryStatement D g H V κ ρ C δ j ∧
    ConditionalRenormalizedTreesInitialBetaMemoryStatement D g H V C δ j ∧
    (∀ (k n : ℕ) (M : JetLocalCoefficients), k + 1 + n ≤ j →
      ConditionalRenormalizedTreesLocalMemoryStatement D g H V κ ρ C k n M) ∧
    (∀ (k : ℕ) (M : JetLocalCoefficients), k ≤ j →
      ConditionalRenormalizedTreesLocalBetaMemoryStatement D g H V κ ρ C k j M) ∧
    (∀ (k : ℕ) (d : ℝ) (dg : Fin 2 → (ℝ × ℝ) → ℂ), k ≤ j → 0 < d →
      SourceRGShellBounds D k κ (d * c₁) (d * cΓ) dg →
      ConditionalRenormalizedTreesPropagatorRootMemoryStatement D g H V κ ρ C d k j dg ∧
      ConditionalRenormalizedTreesPropagatorBetaMemoryStatement D g H V κ ρ C d k j dg)

/-- On a smaller parameter domain, action values and beta readouts
retain the same cutoff approximation uniformly in those parameters.
The derivative clause uses Fréchet derivatives in the same chart as
the untruncated action. -/
@[expose] noncomputable def ConditionalRenormalizedTreesSourceDerivativeTruncationStatement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData) (g : E → SourceRGNormalizedShells)
    (H : E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ : ℝ) (ρ : {x : ℝ // 0 < x}) (j : ℕ) (U : Set E) : Prop :=
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ.val, infraredScale D.shell j, ρ.property,
    div_pos D.shell.dStar.property (by positivity)⟩
  ∃ F : E → JetKernelTreeFullSpace D.shell.p Q,
    ∃ Fₙ : ℕ → E → JetKernelTreeFullSpace D.shell.p Q,
      AnalyticOnNhd ℂ F U ∧ (∀ N, AnalyticOnNhd ℂ (Fₙ N) U) ∧
      (∀ x ∈ U, Quotient.mk (sourceRGActionSetoid D j) (F x).val =
        coefficientRgSampledIntegratedAction D (g x) (H x) V₀ j) ∧
      (∀ N x, x ∈ U → Quotient.mk (sourceRGActionSetoid D j) (Fₙ N x).val =
        coefficientRgSampledIntegratedAction D (g x) (H x) (V₀.truncate N) j) ∧
      TendstoUniformlyOn Fₙ F atTop U ∧
      TendstoUniformlyOn (fun N => fderiv ℂ (Fₙ N)) (fderiv ℂ F) atTop U ∧
      ConditionalRenormalizedTreesBetaTruncationStatement D g H V₀ j U

end TiltedIsing.Impl.RG

/-!
## Statements

### `ConditionalRenormalizedTreesSourceRepresentationStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesSourceRepresentationStatement
 (D: AdaptedInfraredCutoffData) (g: SourceRGNormalizedShells)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
 (κ ρ : ℝ) (j: ℕ): Prop :=
 ConditionalRenormalizedTreesSampledRepresentationStatement D g H V₀ κ ρ j
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Root representatives realize the source classes, the normal sum recovers the interaction class, and the sum of localized readouts recovers the generated beta.

### `ConditionalRenormalizedTreesUniformShortMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesUniformShortMemoryStatement
 (D: AdaptedInfraredCutoffData) (κ c₁ cΓ : {x: ℝ // 0 < x}): Prop :=
 ∃ (ρ : {x: ℝ // 0 < x}) (ε₀ C: ℝ),
 1 ≤ ρ.val ∧ 0 < ε₀ ∧ ε₀ ≤ ρ.val⁻¹ ∧ 0 < C ∧
 ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
 ∀ (W: RenormalizedQuasiparticleInteraction) (hp: W.fermiPoint = D.shell.p)
 (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
 conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
 ∀ (j: ℕ) (g: SourceRGNormalizedShells) (H: JetKernelPrescribedHistory),
 SourceRGHistoryBounds D κ c₁ cΓ ε.val j g H →
 let V: JetKernel D.shell.p := hp ▸ W.toJetKernel
 ConditionalRenormalizedTreesInitialMemoryStatement D g H V κ ρ C δ j ∧
 ConditionalRenormalizedTreesInitialBetaMemoryStatement D g H V C δ j ∧
 (∀ (k n: ℕ) (M: JetLocalCoefficients), k + 1 + n ≤ j →
 ConditionalRenormalizedTreesLocalMemoryStatement D g H V κ ρ C k n M) ∧
 (∀ (k: ℕ) (M: JetLocalCoefficients), k ≤ j →
 ConditionalRenormalizedTreesLocalBetaMemoryStatement D g H V κ ρ C k j M) ∧
 (∀ (k: ℕ) (d: ℝ) (dg: Fin 2 → (ℝ × ℝ) → ℂ), k ≤ j → 0 < d →
 SourceRGShellBounds D k κ (d * c₁) (d * cΓ) dg →
 ConditionalRenormalizedTreesPropagatorRootMemoryStatement D g H V κ ρ C d k j dg ∧
 ConditionalRenormalizedTreesPropagatorBetaMemoryStatement D g H V κ ρ C d k j dg)
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Constants precede the endpoint W, its budget, the scale, the prescribed history and all marks. The endpoint budget is imposed before subtraction. Only steps through j enter the estimate. The degree weight ρ is fixed before ε, with ε ≤ ρ⁻¹, as in 

### `ConditionalRenormalizedTreesSourceDerivativeTruncationStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesSourceDerivativeTruncationStatement
 {E: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (D: AdaptedInfraredCutoffData) (g: E → SourceRGNormalizedShells)
 (H: E → JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
 (κ : ℝ) (ρ : {x: ℝ // 0 < x}) (j: ℕ) (U: Set E): Prop :=
 let Q: JetKernelTreeNormParameters := ⟨κ, ρ.val, infraredScale D.shell j, ρ.property,
 div_pos D.shell.dStar.property (by positivity)⟩
 ∃ F: E → JetKernelTreeFullSpace D.shell.p Q,
 ∃ Fₙ : ℕ → E → JetKernelTreeFullSpace D.shell.p Q,
 AnalyticOnNhd ℂ F U ∧ (∀ N, AnalyticOnNhd ℂ (Fₙ N) U) ∧
 (∀ x ∈ U, Quotient.mk (sourceRGActionSetoid D j) (F x).val =
 coefficientRgSampledIntegratedAction D (g x) (H x) V₀ j) ∧
 (∀ N x, x ∈ U → Quotient.mk (sourceRGActionSetoid D j) (Fₙ N x).val =
 coefficientRgSampledIntegratedAction D (g x) (H x) (V₀.truncate N) j) ∧
 TendstoUniformlyOn Fₙ F atTop U ∧
 TendstoUniformlyOn (fun N => fderiv ℂ (Fₙ N)) (fderiv ℂ F) atTop U ∧
 ConditionalRenormalizedTreesBetaTruncationStatement D g H V₀ j U
```

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The representatives and their derivatives converge uniformly on the smaller domain, and the beta statement retains the same cutoff parameter and same history.

-/

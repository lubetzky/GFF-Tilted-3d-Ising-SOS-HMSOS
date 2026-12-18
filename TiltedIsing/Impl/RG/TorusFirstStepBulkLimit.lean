-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesAnchoredBulkLimit
public import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import Mathlib.Tactic

/-! # The torus first-step bulk limit -/

@[expose] public section
open Classical Filter
open scoped Topology ENNReal NNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

/-- Uniform reserved rooted bound at one fixed admissible inverse
temperature and parameter. -/
def TorusFirstTreesReservedAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c a η ρ₀ : ℝ) (B : ℝ≥0∞) : Prop :=
  ∃ N : ℕ, ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
    ∀ e (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      let base (p : TorusFirstTreesInput T Finset.univ) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
      ∀ root, torusFirstTreesFullFootprintRootedMass cut y c (2*a) η ρ out base root ≤ B

/-- The bulk value uses the actual planar first-step kernel, including
its thin/fat regrouping, finite sources, and field-degree weight. -/
def TorusFirstTreesPlanarKernelAgreementAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c ρ₀ : ℝ) (z : HexCoord := 0) : Prop :=
  ∀ (hβ : β ∈ D.betaRange) (hξ : ξ ∈ D.parameterRange)
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori),
    Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
    ∀ (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
    ∀ (source : F → ℂ), (∀ e, ‖source e‖ ≤ ρ) →
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
      (S : Finset FieldOccurrence), FirstTreePhysicalSupport S →
    ∀ (b : Bool), torusFirstTreesBulkOccurrence (z,b) ∈ S →
      torusFirstTreesBulkPlanarEffective D β ξ cut L M F source c sites S =
        torusFirstTreesWeightedPlanarKernel Q cut c F source L M sites S

/-- The fixed-root convergence both for each actual output coefficient
and in every smaller positive anchored norm. -/
def TorusFirstStepBulkLimitAt
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c a ρ₀ : ℝ) (z : HexCoord := 0) : Prop :=
  TorusFirstTreesBulkFixedOutputAt D β ξ cut c ρ₀ z ∧
    (∀ a' : ℝ, 0 < a' → a' < a → TorusFirstTreesAnchoredBulkLimitAt D β ξ cut c a' ρ₀ z) ∧
    TorusFirstTreesPlanarKernelAgreementAt D β ξ cut c ρ₀ z

/-- Fixed-output convergence with the finite comparison charts
translated to an arbitrary planar root (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
The reserved bulk-limit estimate is already uniform over torus roots,
so translating the charts uses the very same constants. -/
theorem torusFirstStep_bulkFixedOutputAt_anyRoot_of_reserved
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (cut : TorusFirstStepCutoff)
    (hprofile : cut.profile = firstParametersProfile) (c a η ρ₀ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (z : HexCoord) (hreserve : TorusFirstTreesReservedAt D β ξ cut c a η ρ₀ B) :
    TorusFirstTreesBulkFixedOutputAt D β ξ cut c ρ₀ z := by
  unfold TorusFirstTreesBulkFixedOutputAt
  intro T hT hscale F ρ hρ hρmax L M d site U hsite root hroot
  refine torusFirstTrees_bulkFixedOutputSum_of_reservedMass D T hT hscale β hβ ξ hξ cut
    hprofile L M c (2*a) η ρ (by positivity) hη hρ F site U hsite root hroot B hB ?_
  obtain ⟨N,hN⟩ := hreserve
  have hlarge : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ ((T n).scale : ℝ) :=
    tendsto_atTop.mp hscale _
  filter_upwards [hlarge] with n hn
  intro y hy₀ hy₁ hy₂ d' out
  exact hN (T n) (hT n) (by exact_mod_cast hn) y hy₀ hy₁ hy₂ ρ hρ hρmax d' out _

/-- The same reserved bound supplies the finite-coefficient and anchored
forms of the bulk limit. -/
theorem torusFirstStep_bulkLimitAt_of_reserved
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (cut : TorusFirstStepCutoff)
    (hprofile : cut.profile = firstParametersProfile) (c a η ρ₀ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    {z : HexCoord} (hreserve : TorusFirstTreesReservedAt D β ξ cut c a η ρ₀ B) :
    TorusFirstStepBulkLimitAt D β ξ cut c a ρ₀ z := by
  have hfixed := torusFirstStep_bulkFixedOutputAt_anyRoot_of_reserved D β hβ ξ hξ cut
    hprofile c a η ρ₀ ha hη B hB z hreserve
  refine ⟨hfixed,?_,?_⟩
  · intro a' ha' hagap
    exact torusFirstTrees_anchoredBulkLimit_of_reserve D β ξ cut c a' (2*a) η ρ₀
      ha'.le (by linarith) hη.le hfixed B hB hreserve
  · intro _ _ Q T hT hscale F ρ hρ hρmax source hsource L M sites S hS root hroot
    exact torusFirstTrees_bulkLimitPlanarIdentification Q cut hprofile c ρ₀ hfixed T hT hscale
      F ρ hρ hρmax source hsource L M sites S hS root hroot

/-- Torus bulk-limit node (the proof of Theorem 5.15 [`thm:torus-first-step`]). At fixed inverse
temperature and root, actual connected coefficients converge
uniformly on the finite source polydisc and in every smaller
positive spatial norm. The original paired monomial makes the bulk
coefficients independent of auxiliary entropy patches. -/
theorem torusFirstStep_bulkLimit_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ≥0) :
    ∃ (cut : TorusFirstStepCutoff) (a ρ₀ : ℝ),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < a ∧ 0 < ρ₀ ∧
      (∀ (L₁ L₂ : ℕ+) (M₁ M₂ : Dimers.PlaneHoneycombMatching) (d r : ℕ)
        (site : Fin d → HexCoord) (p : Fin (r+1) → TorusFirstTreesPlanarInput)
        (fat₁ fat₂ : Fin (r+1) → Bool) (coefficient : Fin (r+1) → ℂ),
        firstSourceCombinedCumulant L₁ M₁ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
          (fun v => (p v).combined (fat₁ v)) coefficient =
        firstSourceCombinedCumulant L₂ M₂ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
          (fun v => (p v).combined (fat₂ v)) coefficient) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
        TorusFirstStepBulkLimitAt D β ξ cut c a ρ₀ := by
  obtain ⟨cut,a,η,ρ₀,K,b,M,hw,hprofile,ha,hη,hρ₀,_,_,_,hM,_,hbound⟩ :=
    torusFirstTrees_signedFullFootprintMass_le_of_externalInputs D hparity hexistence w c
  refine ⟨cut,a,ρ₀,hw,hprofile,ha,hρ₀,?_,?_⟩
  · intro L₁ L₂ M₁ M₂ d r site p fat₁ fat₂ coefficient
    exact torusFirstStep_bulkPlanarPatch_independent cut hprofile c L₁ L₂ M₁ M₂ site
      p fat₁ fat₂ coefficient
  filter_upwards [hbound] with β hβbounds
  intro hβ ξ hξ
  obtain ⟨N,hN⟩ := hβbounds hβ
  let δ := ENNReal.ofReal (K * Real.exp (-b * Real.rpow β (2/5)))
  let B := M * (δ + ENNReal.ofReal ρ₀)
  have hB : B ≠ ⊤ := (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hM)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)).ne
  refine torusFirstStep_bulkLimitAt_of_reserved D β hβ ξ hξ cut hprofile c a η ρ₀
    ha hη B hB ⟨N,?_⟩
  intro T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax d out
  dsimp only
  intro root
  refine (hN ξ hξ T hT hsize y hy₀ hy₁ hy₂ ρ hρ hρmax Finset.univ d out root).trans ?_
  change M * (δ + ENNReal.ofReal ρ) ≤ B
  dsimp only [B]
  gcongr

/-! ## `thm:torus-first-step#bulk-limit`

Lean statement, verbatim:

```lean
theorem torusFirstStep_bulkLimit_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (w : LiquidHoneycombWeights) (c : ℝ≥0) :
    ∃ (cut : TorusFirstStepCutoff) (a ρ₀ : ℝ),
      cut.cutoff.weights = w ∧ cut.profile = firstParametersProfile ∧ 0 < a ∧ 0 < ρ₀ ∧
      (∀ (L₁ L₂ : ℕ+) (M₁ M₂ : Dimers.PlaneHoneycombMatching) (d r : ℕ)
        (site : Fin d → HexCoord) (p : Fin (r+1) → TorusFirstTreesPlanarInput)
        (fat₁ fat₂ : Fin (r+1) → Bool) (coefficient : Fin (r+1) → ℂ),
        firstSourceCombinedCumulant L₁ M₁ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
          (fun v => (p v).combined (fat₁ v)) coefficient =
        firstSourceCombinedCumulant L₂ M₂ cut.cutoff cut.profile.toFun cut.cutoff.d.1 c site
          (fun v => (p v).combined (fat₂ v)) coefficient) ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∀ ξ ∈ D.parameterRange,
        TorusFirstStepBulkLimitAt D β ξ cut c a ρ₀
```

- Coefficients and torus family (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]): `D`
  supplies the admissible coefficient families and admissible tori. The same
  `cut` and radial profile are used in the torus and planar terms.
- External inputs (the proof of Theorem 5.15 [`thm:torus-first-step`]): `hparity` and `hexistence` supply the
  quantitative reserved estimates.
- Quantifier order (the proof of Theorem 5.15 [`thm:torus-first-step`]): the cutoff, exponent and radius precede β.
  `TorusFirstStepBulkLimitAt` fixes β, the parameter, the root, and the finite
  source set before taking the limit on any sequence of admissible tori
  with scales tending to infinity. The common index places the fixed root
  at the origin of its planar coordinates, retaining its color.
- Fixed pieces (the proof of Theorem 5.15 [`thm:torus-first-step`]): their projected bare coefficients are eventually
  equal by locality. Their actual paired cumulants use the twisted-grid
  covariance and local output gauge. The finite-piece limits are uniform
  in unitary twists and source values. Lean `y 0 = 1` is source `y_1 = 1`.
- Dominated convergence (the proof of Theorem 5.15 [`thm:torus-first-step`]): the first clause of
  `TorusFirstStepBulkLimitAt` sums the absolutely convergent input expansions.
  `TorusFirstTreesAnchoredBulkLimitAt` bounds the matched weighted error and
  both absolute tails at every smaller positive spatial exponent and on the
  fixed smaller source polydisc.
- Bulk kernel identification (Theorem 5.15 [`thm:torus-first-step`]): `TorusFirstTreesPlanarKernelAgreementAt`
  restores the thin and fat grouping and identifies the limit with the field-degree
  weighted `firstSourceEffectiveKernel` on the finite source carrier.
- Auxiliary choices (the proof of Theorem 5.15 [`thm:torus-first-step`]): the displayed equality of actual planar
  connected cumulants compares two arbitrary patch scales, matchings and
  thin/fat labels, using the same full coefficients.
-/

/-! ## Statements

### `torusFirstStep_bulkFixedOutputAt_anyRoot_of_reserved`

```lean
theorem torusFirstStep_bulkFixedOutputAt_anyRoot_of_reserved
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (cut : TorusFirstStepCutoff)
    (hprofile : cut.profile = firstParametersProfile) (c a η ρ₀ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (z : HexCoord) (hreserve : TorusFirstTreesReservedAt D β ξ cut c a η ρ₀ B) :
    TorusFirstTreesBulkFixedOutputAt D β ξ cut c ρ₀ z
```

- Theorem 5.15 [`thm:torus-first-step`]: `z` is the arbitrary fixed planar root. The conclusion keeps its colour and uses a local chart at `z`.
- the proof of Theorem 5.15 [`thm:torus-first-step`]: at fixed admissible `β` and `ξ`, `hreserve` applies uniformly over quotient roots. The same cutoff and polydisc constants give the limit for each shifted chart.

### `torusFirstStep_bulkLimitAt_of_reserved`

```lean
theorem torusFirstStep_bulkLimitAt_of_reserved
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (cut : TorusFirstStepCutoff)
    (hprofile : cut.profile = firstParametersProfile) (c a η ρ₀ : ℝ)
    (ha : 0 < a) (hη : 0 < η) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    {z : HexCoord} (hreserve : TorusFirstTreesReservedAt D β ξ cut c a η ρ₀ B) :
    TorusFirstStepBulkLimitAt D β ξ cut c a ρ₀ z
```

- Theorem 5.15 [`thm:torus-first-step`]: `z` fixes the planar root. `TorusFirstStepBulkLimitAt` gives fixed-output convergence and anchored convergence at every smaller positive exponent with the same `cut` and `ρ₀`.
- the proof of Theorem 5.15 [`thm:torus-first-step`]: the reserve hypothesis supplies the two tails, and the planar agreement clause identifies the actual limit with the planar first-step kernel.
-/

end TiltedIsing.Impl.RG

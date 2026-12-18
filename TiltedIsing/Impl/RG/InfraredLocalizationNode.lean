-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationPermutation
public import TiltedIsing.Impl.RG.InfraredLocalizationAlternating
import Mathlib.Tactic

/-! # Internal infrared localization

The local expression is assembled from the existing Fourier localization
operator in `MultiscaleRecursion`, on the existing exterior algebra. The
classification uses the translation character of physical momenta and the
alternating exterior product, not any arithmetic hypothesis on Fermi points.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Assemble the existing local Fourier multipliers into the source's
canonical color/flavor monomials (§5.4.1 [`sec:infrared-scales`]). This merely realizes
the operator in the exterior algebra. The four fields use the
fixed pair order. -/
@[expose] noncomputable def infraredLocalizedInteraction
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 2 → Fin 2 → ℝ × ℝ) :
    Grassmann.Algebra 2 :=
  (∑ ω : Fin 2, rgOrderedKernelLocalizationFourier W 1
    (rgLocalQuadraticLabels ω) (q ω) • Grassmann.pair ω ω) +
  rgOrderedKernelLocalizationFourier W 3 rgLocalQuarticLabels (fun _ => (0, 0)) •
    (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)

/-- The extracted interaction has exactly the source local form, with the
actual Fourier value and derivative as coefficients (§5.4.1 [`sec:infrared-scales`]).
Derivatives act by the multipliers `q`, corresponding to `-i∇`. -/
theorem infraredLocalizedInteraction_eq
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 2 → Fin 2 → ℝ × ℝ) :
    infraredLocalizedInteraction W q =
      (∑ ω : Fin 2,
        ((rgOrderedKernelQuadraticLocalJet W ω).1 +
          ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 0 +
          ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 1) •
            Grassmann.pair ω ω) +
      rgOrderedKernelQuarticLocalValue W •
        (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1) := by
  unfold infraredLocalizedInteraction
  congr 1
  · apply Finset.sum_congr rfl
    intro ω _
    rw [infraredLocalization_quadratic_eq]
    simp only [rgOrderedKernelQuadraticLocalJet, rgOrderedKernelFermiJet]
    congr 1 <;> ring

/-- Canonical-coordinate helper for §5.4.1 [`sec:infrared-scales`].
This does not assert the raw remainder gain for noncanonical label orders;
`InfraredLocalizationOrderingDiagnostic` gives a counterexample to that claim.
The engineering classification is for balanced `2m`-field monomials;
the character clause expresses translation invariance in physical momentum
coordinates. Quartics are classified as actual exterior products, so this
also covers all label orders and all repeated-label resonances. The two
single-kernel estimates use one absolute constant, independent of later
RG-scale moment bounds. -/
theorem infraredLocalization_canonicalData :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4), InfraredBalancedLabels α →
        ∃ m : ℕ, n = 2 * m) ∧
      (∀ m l : ℕ, 1 ≤ m →
        (0 ≤ infraredEngineeringDimension m l ↔
          (m = 1 ∧ l ≤ 1) ∨ (m = 2 ∧ l = 0))) ∧
      (∀ (p : Fin 2 → ℝ × ℝ) (ρ : ℝ),
        (∀ ω ω' : Fin 2, ω ≠ ω' →
          2 * ρ < momentumTorusDistance (p ω) (p ω')) →
        ∀ (ω ω' : Fin 2) (q r : ℝ × ℝ),
          momentumNorm q ≤ ρ → momentumNorm r ≤ ρ →
          ∀ a : ℂ, a ≠ 0 →
            InfraredInvariantAmplitude (p ω - p ω' + q - r) a → ω = ω') ∧
      (∀ (a b : Fin 4), InfraredBalancedLabels ![a, b] → a.val / 2 = b.val / 2 →
        ∃ (ω : Fin 2) (c : ℂ),
          infraredLocalWord ![a, b] = c • Grassmann.pair ω ω) ∧
      (∀ α : Fin 4 → Fin 4, ∃ c : ℂ, infraredLocalWord α =
        c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4),
        ¬ Function.Injective α → infraredLocalWord α = 0) ∧
      (∀ (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
        (α : Fin (k + 1) → Fin 4) (i j : Fin (k + 1)),
        i ≠ j → α i = α j →
        rgOrderedKernelFourier W k α (fun _ => (0, 0)) = 0) ∧
      (infraredEngineeringDimension 1 2 = -1 ∧
        infraredEngineeringDimension 2 1 = -1 ∧
        ∀ m l : ℕ, 3 ≤ m → infraredEngineeringDimension m l ≤ -1) ∧
      (∀ W : RGTranslationInvariantOrderedKernel,
        (∀ q : Fin 2 → Fin 2 → ℝ × ℝ,
          infraredLocalizedInteraction W q =
            (∑ ω : Fin 2,
              ((rgOrderedKernelQuadraticLocalJet W ω).1 +
                ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 0 +
                ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 1) •
                  Grassmann.pair ω ω) +
            rgOrderedKernelQuarticLocalValue W •
              (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
        (∀ (ω : Fin 2) (q : Fin 2 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelRemainderFourier W 1 (rgLocalQuadraticLabels ω) q‖ ≤
            C * rgOrderedKernelSpatialMoment W 1 2 * s ^ 2) ∧
        (∀ (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelRemainderFourier W 3 rgLocalQuarticLabels q‖ ≤
            C * rgOrderedKernelSpatialMoment W 3 1 * s) ∧
        (∀ (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelFourier W 3 α q -
            rgOrderedKernelFourier W 3 α (fun _ => (0, 0))‖ ≤
              C * rgOrderedKernelSpatialMoment W 3 1 * s)) := by
  refine ⟨1, by norm_num, (fun _ α h => infraredBalancedLabels_even α h),
    infraredEngineeringDimension_classification,
    infraredQuadratic_sameFlavor, (fun a b hb hf =>
      infraredLocalWord_quadratic_unique a b (infraredBalancedLabels_quadratic a b hb) hf),
    infraredLocalWord_quartic_unique, ?_, infraredFermiValue_repeated,
    infraredEngineeringDimension_remainders, ?_⟩
  · intro n α h
    exact infraredLocalWord_repeated α h
  · intro W
    refine ⟨infraredLocalizedInteraction_eq W, ?_, ?_, ?_⟩
    · intro ω q s hs hq
      simpa using infraredLocalization_quadraticGain W ω q hs hq
    · intro q s hs hq
      simpa using infraredLocalization_quarticGain W q hs hq
    · intro α q s hs hq
      simpa using infraredOrderedKernel_quarticGain W α q hs hq

/-- The source local interaction, now evaluated using the projection on
all field orderings (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def infraredOrderedLocalizedInteraction
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 2 → Fin 2 → ℝ × ℝ) :
    Grassmann.Algebra 2 :=
  (∑ ω : Fin 2, infraredOrderedLocalizationFourier W 1
    (rgLocalQuadraticLabels ω) (q ω) • Grassmann.pair ω ω) +
  infraredOrderedLocalizationFourier W 3 rgLocalQuarticLabels (fun _ => (0, 0)) •
    (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)

/-- Canonical assembly of the ordered projection agrees with the source
quadratic jets and local quartic, in the existing exterior algebra. -/
theorem infraredOrderedLocalizedInteraction_eq
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 2 → Fin 2 → ℝ × ℝ) :
    infraredOrderedLocalizedInteraction W q =
      (∑ ω : Fin 2,
        ((rgOrderedKernelQuadraticLocalJet W ω).1 +
          ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 0 +
          ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 1) •
            Grassmann.pair ω ω) +
      rgOrderedKernelQuarticLocalValue W •
        (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1) := by
  have he : infraredOrderedLocalizedInteraction W q = infraredLocalizedInteraction W q := by
    simp [infraredOrderedLocalizedInteraction, infraredLocalizedInteraction,
      infraredOrderedLocalization_canonicalQuadratic, infraredOrderedLocalization_canonicalQuartic]
  rw [he, infraredLocalizedInteraction_eq]

/-- §5.4.1 [`sec:infrared-scales`]: internal kinematic and
exterior classification, with absolute single-kernel gains for every
ordering of each physical quadratic and every quartic label tuple. -/
theorem infraredLocalization :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4), InfraredBalancedLabels α →
        ∃ m : ℕ, n = 2 * m) ∧
      (∀ m l : ℕ, 1 ≤ m →
        (0 ≤ infraredEngineeringDimension m l ↔
          (m = 1 ∧ l ≤ 1) ∨ (m = 2 ∧ l = 0))) ∧
      (∀ (p : Fin 2 → ℝ × ℝ) (ρ : ℝ),
        (∀ ω ω' : Fin 2, ω ≠ ω' →
          2 * ρ < momentumTorusDistance (p ω) (p ω')) →
        ∀ (ω ω' : Fin 2) (q r : ℝ × ℝ),
          momentumNorm q ≤ ρ → momentumNorm r ≤ ρ →
          ∀ a : ℂ, a ≠ 0 →
            InfraredInvariantAmplitude (p ω - p ω' + q - r) a → ω = ω') ∧
      (∀ (a b : Fin 4), InfraredBalancedLabels ![a, b] → a.val / 2 = b.val / 2 →
        ∃ (ω : Fin 2) (c : ℂ),
          infraredLocalWord ![a, b] = c • Grassmann.pair ω ω) ∧
      (∀ α : Fin 4 → Fin 4, ∃ c : ℂ, infraredLocalWord α =
        c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4),
        ¬ Function.Injective α → infraredLocalWord α = 0) ∧
      (∀ (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
        (α : Fin (k + 1) → Fin 4) (i j : Fin (k + 1)),
        i ≠ j → α i = α j →
        rgOrderedKernelFourier W k α (fun _ => (0, 0)) = 0) ∧
      (infraredEngineeringDimension 1 2 = -1 ∧
        infraredEngineeringDimension 2 1 = -1 ∧
        ∀ m l : ℕ, 3 ≤ m → infraredEngineeringDimension m l ≤ -1) ∧
      (∀ W : RGTranslationInvariantOrderedKernel,
        (∀ q : Fin 2 → Fin 2 → ℝ × ℝ,
          infraredOrderedLocalizedInteraction W q =
            (∑ ω : Fin 2,
              ((rgOrderedKernelQuadraticLocalJet W ω).1 +
                ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 0 +
                ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 1) •
                  Grassmann.pair ω ω) +
            rgOrderedKernelQuarticLocalValue W •
              (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
        (∀ (α : Fin 2 → Fin 4), InfraredQuadraticLabels α →
          ∀ (q : Fin 2 → ℝ × ℝ) (s : ℝ), 0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖infraredOrderedRemainderFourier W 1 α q‖ ≤
            C * rgOrderedKernelSpatialMoment W 1 2 * s ^ 2) ∧
        (∀ (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖infraredOrderedRemainderFourier W 3 α q‖ ≤
            C * rgOrderedKernelSpatialMoment W 3 1 * s) ∧
        (∀ (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelFourier W 3 α q -
            rgOrderedKernelFourier W 3 α (fun _ => (0, 0))‖ ≤
              C * rgOrderedKernelSpatialMoment W 3 1 * s)) := by
  refine ⟨1, by norm_num, (fun _ α h => infraredBalancedLabels_even α h),
    infraredEngineeringDimension_classification,
    infraredQuadratic_sameFlavor, (fun a b hb hf =>
      infraredLocalWord_quadratic_unique a b (infraredBalancedLabels_quadratic a b hb) hf),
    infraredLocalWord_quartic_unique, ?_, infraredFermiValue_repeated,
    infraredEngineeringDimension_remainders, ?_⟩
  · intro n α h
    exact infraredLocalWord_repeated α h
  · intro W
    refine ⟨infraredOrderedLocalizedInteraction_eq W, ?_, ?_, ?_⟩
    · intro α hα q s hs hq
      simpa using infraredOrderedLocalization_quadraticGain W α hα q hs hq
    · intro α q s hs hq
      simpa using infraredOrderedLocalization_quarticGain W α q hs hq
    · intro α q s hs hq
      simpa using infraredOrderedKernel_quarticGain W α q hs hq

end TiltedIsing.Impl.RG

/-!
## Statement — canonical-coordinate helper (NOT the complete source node)

Lean statement, verbatim:

```lean
theorem infraredLocalization_canonicalData :
    ∃ C : ℝ, 0 < C ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4), InfraredBalancedLabels α →
        ∃ m : ℕ, n = 2 * m) ∧
      (∀ m l : ℕ, 1 ≤ m →
        (0 ≤ infraredEngineeringDimension m l ↔
          (m = 1 ∧ l ≤ 1) ∨ (m = 2 ∧ l = 0))) ∧
      (∀ (p : Fin 2 → ℝ × ℝ) (ρ : ℝ),
        (∀ ω ω' : Fin 2, ω ≠ ω' →
          2 * ρ < momentumTorusDistance (p ω) (p ω')) →
        ∀ (ω ω' : Fin 2) (q r : ℝ × ℝ),
          momentumNorm q ≤ ρ → momentumNorm r ≤ ρ →
          ∀ a : ℂ, a ≠ 0 →
            InfraredInvariantAmplitude (p ω - p ω' + q - r) a → ω = ω') ∧
      (∀ (a b : Fin 4), InfraredBalancedLabels ![a, b] → a.val / 2 = b.val / 2 →
        ∃ (ω : Fin 2) (c : ℂ),
          infraredLocalWord ![a, b] = c • Grassmann.pair ω ω) ∧
      (∀ α : Fin 4 → Fin 4, ∃ c : ℂ, infraredLocalWord α =
        c • (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
      (∀ (n : ℕ) (α : Fin n → Fin 4),
        ¬ Function.Injective α → infraredLocalWord α = 0) ∧
      (∀ (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
        (α : Fin (k + 1) → Fin 4) (i j : Fin (k + 1)),
        i ≠ j → α i = α j →
        rgOrderedKernelFourier W k α (fun _ => (0, 0)) = 0) ∧
      (infraredEngineeringDimension 1 2 = -1 ∧
        infraredEngineeringDimension 2 1 = -1 ∧
        ∀ m l : ℕ, 3 ≤ m → infraredEngineeringDimension m l ≤ -1) ∧
      (∀ W : RGTranslationInvariantOrderedKernel,
        (∀ q : Fin 2 → Fin 2 → ℝ × ℝ,
          infraredLocalizedInteraction W q =
            (∑ ω : Fin 2,
              ((rgOrderedKernelQuadraticLocalJet W ω).1 +
                ((q ω 1).1 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 0 +
                ((q ω 1).2 : ℂ) * (rgOrderedKernelQuadraticLocalJet W ω).2 1) •
                  Grassmann.pair ω ω) +
            rgOrderedKernelQuarticLocalValue W •
              (Grassmann.pair (0 : Fin 2) 0 * Grassmann.pair (1 : Fin 2) 1)) ∧
        (∀ (ω : Fin 2) (q : Fin 2 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelRemainderFourier W 1 (rgLocalQuadraticLabels ω) q‖ ≤
            C * rgOrderedKernelSpatialMoment W 1 2 * s ^ 2) ∧
        (∀ (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelRemainderFourier W 3 rgLocalQuarticLabels q‖ ≤
            C * rgOrderedKernelSpatialMoment W 3 1 * s) ∧
        (∀ (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) (s : ℝ),
          0 ≤ s → (∀ i, momentumNorm (q i) ≤ s) →
          ‖rgOrderedKernelFourier W 3 α q -
            rgOrderedKernelFourier W 3 α (fun _ => (0, 0))‖ ≤
              C * rgOrderedKernelSpatialMoment W 3 1 * s))
```

- Translation-invariant balanced effective interaction (§5.4.1 [`sec:infrared-scales`]):
  the first clause derives even field degree from `InfraredBalancedLabels`;
  `InfraredInvariantAmplitude` is translation invariance of a physical
  Fourier monomial, not an assumed momentum-conservation conclusion.
  `infraredInvariantAmplitude_conserves` derives that conclusion by testing
  translations by the two lattice basis vectors.
- Nonconstant balanced degrees `2m` (§5.4.1 [`sec:infrared-scales`]): `1 ≤ m` and the exact
  engineering-dimension classification. It retains precisely quadratic
  degrees with zero or one derivative and quartic degree with none.
- All Fermi labels and low-momentum neighborhoods (§5.4.1 [`sec:infrared-scales`]): `p`, `ρ`,
  `ω`, `ω'`, `q`, `r` range universally. `hsep` is exactly the source
  choice of neighborhoods smaller than the separation of the two points
  on the momentum torus; it assumes no arithmetic nonresonance.
- Exclusion of cross-flavor quadratics: invariance of any nonzero
  coefficient implies `ω = ω'`; balance gives opposite colors, and the
  next clause realizes their exterior word as a same-flavor pair.
- Local quartic and all possible resonances (§5.4.1 [`sec:infrared-scales`]): every ordered
  four-field word is a scalar multiple of the existing pair-ordered
  quartic; repeated labels vanish in the actual exterior algebra.
  The following clause also proves their actual zero-momentum Fourier
  coefficients vanish, including swaps moving the anchored root.
- Local part: `infraredLocalizedInteraction` assembles the
  existing multipliers on the existing Grassmann pairs, and its displayed
  equality is exactly the two flavor sums of constant/linear quadratic
  jets plus the local quartic. `rgOrderedKernelQuadraticLocalJet` stores
  the Fourier derivative itself; its identification with `deriv` is
  `rgOrderedKernelFermiJet_firstDerivative_eq_deriv`. Multiplication by `q`
  is the source's `-i∇` Fourier-multiplier convention.
- Spatial moments (§5.4.1 [`sec:infrared-scales`]): `W.moment_summable` supplies absolute
  moments; `rgOrderedKernelSpatialMoment W 1 2` and `... W 3 1` include
  the finite sum over every color/flavor label and all anchored positions.
- Quadratic bound (§5.4.1 [`sec:infrared-scales`]): the actual `rgOrderedKernelRemainderFourier`
  is bounded by `C * M₁,₂ * s²`, for every nonnegative `s` and all external
  momenta of Euclidean modulus at most `s`, in both coordinates together.
- Quartic bound (§5.4.1 [`sec:infrared-scales`]): the actual canonical remainder is bounded
  by `C * M₂,₁ * s`; the final clause gives the corresponding ordered
  coefficient estimate for every label tuple, before exterior reordering.
- Irrelevance (§5.4.1 [`sec:infrared-scales`]): the two remainders have dimension `-1` and
  every degree of at least six has dimension at most `-1`.
- Constant scope: `∃ C > 0` precedes every kernel, moment, label and scale;
  the proof takes `C = 1`. No later-scale moment estimate is assumed.
- Remaining source clause: an ordering interpretation/antisymmetric extension
  of the operator is needed before its raw R can represent subtraction
  for all ordered label tuples. This helper is not registered as the node.
- The two GMT localization inputs are replaced here by internal character,
  exterior-algebra, arithmetic and absolutely convergent Taylor proofs;
  no published localization theorem is imported as a premise.
-/

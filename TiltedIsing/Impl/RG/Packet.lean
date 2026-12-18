-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.DefsGeometry

import Mathlib.Tactic

/-!
#  RG definitions and matching completion

The declarations in this file record the queued RG targets whose carriers are already available
in `DefsAdmissible`. The matching completion is from eq. (4.1) [`eq:rg-pattern-completion`], and the absolute merged
collection sum is from eq. (4.2) [`eq:rg-absolute-insertion`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ContDiff
noncomputable section

/-- The exact disjoint-pattern matching weight and its positivity on every edge-orbit perfect
matching (Definition 4.3 [`def:rg-admissible`]). -/
theorem rgPatternCompletion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori)
    (M : RGTorusPerfectEdgeMatching T) :
    rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 =
        ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
          (IsAllowedRGFamily M.1),
          ∏ P ∈ C, D.torusCoefficient β ξ T hT P ∧
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 := by
  constructor
  · rfl
  · exact D.torusWeight_positive β hβ ξ hξ T hT M

/-!
### Statement — `eq:rg-pattern-completion`

Lean statement, verbatim:

```lean
theorem rgPatternCompletion {Ξ : Type} [TopologicalSpace Ξ]
 (D: RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
 (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T: RGTorusShape) (hT: T ∈ D.tori)
 (M: RGTorusPerfectEdgeMatching T):
 rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 =
 ∑ C ∈ (Finset.univ: Finset (Finset (RGTorusPattern T))).filter
 (IsAllowedRGFamily M.1),
 ∏ P ∈ C, D.torusCoefficient β ξ T hT P ∧
 0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1
```

- Coefficient family as in `def:rg-admissible`: `D: RGAdmissible Ξ`.
- Every stated torus sector: `T`, `hT`, and `M: RGTorusPerfectEdgeMatching T`; this subtype
 consists of perfect matchings represented as finsets of orientation-labelled edge orbits, so
 short-torus parallel edges remain distinct.
- Exact disjoint-pattern formula for `F_(β,Λ)(M)`: the first conjunct, with `IsAllowedRGFamily`
 requiring each pattern to lie in the matching and pairwise support disjointness.
- Positivity of that exact matching weight: the second conjunct.
-/

/-- The absolute overlapping-collection sum in (W). The inner family is a finite family of
connected torus patterns with pairwise disjoint triangle supports, each contained in `U`, each
meeting the witness support, and with union with `W` equal to `U`. The empty family is included
by the finite sum (Definition 4.4 [`def:rg-witness`]). -/
noncomputable def rgAbsoluteInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (W : RGMarkedWitnessBounds D)
    (β : ℝ) (_hβ : β ∈ D.betaRange) (ξ : Ξ) (_hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (_hU : IsConnectedRGPartialMatching U) : ℝ := by
  classical
  exact ∑ Q ∈ (W.marked β ξ T hT).filter (fun Q =>
      root ∈ rgTorusPatternSupport Q ∧ s ≤ rgTorusPatternSize Q ∧ Q.1 ⊆ U),
    ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily Q.1 U),
      ∏ P ∈ C, (D.torusThinEnvelope β ξ T hT P + D.torusFatEnvelope β ξ T hT P)

/-- The source sum is nonnegative whenever its pattern envelopes are nonnegative
(eq. (4.2) [`eq:rg-absolute-insertion`]). -/
theorem rgAbsoluteInsertion_nonneg {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (W : RGMarkedWitnessBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (hU : IsConnectedRGPartialMatching U) :
    0 ≤ rgAbsoluteInsertion D W β hβ ξ hξ T hT root s hs U hU := by
  classical
  unfold rgAbsoluteInsertion
  apply Finset.sum_nonneg
  intro Q hQ
  apply Finset.sum_nonneg
  intro C hC
  apply Finset.prod_nonneg
  intro P hP
  exact add_nonneg
    (D.torus_envelopes_nonneg β hβ ξ hξ T hT P).1
    (D.torus_envelopes_nonneg β hβ ξ hξ T hT P).2

/-! ### §5.3 [`sec:first-integration`] -/

/-- A chosen Gevrey-2 cutoff around the two liquid zeros, with its radius and source support
conditions. The derivative scale is `d⁻ᵐ`, as in the Gevrey bounds at §5.3 [`sec:first-integration`]. -/
structure FirstIntegrationCutoff where
  weights : LiquidHoneycombWeights
  d : {r : ℝ // 0 < r}
  chi : (ℝ × ℝ) → ℝ
  chi_smooth : ContDiff ℝ ∞ chi
  chi_range : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1
  chi_support : ∀ k, chi k ≠ 0 →
    momentumNorm (k - liquidRootPlus weights) ≤ 2 * d.1 ∨
      momentumNorm (k - liquidRootMinus weights) ≤ 2 * d.1
  chi_one : ∀ k,
    momentumNorm (k - liquidRootPlus weights) < d.1 ∨
      momentumNorm (k - liquidRootMinus weights) < d.1 → chi k = 1
  chi_gevrey_two : ∃ C : ℝ, 0 < C ∧
    ∀ m k, ‖iteratedFDeriv ℝ m chi k‖ ≤
      C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 * (d.1⁻¹) ^ m

/-- Fast multiplier `(1-χ_d)/μ` from the first integration cutoff
(§5.3 [`sec:first-integration`]). -/
noncomputable def firstIntegrationFastMultiplier (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) : ℂ :=
  ((1 - D.chi k : ℝ) : ℂ) / kasteleynSymbol D.weights k

/-- Slow multiplier `χ_d/μ` from the first integration cutoff
(§5.3 [`sec:first-integration`]). -/
noncomputable def firstIntegrationSlowMultiplier (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) : ℂ :=
  (D.chi k : ℂ) / kasteleynSymbol D.weights k

/-- Fourier kernel of the fast multiplier, using the normalized Fourier convention. -/
noncomputable def firstIntegrationFastKernel (D : FirstIntegrationCutoff)
    (x : ℤ × ℤ) : ℂ :=
  normalizedFourierInverse (firstIntegrationFastMultiplier D) x

/-- Fourier kernel of the slow multiplier, using the normalized Fourier convention. -/
noncomputable def firstIntegrationSlowKernel (D : FirstIntegrationCutoff)
    (x : ℤ × ℤ) : ℂ :=
  normalizedFourierInverse (firstIntegrationSlowMultiplier D) x

/-- The two source multipliers sum pointwise to the free multiplier `1/μ`, including at its
zeros under the totalized inverse convention (§5.3 [`sec:first-integration`]). -/
theorem firstIntegration_multipliers_sum (D : FirstIntegrationCutoff) (k : ℝ × ℝ) :
    firstIntegrationFastMultiplier D k + firstIntegrationSlowMultiplier D k =
      (kasteleynSymbol D.weights k)⁻¹ := by
  by_cases hμ : kasteleynSymbol D.weights k = 0
  · simp [firstIntegrationFastMultiplier, firstIntegrationSlowMultiplier, hμ]
  · unfold firstIntegrationFastMultiplier firstIntegrationSlowMultiplier
    field_simp [hμ]
    push_cast
    ring

private theorem firstIntegration_dominated_integrableOn (D : FirstIntegrationCutoff)
    (f : (ℝ × ℝ) → ℂ) (hf : Measurable f)
    (hbound : ∀ k, ‖f k‖ ≤ ‖(kasteleynSymbol D.weights k)⁻¹‖) :
    IntegrableOn f momentumSquare (volume.prod volume) := by
  have hrec := kasteleynReciprocal_integrableOn_momentumSquare D.weights
  apply hrec.norm.mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet]
    with k hk
  exact hbound k

private theorem firstIntegrationFastMultiplier_integrableOn (D : FirstIntegrationCutoff) :
    IntegrableOn (firstIntegrationFastMultiplier D) momentumSquare (volume.prod volume) := by
  have hchi : Continuous D.chi := D.chi_smooth.continuous
  have hmeas : Measurable (firstIntegrationFastMultiplier D) := by
    fun_prop [firstIntegrationFastMultiplier, kasteleynSymbol]
  apply firstIntegration_dominated_integrableOn D _ hmeas
  intro k
  change ‖((1 - D.chi k : ℝ) : ℂ) / kasteleynSymbol D.weights k‖ ≤ _
  rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hχ := D.chi_range k
  have hfactor : |1 - D.chi k| ≤ 1 := by
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - D.chi k)]
    linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hfactor

private theorem firstIntegrationSlowMultiplier_integrableOn (D : FirstIntegrationCutoff) :
    IntegrableOn (firstIntegrationSlowMultiplier D) momentumSquare (volume.prod volume) := by
  have hchi : Continuous D.chi := D.chi_smooth.continuous
  have hmeas : Measurable (firstIntegrationSlowMultiplier D) := by
    fun_prop [firstIntegrationSlowMultiplier, kasteleynSymbol]
  apply firstIntegration_dominated_integrableOn D _ hmeas
  intro k
  change ‖(D.chi k : ℂ) / kasteleynSymbol D.weights k‖ ≤ _
  rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hχ := D.chi_range k
  rw [abs_of_nonneg hχ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hχ.2

private def firstIntegrationFourierIntegrand (m : (ℝ × ℝ) → ℂ)
    (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  if hk : k ∈ momentumSquare then
    m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
  else 0

private theorem firstIntegrationFourierIntegrand_integrableOn
    (m : (ℝ × ℝ) → ℂ)
    (hm : IntegrableOn m momentumSquare (volume.prod volume)) (x : ℤ × ℤ) :
    IntegrableOn (fun k => m k *
      Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)))
      momentumSquare (volume.prod volume) := by
  have hphase : Measurable (fun k : ℝ × ℝ =>
      Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
    fun_prop
  have hmeas := hm.aestronglyMeasurable.mul hphase.aestronglyMeasurable
  apply hm.norm.mono' hmeas
  filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet]
    with k hk
  change ‖m k * Complex.exp
    (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ ≤ ‖m k‖
  have hphase_norm : ‖Complex.exp
      (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1 := by
    simpa using Complex.norm_exp_I_mul_ofReal (k.1 * x.1 + k.2 * x.2)
  rw [norm_mul, hphase_norm, mul_one]

private theorem firstIntegrationFourierIntegrand_integrable
    (m : (ℝ × ℝ) → ℂ)
    (hm : IntegrableOn m momentumSquare (volume.prod volume)) (x : ℤ × ℤ) :
    Integrable (firstIntegrationFourierIntegrand m x) (volume.prod volume) := by
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hprod := firstIntegrationFourierIntegrand_integrableOn m hm x
  have hglobal : Integrable (Set.indicator momentumSquare (fun k : ℝ × ℝ =>
      m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))))
      (volume.prod volume) :=
    (integrable_indicator_iff hsquare.measurableSet).2 hprod
  have heq : firstIntegrationFourierIntegrand m x = Set.indicator momentumSquare
      (fun k : ℝ × ℝ => m k *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
    funext k
    by_cases hk : k ∈ momentumSquare <;>
      simp [firstIntegrationFourierIntegrand, hk]
  rw [heq]
  exact hglobal

private theorem normalizedFourierInverse_add_of_integrable
    (f g : (ℝ × ℝ) → ℂ) (x : ℤ × ℤ)
    (hf : Integrable (firstIntegrationFourierIntegrand f x) (volume.prod volume))
    (hg : Integrable (firstIntegrationFourierIntegrand g x) (volume.prod volume)) :
    normalizedFourierInverse f x + normalizedFourierInverse g x =
      normalizedFourierInverse (fun k => f k + g k) x := by
  have hInts :
      (∫ k, firstIntegrationFourierIntegrand f x k) +
        ∫ k, firstIntegrationFourierIntegrand g x k =
      ∫ k, firstIntegrationFourierIntegrand (fun k => f k + g k) x k := by
    calc
      _ = ∫ k, firstIntegrationFourierIntegrand f x k +
          firstIntegrationFourierIntegrand g x k := (integral_add hf hg).symm
      _ = ∫ k, firstIntegrationFourierIntegrand (fun k => f k + g k) x k := by
        congr 1
        funext k
        by_cases hk : k ∈ momentumSquare
        · simp [firstIntegrationFourierIntegrand, hk, add_mul]
        · simp [firstIntegrationFourierIntegrand, hk]
  unfold normalizedFourierInverse
  rw [← smul_add]
  exact congrArg (fun z : ℂ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • z) hInts

private theorem normalizedFourierInverse_symbol_eq_freeGreenKernel
    (w : LiquidHoneycombWeights) (x : ℤ × ℤ) :
    normalizedFourierInverse (fun k => (kasteleynSymbol w k)⁻¹) x =
      freeGreenKernel w x := by
  unfold normalizedFourierInverse freeGreenKernel
  congr 2
  funext k
  by_cases hk : k ∈ momentumSquare
  · simp [firstIntegrationFourierIntegrand, freeGreenKernelIntegrand, hk,
      kasteleynReciprocal]
  · simp [firstIntegrationFourierIntegrand, freeGreenKernelIntegrand, hk]

/-- The Fourier kernels of the fast and slow multipliers add to the free covariance `G`
(§5.3 [`sec:first-integration`]). -/
theorem firstIntegration_kernel_split (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    firstIntegrationFastKernel D x + firstIntegrationSlowKernel D x =
      freeGreenKernel D.weights x := by
  rw [firstIntegrationFastKernel, firstIntegrationSlowKernel]
  rw [normalizedFourierInverse_add_of_integrable
    (firstIntegrationFastMultiplier D) (firstIntegrationSlowMultiplier D) x
    (firstIntegrationFourierIntegrand_integrable _
      (firstIntegrationFastMultiplier_integrableOn D) x)
    (firstIntegrationFourierIntegrand_integrable _
      (firstIntegrationSlowMultiplier_integrableOn D) x)]
  have hsum : (fun k => firstIntegrationFastMultiplier D k +
      firstIntegrationSlowMultiplier D k) =
      (fun k => (kasteleynSymbol D.weights k)⁻¹) := by
    funext k
    exact firstIntegration_multipliers_sum D k
  rw [hsum, normalizedFourierInverse_symbol_eq_freeGreenKernel]

/-!
### Statement — `eq:rg-absolute-insertion`

Lean definition, verbatim:

```lean
noncomputable def rgAbsoluteInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (W : RGMarkedWitnessBounds D)
    (β : ℝ) (_hβ : β ∈ D.betaRange) (ξ : Ξ) (_hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (_hs : 1 ≤ s)
    (U : Finset (RGTorusEdgeOrbit T))
    (_hU : IsConnectedRGPartialMatching U) : ℝ := by
  classical
  exact ∑ Q ∈ (W.marked β ξ T hT).filter (fun Q =>
      root ∈ rgTorusPatternSupport Q ∧ s ≤ rgTorusPatternSize Q ∧ Q.1 ⊆ U),
    ∑ C ∈ (Finset.univ : Finset (Finset (RGTorusPattern T))).filter
      (IsRGMarkedOverlapFamily Q.1 U),
      ∏ P ∈ C, (D.torusThinEnvelope β ξ T hT P + D.torusFatEnvelope β ξ T hT P)
```

- Witness family and nonnegative envelopes `q=qᵗ+qᶠ`: `W` carries the marked witness family
  from (W), and the product uses the sum of the admissible thin and fat envelopes.
- Root and threshold: `root`, `s`, and the source bound `hs : 1 ≤ s`.
- Connected partial matching `U`: `U` and its proof `_hU`.
- Witness incidence, size, and containment: the outer `filter`.
- Pairwise-disjoint collections meeting the witness, contained in `U`, and whose union with `W`
  is `U`: `IsRGMarkedOverlapFamily`.
- Empty inner collection allowed: `Finset.univ` ranges over all finite families, including
  `∅`.
- Nonnegativity: `rgAbsoluteInsertion_nonneg`, from the source nonnegative envelope fields.
-/

/-!
### Statement — §5.3 [`sec:first-integration`]

Lean declaration, verbatim:

```lean
structure FirstIntegrationCutoff where
  weights : LiquidHoneycombWeights
  d : {r : ℝ // 0 < r}
  chi : (ℝ × ℝ) → ℝ
  chi_smooth : ContDiff ℝ ∞ chi
  chi_range : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1
  chi_support : ∀ k, chi k ≠ 0 →
    momentumNorm (k - liquidRootPlus weights) ≤ 2 * d.1 ∨
      momentumNorm (k - liquidRootMinus weights) ≤ 2 * d.1
  chi_one : ∀ k,
    momentumNorm (k - liquidRootPlus weights) < d.1 ∨
      momentumNorm (k - liquidRootMinus weights) < d.1 → chi k = 1
  chi_gevrey_two : ∃ C : ℝ, 0 < C ∧
    ∀ m k, ‖iteratedFDeriv ℝ m chi k‖ ≤
      C ^ (m + 1) * (Nat.factorial m : ℝ) ^ 2 * (d.1⁻¹) ^ m
```

- Liquid symbol and its two zeros: `weights`, `kasteleynSymbol weights`, and `liquidRootPlus/Minus`.
- Positive cutoff radius `d`: the positive subtype field.
- Smooth cutoff with `0 ≤ χ_d ≤ 1`: `chi_smooth` and `chi_range`.
- Support in the radius-`2d` balls and value one in the radius-`d` balls: `chi_support` and
  `chi_one`.
- Gevrey-order-2 derivative bounds with the radius scaling: `chi_gevrey_two`.
- Fast and slow multiplier formulas: `firstIntegrationFastMultiplier` and
  `firstIntegrationSlowMultiplier`.
- Covariance split: `firstIntegration_multipliers_sum` and
  `firstIntegration_kernel_split`; the Fourier kernels are `firstIntegrationFastKernel` and
  `firstIntegrationSlowKernel`.
-/

end

end TiltedIsing.Impl.RG


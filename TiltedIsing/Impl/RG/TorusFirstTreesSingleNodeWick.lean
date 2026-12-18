-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SingleNodeWick
public import TiltedIsing.Impl.RG.TorusFirstStepTorusGram
public import TiltedIsing.Impl.RG.GramHadamardNode
public import TiltedIsing.Impl.RG.FirstNodeActual
public import TiltedIsing.Impl.RG.FirstNodeWick
public import TiltedIsing.Impl.RG.TorusFirstStepBerezinFubini
public import TiltedIsing.Impl.RG.TorusFirstTreesFastNormalizer

import Mathlib.Tactic

/-! # Single-node Wick expansion on the twisted torus

The one-node Gaussian coefficient uses the actual normalized finite shifted-character
covariance of the first-step fast multiplier. Its Wick determinant is controlled by the
twisted-grid Gram representation (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers

/-- The occurrence covariance matrix for one torus node. Rows and columns retain the source
white and black occurrences, while each entry is the actual twisted-grid fast covariance. -/
@[expose] noncomputable def torusFirstStepFastOccurrenceMatrix
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    torusFirstStepFastGridCovariance D Γ τ (white i) (black j)

/-- The one-node Gaussian coefficient for the actual torus fast covariance. The doubled-variable
Berezin functional permits singular covariance matrices, as required when the slow modes are
retained without normalization. -/
@[expose] noncomputable def torusFirstStepSingleNodeCoefficient
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (hq : 0 < q) : ℂ :=
  singleNodeConnectedExpectation
    (torusFirstStepFastOccurrenceMatrix D Γ τ black white) hq
    (Function.Embedding.refl (Fin q)) (Function.Embedding.refl (Fin q))

/-- Wick's determinant formula for an actual single torus node. It is valid for every finite
twisted quotient and does not require the covariance matrix to be invertible. -/
theorem torusSingleNodeWick
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (hq : 0 < q) :
    torusFirstStepSingleNodeCoefficient D Γ τ black white hq =
      (Matrix.of fun i j =>
        torusFirstStepFastGridCovariance D Γ τ (white j) (black i)).det := by
  simpa [torusFirstStepSingleNodeCoefficient, torusFirstStepFastOccurrenceMatrix,
    singleNodeConnectedExpectation] using
    singleNodeWick (torusFirstStepFastOccurrenceMatrix D Γ τ black white) hq
      (Function.Embedding.refl (Fin q)) (Function.Embedding.refl (Fin q))

/-- The fast partial Berezin integral of a fast pair insertion is its determinant normalizer
times the Wick determinant. This is the actual `firstStepFastBerezinPartial` map, specialized to
an empty slow block; in particular it makes no formal normalized-expectation assumption. -/
theorem torusFastPartial_pairProduct_wick
    {m q : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : Matrix.det K ≠ 0)
    (black white : Fin q ↪ Fin m) :
    berezin 0 (firstStepFastBerezinPartial m 0
      ((List.ofFn fun i => pair (black i) (white i)).prod * bilinearExp m K)) =
      Matrix.det K * (Matrix.of fun i j => K⁻¹ (white j) (black i)).det := by
  let P := (List.ofFn fun i => pair (black i) (white i)).prod
  have hfubini := firstStepFastBerezin_fubini (m := m) (k := 0)
    (P * bilinearExp m K)
  have hwick := gaussianExpectation_wick K hK black white
  calc
    berezin 0 (firstStepFastBerezinPartial m 0 (P * bilinearExp m K)) =
        berezin m (P * bilinearExp m K) := by
          simpa [P] using hfubini.symm
    _ = Matrix.det K * gaussianExpectation K hK P := berezin_rewriting K hK P
    _ = Matrix.det K * (Matrix.of fun i j => K⁻¹ (white j) (black i)).det := by
          rw [hwick]
          simp [propagator]

/-- Wick's rule for the actual zero-cutoff mode block of `rgBerezin`. The determinant hypothesis
needed by the normalized proof is derived from `torusFirstStep_actualFastGaussianNormalizer`,
which in turn uses the singular-twist theorem. -/
theorem torusFirstStepActualFastModePairWick
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {q : ℕ}
    (black white : Fin q ↪ Fin (torusFirstStepActualFastModeCount (T := T) C y)) :
    berezin 0 (firstStepFastBerezinPartial
      (torusFirstStepActualFastModeCount (T := T) C y) 0
      ((List.ofFn fun i => pair (black i) (white i)).prod *
        bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualFastGaussianMatrix (T := T) C y))) =
      Matrix.det (torusFirstStepActualFastGaussianMatrix (T := T) C y) *
        (Matrix.of fun i j =>
          (torusFirstStepActualFastGaussianMatrix (T := T) C y)⁻¹
            (white j) (black i)).det := by
  obtain ⟨Z, hZ, _, hZne, _⟩ := torusFirstStep_actualFastGaussianNormalizer
    D β hβ ξ hξ T hT C y hy hy₁ hy₂
  have hK : Matrix.det (torusFirstStepActualFastGaussianMatrix (T := T) C y) ≠ 0 := by
    intro hdet
    apply hZne
    rw [hZ, hdet]
  exact torusFastPartial_pairProduct_wick
    (torusFirstStepActualFastGaussianMatrix (T := T) C y) hK black white

/-- Uniform Gram–Hadamard bound for the actual one-node torus Wick coefficient. The constant is
the fixed-cutoff Gram constant and is independent of the finite quotient, unitary twist, node
size, and occurrence positions. -/
theorem torusSingleNodeWick_thin_bound
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ) (hq : 0 < q),
        ‖torusFirstStepSingleNodeCoefficient D Γ τ black white hq‖ ≤ C ^ q := by
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_torusGram_node D
  refine ⟨C, hC, ?_⟩
  intro Γ inst τ hτ q black white hq
  obtain ⟨A, B, hcov, hA, hB, _⟩ := hgram Γ τ hτ
  rw [torusSingleNodeWick]
  have hmatrix : (Matrix.of fun i j =>
      torusFirstStepFastGridCovariance D Γ τ (white j) (black i)) =
      Matrix.of (fun i j => ⟪A (black i), B (white j)⟫_ℂ) := by
    ext i j
    exact hcov (white j) (black i)
  have hdet := gramHadamardNode q (fun i => A (black i))
    (fun j => B (white j))
  have hnormA (i : Fin q) : ‖A (black i)‖ ≤ Real.sqrt C :=
    (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hA (black i))
  have hnormB (j : Fin q) : ‖B (white j)‖ ≤ Real.sqrt C :=
    (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hB (white j))
  have hprodA : (∏ i : Fin q, ‖A (black i)‖) ≤
      ∏ _i : Fin q, Real.sqrt C :=
    Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hnormA i)
  have hprodB : (∏ j : Fin q, ‖B (white j)‖) ≤
      ∏ _j : Fin q, Real.sqrt C :=
    Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hnormB j)
  have hprodB_nonneg : 0 ≤ ∏ j : Fin q, ‖B (white j)‖ :=
    Finset.prod_nonneg fun j _ => norm_nonneg _
  have hsqrtprod_nonneg : 0 ≤ ∏ _i : Fin q, Real.sqrt C :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  calc
    ‖(Matrix.of fun i j =>
        torusFirstStepFastGridCovariance D Γ τ (white j) (black i)).det‖ ≤
      (∏ i : Fin q, ‖A (black i)‖) * ∏ j : Fin q, ‖B (white j)‖ := by
        rw [hmatrix]
        exact hdet
    _ ≤ (∏ _i : Fin q, Real.sqrt C) * ∏ _j : Fin q, Real.sqrt C := by
      calc
        _ ≤ (∏ _i : Fin q, Real.sqrt C) * ∏ j : Fin q, ‖B (white j)‖ :=
          mul_le_mul_of_nonneg_right hprodA hprodB_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hprodB hsqrtprod_nonneg
    _ = C ^ q := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_pow, Real.mul_self_sqrt hC.le]

/-- The white-row/black-column covariance matrix used by the partial-Wick expansion of one
torus node. -/
@[expose] noncomputable def torusFirstStepFastWickMatrix
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    torusFirstStepFastGridCovariance D Γ τ (white j) (black i)

/-- Sum over the two external-leg choices at a node, retaining each balanced residual Wick
minor of the actual twisted-grid covariance. This is the torus form of the finite partial-Wick
sum used before applying the thin node envelope. -/
@[expose] noncomputable def torusFirstStepPartialWickContractionSum
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (whiteExternal blackExternal : Fin q → ℝ) : ℝ :=
  firstNodeCovarianceChoiceSum
    (torusFirstStepFastWickMatrix D Γ τ black white) whiteExternal blackExternal

/-- Every balanced residual minor in the torus partial-Wick sum is the actual one-node Gaussian
expectation of its remaining integrated occurrences. Thus the finite external-leg sum consists
of Wick contractions, not an auxiliary Gram majorant. -/
theorem torusSingleNodePartialWick_minor_eq_gaussian
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (X Y : Finset (Fin q))
    (h : Xᶜ.card = Yᶜ.card) :
    firstNodeCovarianceMinor (torusFirstStepFastWickMatrix D Γ τ black white) X Y =
      windowGaussianExpectation (torusFirstStepFastWickMatrix D Γ τ black white)
        (singleNodeIntegratedInsertion
          ((finCongr h).toEmbedding.trans (firstNodeRetainedEmbedding Y))
          (firstNodeRetainedEmbedding X)) := by
  exact firstNodeCovarianceMinor_eq_gaussian
    (torusFirstStepFastWickMatrix D Γ τ black white) X Y h

/-- The torus partial-Wick sum is controlled by the occurrence envelope with the actual
twisted-grid Gram vectors. Its two factors are the white and black external-leg costs; each
remaining determinant is bounded by the Gram norms of precisely its uncontracted occurrences. -/
theorem torusSingleNodePartialWick_le_occurrenceEnvelope
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i),
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
          firstNodeOccurrenceEnvelope whiteExternal
            (fun i => Real.sqrt C) blackExternal (fun i => Real.sqrt C) := by
  obtain ⟨C, hC, hgram⟩ := torusFirstStep_torusGram_node D
  refine ⟨C, hC, ?_⟩
  intro Γ inst τ hτ q black white whiteExternal blackExternal hwhite hblack
  obtain ⟨A, B, hcov, hA, hB, _⟩ := hgram Γ τ hτ
  have hnormA (i : Fin q) : ‖A (black i)‖ ≤ Real.sqrt C :=
    (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hA (black i))
  have hnormB (i : Fin q) : ‖B (white i)‖ ≤ Real.sqrt C :=
    (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hB (white i))
  have hbase := firstNodeCovarianceChoiceSum_le_of_gram
    (torusFirstStepFastWickMatrix D Γ τ black white)
    (fun i => A (black i)) (fun i => B (white i))
    whiteExternal blackExternal hwhite hblack (by
      intro i j
      exact hcov (white j) (black i))
  have hW : ∀ i, ‖A (black i)‖ ≤ Real.sqrt C := hnormA
  have hB' : ∀ i, ‖B (white i)‖ ≤ Real.sqrt C := hnormB
  rw [torusFirstStepPartialWickContractionSum]
  calc
    firstNodeCovarianceChoiceSum (torusFirstStepFastWickMatrix D Γ τ black white)
        whiteExternal blackExternal ≤
      firstNodeOccurrenceEnvelope whiteExternal (fun i => ‖A (black i)‖)
        blackExternal (fun i => ‖B (white i)‖) := hbase
    _ ≤ firstNodeOccurrenceEnvelope whiteExternal (fun _ => Real.sqrt C)
        blackExternal (fun _ => Real.sqrt C) := by
      simp only [firstNodeOccurrenceEnvelope, firstNodeChoiceSum_eq]
      apply mul_le_mul
      · exact Finset.prod_le_prod₀
          (fun i _ => add_nonneg (hwhite i) (norm_nonneg _))
          (fun i _ => by simpa [add_comm] using add_le_add_left (hW i) (whiteExternal i))
      · exact Finset.prod_le_prod₀
          (fun i _ => add_nonneg (hblack i) (norm_nonneg _))
          (fun i _ => by simpa [add_comm] using add_le_add_left (hB' i) (blackExternal i))
      · exact Finset.prod_nonneg fun i _ =>
          add_nonneg (hblack i) (norm_nonneg _)
      · exact Finset.prod_nonneg fun i _ =>
          add_nonneg (hwhite i) (Real.sqrt_nonneg C)

/-! ## Statements

### Twisted-grid single-node Wick identity

Lean statement (verbatim):

```lean
theorem torusSingleNodeWick
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (hq : 0 < q) :
    torusFirstStepSingleNodeCoefficient D Γ τ black white hq =
      (Matrix.of fun i j =>
        torusFirstStepFastGridCovariance D Γ τ (white j) (black i)).det
```

- Finite quotient and boundary character: `Γ` and `τ` appear in every covariance entry.
- Integrated occurrence labels: `black` and `white` index the original torus positions in each
  Wick matrix entry; repetitions are allowed, as for source-selected occurrences.
- Nonempty single node: `hq` is the exact nonempty-index condition of the one-node carrier.
- Conclusion: the actual finite-grid one-node Gaussian coefficient is the determinant of its
  white-row/black-column covariance minor, in the source's black-white pair order.
- Scope: the identity allows singular covariance and is a torus specialization of the generic
  one-node Wick rule; it does not normalize by a slow-mode determinant.

### Fast partial integral Wick identity

Lean statement (verbatim):

```lean
theorem torusFastPartial_pairProduct_wick
    {m q : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) (hK : Matrix.det K ≠ 0)
    (black white : Fin q ↪ Fin m) :
    berezin 0 (firstStepFastBerezinPartial m 0
      ((List.ofFn fun i => pair (black i) (white i)).prod * bilinearExp m K)) =
      Matrix.det K * (Matrix.of fun i j => K⁻¹ (white j) (black i)).det
```

- Fast mode block: `m` is the number of integrated black-white pairs and `K` is their actual
  quadratic matrix.
- Wick occurrences: `q`, `black`, and `white` give the injectively indexed fast pair insertions.
- Well-defined normalized Wick clause: `hK` is the fast-block determinant nonvanishing needed
  for `gaussianExpectation`; the resulting integral itself remains unnormalized.
- Conclusion: integrating with the repository's `firstStepFastBerezinPartial` yields the free
  determinant times the inverse-kernel Wick minor.
- Source: finite fast/slow Berezin Fubini in the proof of Theorem 5.15 [`thm:torus-first-step`] and black-white pair-order Wick convention.

### Actual cutoff-selected fast mode block

Lean statement (verbatim):

```lean
theorem torusFirstStepActualFastModePairWick
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {q : ℕ}
    (black white : Fin q ↪ Fin (torusFirstStepActualFastModeCount (T := T) C y)) :
    berezin 0 (firstStepFastBerezinPartial
      (torusFirstStepActualFastModeCount (T := T) C y) 0
      ((List.ofFn fun i => pair (black i) (white i)).prod *
        bilinearExp (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualFastGaussianMatrix (T := T) C y))) =
      Matrix.det (torusFirstStepActualFastGaussianMatrix (T := T) C y) *
        (Matrix.of fun i j =>
          (torusFirstStepActualFastGaussianMatrix (T := T) C y)⁻¹
            (white j) (black i)).det
```

- Admissible torus data: `D`, `β`, `hβ`, `ξ`, `hξ`, `T`, and `hT` are exactly the data that
  make the source singular-twist normalizer available.
- Boundary twist and cutoff: `C`, `y`, `hy`, `hy₁`, and `hy₂` specify the actual zero-cutoff
  character modes and their actual `rgBerezinTorusKernel` symbols.
- Fast occurrences: `black` and `white` are arbitrary injective mode-indexed pair insertions.
- Conclusion: the actual fast partial integral is its Gaussian determinant times the inverse
  diagonal-kernel Wick minor; the determinant's nonvanishing is derived, not assumed.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`], with determinant normalization §5.2 [`sec:grassmann-input`].

### Uniform thin covariance bound

Lean statement (verbatim):

```lean
theorem torusSingleNodeWick_thin_bound
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ) (hq : 0 < q),
        ‖torusFirstStepSingleNodeCoefficient D Γ τ black white hq‖ ≤ C ^ q
```

- Fixed cutoff: `D` determines the actual first-integration fast multiplier and its Gram
  representation.
- Quotient and twist: the bound is uniform in the finite quotient `Γ` and all unitary `τ`.
- Occurrences: all finite black/white occurrence lists and every positive size `q` are covered.
- Conclusion: the absolute Wick determinant is bounded by `C^q`, directly from the shifted-grid
  Gram vectors and Gram–Hadamard; no covariance inverse or determinant lower bound is used.
- Source: torus Gram and node estimates, the proof of Theorem 5.15 [`thm:torus-first-step`]; generic Wick rule,
  the proof of Theorem 5.10 [`thm:truncated_expectation_bound`].

### Residual minor with external legs

Lean statement (verbatim):

```lean
theorem torusSingleNodePartialWick_minor_eq_gaussian
    {q : ℕ} (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ)
    (black white : Fin q → ℤ × ℤ) (X Y : Finset (Fin q))
    (h : Xᶜ.card = Yᶜ.card) :
    firstNodeCovarianceMinor (torusFirstStepFastWickMatrix D Γ τ black white) X Y =
      windowGaussianExpectation (torusFirstStepFastWickMatrix D Γ τ black white)
        (singleNodeIntegratedInsertion
          ((finCongr h).toEmbedding.trans (firstNodeRetainedEmbedding Y))
          (firstNodeRetainedEmbedding X))
```

- Finite torus covariance: `D`, `Γ`, `τ`, `black`, and `white` determine the actual Wick matrix.
- External choices: `X` and `Y` mark white and black external occurrence slots; `h` is exactly
  the balance condition for the remaining integrated occurrences.
- Conclusion: each balanced residual covariance determinant is the normalized Gaussian
  Berezin expectation of its retained black-white pairs.
- Source: Step 3 of the proof of Proposition 5.12 [`st:first-node`], with the black-white pair-order convention.

### External-leg partial-Wick estimate

Lean statement (verbatim):

```lean
theorem torusSingleNodePartialWick_le_occurrenceEnvelope
    (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
        {q : ℕ} (black white : Fin q → ℤ × ℤ)
        (whiteExternal blackExternal : Fin q → ℝ)
        (hwhite : ∀ i, 0 ≤ whiteExternal i)
        (hblack : ∀ i, 0 ≤ blackExternal i),
        torusFirstStepPartialWickContractionSum D Γ τ black white
          whiteExternal blackExternal ≤
          firstNodeOccurrenceEnvelope whiteExternal
            (fun i => Real.sqrt C) blackExternal (fun i => Real.sqrt C)
```

- Fixed cutoff: `D` determines the actual first-step multiplier and the uniform Gram constant.
- Torus quantifiers: `Γ` ranges over finite lattice quotients; `τ` ranges over unitary boundary
  characters, with `hτ` supplying the Gram representation.
- Occurrences and external legs: `black`, `white`, `whiteExternal`, and `blackExternal` retain
  every occurrence and its separate nonnegative external cost.
- Conclusion: the finite sum over external subsets, with each balanced residual covariance
  minor retained, is bounded by the occurrence envelope with the same Gram cost `sqrt C`.
- Source: the one-node external-leg estimate at Step 3 of the proof of Proposition 5.12 [`st:first-node`] and its torus
  Gram input in the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

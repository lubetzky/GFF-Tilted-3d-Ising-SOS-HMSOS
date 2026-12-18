-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelCarrier
public import TiltedIsing.Impl.Ising.ContourKernelCommonRootCarrier
public import TiltedIsing.Impl.Ising.PolymerTreeBudgetProof
public import TiltedIsing.Impl.Ising.MatchingCylinderContours

import Mathlib.Tactic

/-!
# Exhaustion estimates from finite-height kernels

These are conditional transfer lemmas for the height-exhaustion argument in
the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. They isolate the two steps needed after the
finite-height switching estimate and conditional-law identification have been established.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open TiltedIsing.Impl.Tetris

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Ising.MatchingCylinder

/-- A contour whose filling contains a fixed cube and whose mass exceeds `m` pays the
corresponding exponential size factor. This is the deterministic tail step used with the
filling budget in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem contourFillingActivityTail_sum_le {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (s : Finset (Contour L height))
    (v : CubeClass L) (m : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (∑ γ ∈ s with filling γ v = true ∧ m < mass γ, activity β γ) ≤
      Real.exp (-β / 8 * (m : ℝ)) *
        ∑ γ ∈ s with filling γ v = true,
          activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ) := by
  classical
  let S := s.filter fun γ => filling γ v = true
  let T := S.filter fun γ => m < mass γ
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hterm (γ : Contour L height) (hγ : γ ∈ T) :
      activity β γ ≤ Real.exp (-β / 8 * (m : ℝ)) *
        (activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) := by
    have hlarge := (Finset.mem_filter.mp hγ).2
    have hm : (m : ℝ) ≤ (mass γ : ℝ) := by exact_mod_cast Nat.le_of_lt hlarge
    have hmass : (1 : ℝ) ≤ (mass γ : ℝ) := by exact_mod_cast mass_pos γ
    have hx : 0 ≤ β / 8 * ((mass γ : ℝ) - m) := by positivity
    have hexp : 1 ≤ Real.exp (β / 8 * ((mass γ : ℝ) - m)) :=
      Real.one_le_exp_iff.mpr hx
    have hmul : 1 ≤ Real.exp (β / 8 * ((mass γ : ℝ) - m)) * (mass γ : ℝ) :=
      by simpa using mul_le_mul hexp hmass (by norm_num) (by positivity)
    have hfactor :
        Real.exp (-β / 8 * (m : ℝ)) *
            (activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) =
          activity β γ *
            (Real.exp (β / 8 * ((mass γ : ℝ) - m)) * (mass γ : ℝ)) := by
      dsimp [activity]
      calc
        _ = (Real.exp (-β / 8 * (m : ℝ)) *
            Real.exp (-β * (mass γ : ℝ)) *
            Real.exp (β / 8 * (mass γ : ℝ))) * (mass γ : ℝ) := by ring
        _ = Real.exp (-β / 8 * (m : ℝ) +
            (-β * (mass γ : ℝ)) + β / 8 * (mass γ : ℝ)) *
            (mass γ : ℝ) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = Real.exp (-β * (mass γ : ℝ) +
            β / 8 * ((mass γ : ℝ) - m)) * (mass γ : ℝ) := by
          congr 1 <;> ring_nf
        _ = Real.exp (-β * (mass γ : ℝ)) *
            (Real.exp (β / 8 * ((mass γ : ℝ) - m)) * (mass γ : ℝ)) := by
          rw [Real.exp_add]
          ring
    calc
      activity β γ = activity β γ * 1 := by rw [mul_one]
      _ ≤ activity β γ *
          (Real.exp (β / 8 * ((mass γ : ℝ) - m)) * (mass γ : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
      _ = Real.exp (-β / 8 * (m : ℝ)) *
          (activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) :=
        hfactor.symm
  have hsum :
      (∑ γ ∈ T, activity β γ) ≤
        Real.exp (-β / 8 * (m : ℝ)) *
          ∑ γ ∈ S,
            activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ) := by
    calc
      _ ≤ ∑ γ ∈ T,
          Real.exp (-β / 8 * (m : ℝ)) *
            (activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) :=
        Finset.sum_le_sum fun γ hγ => hterm γ hγ
      _ = Real.exp (-β / 8 * (m : ℝ)) *
          ∑ γ ∈ T,
            activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ) := by
        rw [Finset.mul_sum]
      _ ≤ Real.exp (-β / 8 * (m : ℝ)) *
          ∑ γ ∈ S,
            activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by
            intro γ hγ hnot
            dsimp [activity]
            positivity)
        · exact Real.exp_nonneg _
  simpa [S, T, Finset.filter_filter] using hsum

/- Statement — `contourFillingActivityTail_sum_le`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourFillingActivityTail_sum_le {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (s : Finset (Contour L height))
    (v : CubeClass L) (m : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    (∑ γ ∈ s with filling γ v = true ∧ m < mass γ, activity β γ) ≤
      Real.exp (-β / 8 * (m : ℝ)) *
        ∑ γ ∈ s with filling γ v = true,
          activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)
```

- The fixed cube is `v`; the large-contour cutoff is `m`; the activity parameter is `β`.
- `filling γ v = true` is the event that the contour filling contains the fixed cube.
- `m < mass γ` is the large-contour condition.
- The conclusion extracts `exp(-βm/8)` from the source's weighted filling sum.
- This is the deterministic step preceding the filling-budget estimate; it introduces no
  hypothesis into a source declaration. -/

/-- Combining the deterministic tail step with a filling-budget bound gives the explicit
large-contour activity tail from the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem contourFillingActivityTail_exp_le_of_fillingBudget {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (s : Finset (Contour L height))
    (v : CubeClass L) (m : ℕ) (β B c : ℝ) (hβ : 0 ≤ β)
    (hbudget : (∑ γ ∈ s with filling γ v = true,
      activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) ≤
        B * Real.exp (-c * β)) :
    (∑ γ ∈ s with filling γ v = true ∧ m < mass γ, activity β γ) ≤
      Real.exp (-β / 8 * (m : ℝ)) * (B * Real.exp (-c * β)) := by
  exact (contourFillingActivityTail_sum_le s v m β hβ).trans
    (mul_le_mul_of_nonneg_left hbudget (Real.exp_nonneg _))

/- Statement — `contourFillingActivityTail_exp_le_of_fillingBudget`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourFillingActivityTail_exp_le_of_fillingBudget {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (s : Finset (Contour L height))
    (v : CubeClass L) (m : ℕ) (β B c : ℝ) (hβ : 0 ≤ β)
    (hbudget : (∑ γ ∈ s with filling γ v = true,
      activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) ≤
        B * Real.exp (-c * β)) :
    (∑ γ ∈ s with filling γ v = true ∧ m < mass γ, activity β γ) ≤
      Real.exp (-β / 8 * (m : ℝ)) * (B * Real.exp (-c * β))
```

- `hbudget` is the previously proved source filling budget, supplied here only to this
  distinctly named helper.
- The conclusion is the exponential activity tail after factoring out contours larger than `m`.
- The event-probability step uses contour deletion separately; this lemma is the numeric bound. -/

/-- Identify a finite-window regular conditional law from a concrete joint-law factorization.
This is the disintegration step used for the finite contour law in
the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem jointLimitConditional_ae_eq_of_compProdFactorization
    {ι κ V W : Type*} [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (A : Finset κ) (K : Kernel (ι → V) (A → W)) [IsMarkovKernel K]
    (hfactor : P.map (fun p => (p.2, A.restrict p.1)) =
      (P.map Prod.snd) ⊗ₘ K) :
    TiltedIsing.Impl.jointLimitConditional P A =ᵐ[P.map Prod.snd] K := by
  letI : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  letI : Nonempty (A → W) :=
    ⟨A.restrict (Classical.choice (inferInstance :
      Nonempty ((κ → W) × (ι → V)))).1⟩
  unfold TiltedIsing.Impl.jointLimitConditional
  exact condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.aemeasurable
    (((Finset.measurable_restrict A).comp measurable_fst).aemeasurable) hfactor

/-- Identify the full surface conditional law from the corresponding joint-law factorization.
The equality is the finite-height conditional-law identification used before applying the
mixing part of `lem:joint-limit` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem jointLimitSurfaceConditional_ae_eq_of_compProdFactorization
    {ι κ V W : Type*} [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (K : Kernel (ι → V) (κ → W)) [IsMarkovKernel K]
    (hfactor : P.map (fun p => (p.2, p.1)) = (P.map Prod.snd) ⊗ₘ K) :
    TiltedIsing.Impl.jointLimitSurfaceConditional P =ᵐ[P.map Prod.snd] K := by
  letI : Nonempty ((κ → W) × (ι → V)) := nonempty_of_isProbabilityMeasure P
  letI : Nonempty (κ → W) := ⟨(Classical.choice (inferInstance :
    Nonempty ((κ → W) × (ι → V)))).1⟩
  unfold TiltedIsing.Impl.jointLimitSurfaceConditional
  exact condDistrib_ae_eq_of_measure_eq_compProd measurable_snd.aemeasurable
    measurable_fst.aemeasurable hfactor

/- Statement — `jointLimitSurfaceConditional_ae_eq_of_compProdFactorization`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem jointLimitSurfaceConditional_ae_eq_of_compProdFactorization
    {ι κ V W : Type*} [Countable κ] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (K : Kernel (ι → V) (κ → W)) [IsMarkovKernel K]
    (hfactor : P.map (fun p => (p.2, p.1)) = (P.map Prod.snd) ⊗ₘ K) :
    TiltedIsing.Impl.jointLimitSurfaceConditional P =ᵐ[P.map Prod.snd] K
```

- `K` is the full conditional contour-reconstruction kernel on the surface configuration.
- `hfactor` identifies its joint law with the finite coupling; the conclusion identifies the
  regular conditional law almost everywhere. -/

/- Statement — `jointLimitConditional_ae_eq_of_compProdFactorization`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem jointLimitConditional_ae_eq_of_compProdFactorization
    {ι κ V W : Type*} [Countable W]
    [MeasurableSpace V] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (P : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure P]
    (A : Finset κ) (K : Kernel (ι → V) (A → W)) [IsMarkovKernel K]
    (hfactor : P.map (fun p => (p.2, A.restrict p.1)) =
      (P.map Prod.snd) ⊗ₘ K) :
    TiltedIsing.Impl.jointLimitConditional P A =ᵐ[P.map Prod.snd] K
```

- `P` is the finite coupling and `A` the observed finite surface window.
- `K` is the candidate conditional finite-window law on the full base configuration.
- `hfactor` is the joint-law factorization; the conclusion is the a.e. identification of
  the regular conditional distribution. This helper does not assume the factorization for the
  source model. -/

/-- The cutoff-independent coordinate set for a contour family: each coordinate is a finite
set of plaquettes in the fixed tilted-cylinder quotient. A finite-height contour is represented
by the quotient support it carries (§6.6.1 [`sec:ising-bubbles`]). -/
abbrev ContourFamilyCoordinate (n Θ₁ Θ₂ : ℕ+) :=
  Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂)

/-- Encode a finite-height compatible family as its indicator function on the common
cutoff-independent contour-support coordinates. -/
@[expose] noncomputable def contourFamilyBits
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    ContourFamilyCoordinate n Θ₁ Θ₂ → Bool := by
  classical
  exact fun S => decide (∃ γ ∈ F, contourPlaquetteSupport n Θ₁ Θ₂ M γ = S)

/-- Decode the finite-height contours present in a contour-support indicator. -/
@[expose] noncomputable def contourFamilyBitsDecode
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (x : ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) :
    Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter fun γ => x (contourPlaquetteSupport n Θ₁ Θ₂ M γ) = true

/-- Encoding then decoding recovers the entire finite contour family. The support map is
injective by `contourPlaquetteSupport_injective`; no contour information is lost. -/
theorem contourFamilyBitsDecode_encode
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    contourFamilyBitsDecode n Θ₁ Θ₂ M (contourFamilyBits n Θ₁ Θ₂ M F) = F := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  apply Finset.ext
  intro γ
  change (γ ∈ Finset.univ.filter
      (fun η : IsingContour n Θ₁ Θ₂ M =>
        contourFamilyBits n Θ₁ Θ₂ M F
          (contourPlaquetteSupport n Θ₁ Θ₂ M η) = true)) ↔ γ ∈ F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (decide (∃ δ ∈ F,
      contourPlaquetteSupport n Θ₁ Θ₂ M δ =
        contourPlaquetteSupport n Θ₁ Θ₂ M γ) = true) ↔ γ ∈ F
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨δ, hδ, hsupport⟩
    have hsame := contourPlaquetteSupport_injective n Θ₁ Θ₂ M hsupport
    simpa [hsame] using hδ
  · intro hγ
    exact ⟨γ, hγ, rfl⟩

/-- Reconstruct finite-cutoff spins by decoding the support indicators and adding the associated
zero-end fillings to the reference configuration. -/
@[expose] noncomputable def contourFamilyBitsReconstruct
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (reference : Cube → Bool)
    (x : ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) : Cube → Bool :=
  contourFamilyToggle n Θ₁ Θ₂ M reference
    (contourFamilyBitsDecode n Θ₁ Θ₂ M x)

/-- At finite height, encoding and reconstructing a contour family recovers the full spin
configuration, pointwise on the entire lattice at once. -/
theorem contourFamilyBitsReconstruct_encode
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (reference : Cube → Bool)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    contourFamilyBitsReconstruct n Θ₁ Θ₂ M reference
      (contourFamilyBits n Θ₁ Θ₂ M F) = contourFamilyToggle n Θ₁ Θ₂ M reference F := by
  rw [contourFamilyBitsReconstruct, contourFamilyBitsDecode_encode]

/- Statement — `contourFamilyBitsReconstruct_encode`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourFamilyBitsReconstruct_encode
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (reference : Cube → Bool)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    contourFamilyBitsReconstruct n Θ₁ Θ₂ M reference
      (contourFamilyBits n Θ₁ Θ₂ M F) = contourFamilyToggle n Θ₁ Θ₂ M reference F
```

- `reference` is the erased lower-end configuration and `F` is the finite-height contour family.
- The conclusion is equality of full configurations, hence equality at every cube simultaneously.
- The statement is the finite-cutoff reconstruction identity. The source's limiting assertion
  additionally needs almost-sure finiteness of fillings through each fixed cube, obtained from
  the filling-root tail bound; that infinite-family step is not asserted here. -/

/-- The annealed finite-height contour-family coupling on one countable, cutoff-independent
coordinate set. Its first coordinate records contour supports and its second the erased
reference configuration (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def finiteHeightAnnealedContourFamilyBitsPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)) :=
  (finiteHeightAnnealedContourFamilyPMF β n Θ₁ Θ₂ M).map fun p =>
    (contourFamilyBits n Θ₁ Θ₂ M p.2, p.1.1)

/-- The encoded annealed contour-family law is a probability mass function by push-forward. -/
theorem finiteHeightAnnealedContourFamilyBitsPMF_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsProbabilityMeasure ((finiteHeightAnnealedContourFamilyBitsPMF β n Θ₁ Θ₂ M).toMeasure) := by
  unfold finiteHeightAnnealedContourFamilyBitsPMF
  infer_instance

@[expose] def finiteHeightAnnealedContourFamilyBitsSequence
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ) (m : ℕ) :
    Measure ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)) :=
  (finiteHeightAnnealedContourFamilyBitsPMF β n Θ₁ Θ₂ (cutoff m)).toMeasure

theorem finiteHeightAnnealedContourFamilyBitsSequence_probability
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ) (m : ℕ) :
    IsProbabilityMeasure (finiteHeightAnnealedContourFamilyBitsSequence
      β n Θ₁ Θ₂ cutoff m) := by
  unfold finiteHeightAnnealedContourFamilyBitsSequence
  exact finiteHeightAnnealedContourFamilyBitsPMF_probability β n Θ₁ Θ₂ (cutoff m)

/-- The conditional finite-height contour-bit window law at a fixed erased interface.
`A` is a finite collection of contour-support coordinates. -/
@[expose] def finiteHeightInterfaceContourBitsWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) : PMF (A → Bool) :=
  (contourKernelFamilyPMF β n Θ₁ Θ₂ M I (fun _ => True)).map fun F =>
    A.restrict (contourFamilyBits n Θ₁ Θ₂ M F.1)

/-- Anneal that conditional contour-bit window law over the finite erased-interface marginal.
This retains the interface as the conditioning coordinate. -/
@[expose] def finiteHeightAnnealedInterfaceContourBitsWindowPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    PMF (ErasureInterface n Θ₁ Θ₂ M × (A → Bool)) :=
  (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).bind fun I =>
    (finiteHeightInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M I A).map fun η => (I, η)

/-- The annealed window/interface law is the image of the already defined annealed contour
family law (§6.6.1 [`sec:ising-bubbles`]). -/
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_eq_map
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A =
      (finiteHeightAnnealedContourFamilyPMF β n Θ₁ Θ₂ M).map fun p =>
        (p.1, A.restrict (contourFamilyBits n Θ₁ Θ₂ M p.2)) := by
  classical
  simp [finiteHeightAnnealedInterfaceContourBitsWindowPMF,
    finiteHeightInterfaceContourBitsWindowPMF,
    finiteHeightAnnealedContourFamilyPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Atom formula for the finite contour-family window marginal. -/
theorem finiteHeightInterfaceContourBitsWindowPMF_apply
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (η : A → Bool) :
    finiteHeightInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M I A η =
      ∑ F : ContourKernelFamily n Θ₁ Θ₂ M I (fun _ => True),
        if η = A.restrict (contourFamilyBits n Θ₁ Θ₂ M F.1) then
          contourKernelFamilyPMF β n Θ₁ Θ₂ M I (fun _ => True) F else 0 := by
  classical
  simp [finiteHeightInterfaceContourBitsWindowPMF, PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro F hF
  by_cases h : η = A.restrict (contourFamilyBits n Θ₁ Θ₂ M F.1) <;> simp [h]

private theorem pmf_bind_map_pair_compProd
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    [Finite α] [Finite β]
    (p : PMF α) (q : α → PMF β) (κ : Kernel α β) [IsSFiniteKernel κ]
    (hκ : ∀ a, κ a = (q a).toMeasure) :
    (p.bind fun a => (q a).map fun b => (a, b)).toMeasure =
      p.toMeasure ⊗ₘ κ := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype β := Fintype.ofFinite β
  apply Measure.ext_of_singleton
  intro x
  rcases x with ⟨a, b⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [show ({(a, b)} : Set (α × β)) = ({a} : Set α) ×ˢ ({b} : Set β) by
    ext z
    rcases z with ⟨a', b'⟩
    simp]
  rw [Measure.compProd_apply_prod (measurableSet_singleton a)
    (measurableSet_singleton b)]
  simp [PMF.bind_apply, PMF.map_apply, tsum_fintype,
    MeasureTheory.lintegral_singleton, PMF.toMeasure_apply_singleton, eq_comm, hκ]
  have hinner (a' : α) :
      (∑ b' : β, if a = a' ∧ b = b' then q a' b' else 0) =
        if a = a' then q a' b else 0 := by
    by_cases ha : a = a'
    · subst a'
      simp
    · simp [ha]
  simp_rw [hinner]
  simp [eq_comm]

/- Statement — `finiteHeightInterfaceContourBitsWindowPMF_apply`
(§6.6.1 [`sec:ising-bubbles`]).

Verbatim Lean statement:

```lean
theorem finiteHeightInterfaceContourBitsWindowPMF_apply
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (η : A → Bool) :
    finiteHeightInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M I A η =
      ∑ F : ContourKernelFamily n Θ₁ Θ₂ M I (fun _ => True),
        if η = A.restrict (contourFamilyBits n Θ₁ Θ₂ M F.1) then
          contourKernelFamilyPMF β n Θ₁ Θ₂ M I (fun _ => True) F else 0
```

- The interface `I`, finite window `A`, and observed bits `η` are the quantified data.
- The finite gas atom weights are summed over exactly the families producing `η`.
- This is the PMF map formula for restricting the contour-family gas to `A`. -/

/- Statement — `finiteHeightAnnealedInterfaceContourBitsWindowPMF_eq_map`
(§6.6.1 [`sec:ising-bubbles`]).

Verbatim Lean statement:

```lean
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_eq_map
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A =
      (finiteHeightAnnealedContourFamilyPMF β n Θ₁ Θ₂ M).map fun p =>
        (p.1, A.restrict (contourFamilyBits n Θ₁ Θ₂ M p.2))
```

- Erased interface: the first coordinate of the mapped annealed family law.
- Contour observation window: `A`, a finite set of cutoff-independent contour-support
  coordinates.
- Conditional law: `finiteHeightInterfaceContourBitsWindowPMF` is the finite gas at that
  interface, restricted to `A`.
- Conclusion: annealing the conditional law agrees exactly with the source's finite-height
  interface/family construction. This is the finite disintegration identity before passing to
  the limit. -/

/-- The fixed-interface contour-bit window kernel, viewed as a Markov kernel on erased
interfaces. -/
@[expose] noncomputable def finiteHeightInterfaceContourBitsWindowKernel
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    Kernel (ErasureInterface n Θ₁ Θ₂ M) (A → Bool) := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  letI : Finite (ErasureInterface n Θ₁ Θ₂ M) :=
    Finite.of_injective (fun I : ErasureInterface n Θ₁ Θ₂ M => I.1)
      (fun I J h => Subtype.ext h)
  exact Kernel.ofFunOfCountable fun I =>
    (finiteHeightInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M I A).toMeasure

instance finiteHeightInterfaceContourBitsWindowKernel_markov
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    IsMarkovKernel (finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A) := by
  constructor
  intro I
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Disintegrate the concrete annealed finite-height contour-bit law over its erased-interface
marginal. The conditional kernel is exactly the normalized finite contour gas at that interface
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_compProd
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure =
      (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure ⊗ₘ
        finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A := by
  classical
  letI : Fintype (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M).fintype
  letI : Finite (ErasureInterface n Θ₁ Θ₂ M) :=
    Finite.of_injective (fun I : ErasureInterface n Θ₁ Θ₂ M => I.1)
      (fun I J h => Subtype.ext h)
  letI : Fintype (ErasureInterface n Θ₁ Θ₂ M) := Fintype.ofFinite _
  letI : Fintype (A → Bool) := Fintype.ofFinite _
  simpa [finiteHeightAnnealedInterfaceContourBitsWindowPMF,
    finiteHeightInterfaceContourBitsWindowKernel] using
    (pmf_bind_map_pair_compProd
      (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M)
      (fun I => finiteHeightInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M I A)
      (finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A)
      (by intro I; rfl))

/-- The regular conditional law of the finite annealed window, conditioned on its erased
interface, is the normalized finite contour gas at that interface. -/
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_condDistrib
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    condDistrib Prod.snd Prod.fst
        (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure =ᵐ[
      (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure]
        finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A := by
  have hfactor := finiteHeightAnnealedInterfaceContourBitsWindowPMF_compProd
    β n Θ₁ Θ₂ M A
  have hmap :
      (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure.map
          (fun p => (p.1, p.2)) =
        ((finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure.map
          Prod.fst) ⊗ₘ
          finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A := by
    calc
      _ = (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure := by
        simp
      _ = (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure ⊗ₘ
          finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A := hfactor
      _ = ((finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure.map
            Prod.fst) ⊗ₘ finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A := by
        rw [hfactor]
        change (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure ⊗ₘ
          finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A =
          ((finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure ⊗ₘ
            finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A).fst ⊗ₘ
            finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A
        rw [Measure.fst_compProd]
  have hfst :
      (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure.fst =
        (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure := by
    rw [hfactor, Measure.fst_compProd]
  rw [← hfst]
  exact condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hmap

/- Statement — `finiteHeightAnnealedInterfaceContourBitsWindowPMF_condDistrib`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_condDistrib
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    condDistrib Prod.snd Prod.fst
        (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure =ᵐ[
      (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure]
        finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A
```

- Finite-height law and conditioning coordinates: `β n Θ₁ Θ₂ M` and erased interface.
- Observation window: `A`.
- Conditional law: `finiteHeightInterfaceContourBitsWindowKernel`.
- Conclusion: the regular conditional distribution agrees almost everywhere with the fixed-
  interface finite contour gas restricted to `A`. -/

/- Statement — `finiteHeightAnnealedInterfaceContourBitsWindowPMF_compProd`
(§6.6.1 [`sec:ising-bubbles`]).

Verbatim Lean statement:

```lean
theorem finiteHeightAnnealedInterfaceContourBitsWindowPMF_compProd
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) :
    (finiteHeightAnnealedInterfaceContourBitsWindowPMF β n Θ₁ Θ₂ M A).toMeasure =
      (finiteHeightErasureInterfacePMF β n Θ₁ Θ₂ M).toMeasure ⊗ₘ
        finiteHeightInterfaceContourBitsWindowKernel β n Θ₁ Θ₂ M A
```

- Finite cylinder parameters and inverse temperature: `β n Θ₁ Θ₂ M`.
- Observation window: the finite contour-coordinate set `A`.
- Base law: the finite erased-interface marginal.
- Conditional kernel: the normalized finite contour gas at each fixed interface, restricted to
  `A`.
- Conclusion: the annealed interface/window law factors as the base measure and this conditional
  kernel. This is the concrete finite-height disintegration used for the exhaustion limit. -/

/- Statements — `contourFamilyBits`, `contourFamilyBitsDecode`, and
`finiteHeightAnnealedContourFamilyBitsPMF` (§6.6.1 [`sec:ising-bubbles`]).

Verbatim Lean statement of the reconstruction theorem:

```lean
theorem contourFamilyBitsDecode_encode
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    contourFamilyBitsDecode n Θ₁ Θ₂ M (contourFamilyBits n Θ₁ Θ₂ M F) = F
```

Verbatim Lean statement of the annealed finite-height law:

```lean
def finiteHeightAnnealedContourFamilyBitsPMF
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    PMF ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool))
```

- The common contour coordinates are finite plaquette supports in `CylinderPlaquetteQuotient`.
- `contourFamilyBits` records which supports occur, and `contourFamilyBitsDecode_encode` proves
  exact recovery at every finite cutoff.
- `finiteHeightAnnealedContourFamilyBitsPMF` is the annealed interface/family law pushed to the
  common support coordinates and reference configuration.
- This supplies the countable coordinate carrier; the height-limit law and its tail estimates
  are still separate results. -/

private theorem contourKernelExhaustionMass_hasSum {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] : HasSum (fun a => μ.real {a}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun a => μ.toPMF.apply_ne_top a), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

private theorem contourKernelExhaustionTV_nonneg {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : 0 ≤ TiltedIsing.Impl.jointLimitTV μ ν := by
  unfold TiltedIsing.Impl.jointLimitTV
  exact tsum_nonneg fun _ => abs_nonneg _

private theorem contourKernelExhaustionTV_ofReal {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (TiltedIsing.Impl.jointLimitTV μ ν) =
      ∑' a, ‖μ.real {a} - ν.real {a}‖ₑ := by
  rw [TiltedIsing.Impl.jointLimitTV,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      (((contourKernelExhaustionMass_hasSum μ).summable.sub
        (contourKernelExhaustionMass_hasSum ν).summable).abs)]
  simp only [← Real.norm_eq_abs, ofReal_norm]

private theorem contourKernelExhaustionTV_le_two {α : Type*} [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TiltedIsing.Impl.jointLimitTV μ ν ≤ 2 := by
  have hμ := contourKernelExhaustionMass_hasSum μ
  have hν := contourKernelExhaustionMass_hasSum ν
  have hμs : Summable (fun a => μ.real {a}) := hμ.summable
  have hνs : Summable (fun a => ν.real {a}) := hν.summable
  have habs : Summable (fun a => |μ.real {a} - ν.real {a}|) :=
    (hμs.sub hνs).abs
  calc
    TiltedIsing.Impl.jointLimitTV μ ν ≤ ∑' a, (μ.real {a} + ν.real {a}) :=
      habs.tsum_le_tsum (fun a => by
        have hμa : 0 ≤ μ.real {a} := measureReal_nonneg
        have hνa : 0 ≤ ν.real {a} := measureReal_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith⟩) (hμs.add hνs)
    _ = 2 := by
      rw [hμs.tsum_add hνs, hμ.tsum_eq, hν.tsum_eq]
      norm_num

private theorem contourKernelExhaustionTV_kernel_measurable
    {α β : Type*} [Countable β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β]
    (K L : Kernel α β) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun a => TiltedIsing.Impl.jointLimitTV (K a) (L a)) := by
  have hm : Measurable (fun a =>
      ∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ) :=
    Measurable.tsum fun b =>
      ((K.measurable_coe (measurableSet_singleton b)).ennreal_toReal.sub
        (L.measurable_coe (measurableSet_singleton b)).ennreal_toReal).enorm
  have heq : (fun a => TiltedIsing.Impl.jointLimitTV (K a) (L a)) =
      (fun a => (∑' b, ‖(K a).real {b} - (L a).real {b}‖ₑ).toReal) := by
    funext a
    rw [← contourKernelExhaustionTV_ofReal, ENNReal.toReal_ofReal
      (contourKernelExhaustionTV_nonneg _ _)]
  rw [heq]
  exact hm.ennreal_toReal

/-- A finite-height factorization and a concrete window estimate imply the eventual local
conditional-TV bound. The factorization supplies the conditional-law identification, while the
finite estimate is the switching step (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_localSwitching_of_compProdFactorization
    (P : ℕ → Measure ((Cube → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m)) (A : Finset Cube)
    (K : ℕ → Kernel (Cube → Bool) (A → Bool)) (hK : ∀ m, IsMarkovKernel (K m))
    (L : Kernel (Cube → Bool) (A → Bool)) [IsMarkovKernel L]
    (δ ε : ℝ) (hε : 0 < ε)
    (hfactor : ∀ m, letI := hP m;
      (P m).map (fun p => (p.2, A.restrict p.1)) = ((P m).map Prod.snd) ⊗ₘ K m)
    (hfinite : ∀ᶠ m in atTop, letI := hP m; ∀ᵐ p ∂P m,
      TiltedIsing.Impl.jointLimitTV (K m p.2) (L p.2) ≤ δ + ε) :
    ∀ᶠ m in atTop, letI := hP m;
      (Integrable (fun p => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2) (L p.2)) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2) (L p.2) ≤ δ + ε) := by
  have hswitch : ∀ᶠ m in atTop, letI := hP m; ∀ᵐ p ∂P m,
      TiltedIsing.Impl.jointLimitTV
        (TiltedIsing.Impl.jointLimitConditional (P m) A p.2) (L p.2) ≤ δ + ε := by
    filter_upwards [hfinite] with m hm
    letI : IsProbabilityMeasure (P m) := hP m
    letI : IsMarkovKernel (K m) := hK m
    have hid := jointLimitConditional_ae_eq_of_compProdFactorization (P m) A (K m)
      (hfactor m)
    have hid' : ∀ᵐ p ∂P m,
        TiltedIsing.Impl.jointLimitConditional (P m) A p.2 = K m p.2 :=
      ae_of_ae_map measurable_snd.aemeasurable hid
    filter_upwards [hm, hid'] with p hp heq
    rw [heq]
    exact hp
  filter_upwards [hswitch] with m hm
  letI : IsProbabilityMeasure (P m) := hP m
  letI : IsFiniteMeasure (P m) := inferInstance
  have hmeas : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (L p.2)) := by
    exact (contourKernelExhaustionTV_kernel_measurable
      (TiltedIsing.Impl.jointLimitConditional (P m) A) L).comp measurable_snd
  have hint : Integrable (fun p : (Cube → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (L p.2)) (P m) := by
    apply Integrable.mono' (integrable_const (2 : ℝ)) hmeas.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (contourKernelExhaustionTV_nonneg _ _)]
    exact contourKernelExhaustionTV_le_two _ _
  refine ⟨hint, ?_⟩
  simpa using hm

/- Statement — `isingContourKernel_localSwitching_of_compProdFactorization`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_localSwitching_of_compProdFactorization
    (P : ℕ → Measure ((Cube → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m)) (A : Finset Cube)
    (K : ℕ → Kernel (Cube → Bool) (A → Bool)) (hK : ∀ m, IsMarkovKernel (K m))
    (L : Kernel (Cube → Bool) (A → Bool)) [IsMarkovKernel L]
    (δ ε : ℝ) (hε : 0 < ε)
    (hfactor : ∀ m, letI := hP m;
      (P m).map (fun p => (p.2, A.restrict p.1)) = ((P m).map Prod.snd) ⊗ₘ K m)
    (hfinite : ∀ᶠ m in atTop, letI := hP m; ∀ᵐ p ∂P m,
      TiltedIsing.Impl.jointLimitTV (K m p.2) (L p.2) ≤ δ + ε) :
    ∀ᶠ m in atTop, letI := hP m;
      (Integrable (fun p => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2) (L p.2)) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2) (L p.2) ≤ δ + ε)
```

- `hfactor` identifies the conditional contour-window law; `hfinite` is the concrete switching
  estimate comparing it with `L`.
- The conclusion gives integrability and the eventual almost-sure local-TV bound needed by the
  countable-data exhaustion. -/

/-- Data for the annealed height exhaustion of the contour-family indicator process. The
finite-volume laws are the encoded Gibbs contour families; the only probabilistic estimate
stored here is the finite-height switching bound. Its integrability consequence is proved below.
The limit theorem returns a probability law on the full countable contour-coordinate field and
convergence on every finite collection of contour and interface coordinates
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
structure ContourFamilyHeightExhaustion (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (cutoff : ℕ → ℕ) where
  cutoff_tendsto : Tendsto cutoff atTop atTop
  baseLimit : Measure (Cube → Bool)
  baseProbability : IsProbabilityMeasure baseLimit
  baseConverges : ∀ (C : Finset Cube) (η : Cube → Bool),
    Tendsto (fun m => finiteHeightAnnealedContourFamilyBitsSequence
      β n Θ₁ Θ₂ cutoff m {p | ∀ i ∈ C, p.2 i = η i}) atTop
      (𝓝 (baseLimit {φ | ∀ i ∈ C, φ i = η i}))
  B : Finset (ContourFamilyCoordinate n Θ₁ Θ₂) → ℕ → Finset Cube
  K : (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) → (r : ℕ) →
    Kernel (B A r → Bool) (A → Bool)
  markov : ∀ A r, IsMarkovKernel (K A r)
  delta : Finset (ContourFamilyCoordinate n Θ₁ Θ₂) → ℕ → ℝ
  delta_zero : ∀ A, Tendsto (delta A) atTop (𝓝 0)
  switching : ∀ (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (r : ℕ)
      (ε : ℝ), 0 < ε → ∀ᶠ m in atTop,
    letI := finiteHeightAnnealedContourFamilyBitsSequence_probability
      β n Θ₁ Θ₂ cutoff m
    ∀ᵐ p ∂finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m,
      TiltedIsing.Impl.jointLimitTV
        (TiltedIsing.Impl.jointLimitConditional
          (finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) A p.2)
        (K A r ((B A r).restrict p.2)) ≤ delta A r + ε

/-- The almost-sure switching bound gives the integrability and eventual conditional estimate
required by the concrete countable-data limit carrier. -/
theorem isingContourFamily_localSwitching_of_finiteHeightSwitching
    {ι : Type*} [Countable ι]
    (P : ℕ → Measure ((ι → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m))
    (A : Finset ι) (B : Finset Cube)
    (K : Kernel (B → Bool) (A → Bool)) [IsMarkovKernel K]
    (δ ε : ℝ) (_hε : 0 < ε)
    (switching : ∀ᶠ m in atTop,
      letI := hP m
      ∀ᵐ p ∂P m,
        TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
          (K (B.restrict p.2)) ≤ δ + ε) :
    ∀ᶠ m in atTop,
      letI := hP m
      (Integrable
          (fun p => TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K (B.restrict p.2))) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K (B.restrict p.2)) ≤ δ + ε) := by
  filter_upwards [switching] with m hm
  letI : IsProbabilityMeasure (P m) := hP m
  letI : IsFiniteMeasure (P m) := inferInstance
  let R : Kernel (Cube → Bool) (A → Bool) :=
    K.comap (B.restrict : (Cube → Bool) → (B → Bool)) (Finset.measurable_restrict B)
  have hmcomp : Measurable (fun p : (ι → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (R p.2)) := by
    exact (contourKernelExhaustionTV_kernel_measurable
      (TiltedIsing.Impl.jointLimitConditional (P m) A) R).comp measurable_snd
  have hi' : Integrable (fun p : (ι → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (R p.2)) (P m) := by
    apply Integrable.mono' (integrable_const (2 : ℝ)) hmcomp.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg
      (contourKernelExhaustionTV_nonneg _ _)]
    exact contourKernelExhaustionTV_le_two _ _
  refine ⟨hi', ?_⟩
  filter_upwards [hm] with p hp
  simpa [R, Kernel.comap_apply] using hp

/- Statement — `isingContourFamily_localSwitching_of_finiteHeightSwitching`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourFamily_localSwitching_of_finiteHeightSwitching
    {ι : Type*} [Countable ι]
    (P : ℕ → Measure ((ι → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m))
    (A : Finset ι) (B : Finset Cube)
    (K : Kernel (B → Bool) (A → Bool)) [IsMarkovKernel K]
    (δ ε : ℝ) (_hε : 0 < ε)
    (switching : ∀ᶠ m in atTop,
      letI := hP m
      ∀ᵐ p ∂P m,
        TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
          (K (B.restrict p.2)) ≤ δ + ε) :
    ∀ᶠ m in atTop,
      letI := hP m
      (Integrable
          (fun p => TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K (B.restrict p.2))) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K (B.restrict p.2)) ≤ δ + ε)
```

- `ι` is the countable contour-coordinate set; `A` is the finite set of observed contour types.
- `B` is the reference-spin window used by the restricted contour-family kernel `K`.
- `switching` is the eventual finite-height almost-sure TV estimate.
- The conclusion adds integrability, using the universal bound `jointLimitTV ≤ 2`, and retains
  the same almost-sure estimate for the joint-limit exhaustion. -/

/-- Integrating finite-height switching gives the expected-TV clause of the joint-limit
hypotheses for the concrete contour-family sequence. -/
theorem ContourFamilyHeightExhaustion.annealedApproximation
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (r : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourFamilyBitsSequence_probability
        β n Θ₁ Θ₂ cutoff m
      (∫ p, TiltedIsing.Impl.jointLimitTV
        (TiltedIsing.Impl.jointLimitConditional
          (finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) A p.2)
        (D.K A r ((D.B A r).restrict p.2))
          ∂finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) ≤
        D.delta A r + ε := by
  letI : IsMarkovKernel (D.K A r) := D.markov A r
  filter_upwards [isingContourFamily_localSwitching_of_finiteHeightSwitching
    (fun m => finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m)
    (fun m => finiteHeightAnnealedContourFamilyBitsSequence_probability
      β n Θ₁ Θ₂ cutoff m)
    A (D.B A r) (D.K A r) (D.delta A r) ε hε (D.switching A r ε hε)] with m hm
  letI : IsProbabilityMeasure
      (finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) :=
    finiteHeightAnnealedContourFamilyBitsSequence_probability β n Θ₁ Θ₂ cutoff m
  letI : IsFiniteMeasure
      (finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) := inferInstance
  rcases hm with ⟨hint, hbound⟩
  have hle := MeasureTheory.integral_mono_ae hint
    (integrable_const (D.delta A r + ε)) hbound
  simpa using hle

/- Statement — `ContourFamilyHeightExhaustion.annealedApproximation`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; Lemma 6.7 [`lem:joint-limit`]).

Verbatim Lean statement:

```lean
theorem ContourFamilyHeightExhaustion.annealedApproximation
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff)
    (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (r : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      letI := finiteHeightAnnealedContourFamilyBitsSequence_probability
        β n Θ₁ Θ₂ cutoff m
      (∫ p, TiltedIsing.Impl.jointLimitTV
        (TiltedIsing.Impl.jointLimitConditional
          (finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) A p.2)
        (D.K A r ((D.B A r).restrict p.2))
          ∂finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m) ≤
        D.delta A r + ε
```

- `D.switching` is the finite-height almost-sure TV bound; this theorem integrates it.
- The conclusion is the annealed error field required by `JointLimitHypotheses`. -/

/-- Package the concrete family exhaustion as the countable-data object used by `lem:joint-limit`.
The finite-height sequence remains visible in the `P` field and the expected-TV clause is
derived by integrating `D.switching`. -/
noncomputable def ContourFamilyHeightExhaustion.toJointLimitHypotheses
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    TiltedIsing.Impl.JointLimitHypotheses
      Cube (ContourFamilyCoordinate n Θ₁ Θ₂) Bool Bool := by
  letI : Countable (ContourFamilyCoordinate n Θ₁ Θ₂) := inferInstance
  refine {
    P := fun m => finiteHeightAnnealedContourFamilyBitsSequence β n Θ₁ Θ₂ cutoff m
    probability := ?_
    baseLimit := D.baseLimit
    baseProbability := D.baseProbability
    baseConverges := D.baseConverges
    B := D.B
    K := D.K
    markov := D.markov
    delta := D.delta
    delta_zero := D.delta_zero
    annealed := ?_ }
  · intro m
    exact finiteHeightAnnealedContourFamilyBitsSequence_probability β n Θ₁ Θ₂ cutoff m
  · intro A r ε hε
    exact D.annealedApproximation A r ε hε

/-- The height-cutoff contour-family process has a unique local probability limit. The theorem
also gives convergence of every finite joint window of contour indicators and reference spins;
the marginal on the contour field is the limiting contour-family law. -/
theorem isingContourFamily_localLimit_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ)
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    (∃! Q : Measure
        ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q ∧
        TiltedIsing.Impl.jointLimitLocally
          D.toJointLimitHypotheses.P Q) ∧
    (∀ Q : Measure
        ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q →
      TiltedIsing.Impl.jointLimitLocally D.toJointLimitHypotheses.P Q →
      ∀ (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (C : Finset Cube),
        Tendsto (fun m => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitWindowLaw
            (D.toJointLimitHypotheses.P m) A C)
          (TiltedIsing.Impl.jointLimitWindowLaw Q A C)) atTop (𝓝 0)) := by
  letI : Countable (ContourFamilyCoordinate n Θ₁ Θ₂) := inferInstance
  have h := TiltedIsing.Impl.jointLimit.{0, 0, 0, 0} D.toJointLimitHypotheses
  refine ⟨h.2.1, ?_⟩
  intro Q hprob hlocal A C
  exact ((h.2.2 Q hprob hlocal).1 A C).1

/- Statement — `isingContourFamily_localLimit_of_exhaustion`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourFamily_localLimit_of_exhaustion
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (cutoff : ℕ → ℕ)
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    (∃! Q : Measure
        ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q ∧
        TiltedIsing.Impl.jointLimitLocally
          D.toJointLimitHypotheses.P Q) ∧
    (∀ Q : Measure
        ((ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) × (Cube → Bool)),
      IsProbabilityMeasure Q →
      TiltedIsing.Impl.jointLimitLocally D.toJointLimitHypotheses.P Q →
      ∀ (A : Finset (ContourFamilyCoordinate n Θ₁ Θ₂)) (C : Finset Cube),
        Tendsto (fun m => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitWindowLaw
            (D.toJointLimitHypotheses.P m) A C)
          (TiltedIsing.Impl.jointLimitWindowLaw Q A C)) atTop (𝓝 0))
```

- Fixed `β,n,Θ₁,Θ₂`, the cutoff sequence, and exhaustion data are the binders.
- The finite-height family/base law is `D.toJointLimitHypotheses.P`.
- The first clause gives a unique probability local limit; the second gives TV convergence on
  every finite contour-coordinate window `A` jointly with every finite reference-spin window `C`.
- The marginal contour-family law is `ContourFamilyHeightExhaustion.familyLimit`; it is a
  probability measure by the following theorem.
- This result assumes `D.switching` and `D.baseConverges`; it does not itself prove the
  contour path-weight estimate or the source's filling tail bound. -/

/-- The marginal contour-family law selected by the unique local limit of the annealed
height-cutoff sequence. -/
@[expose] noncomputable def ContourFamilyHeightExhaustion.familyLimit
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    Measure (ContourFamilyCoordinate n Θ₁ Θ₂ → Bool) :=
  (Classical.choose
    ((isingContourFamily_localLimit_of_exhaustion β n Θ₁ Θ₂ cutoff D).1)).map Prod.fst

theorem ContourFamilyHeightExhaustion.familyLimit_probability
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    IsProbabilityMeasure D.familyLimit := by
  unfold ContourFamilyHeightExhaustion.familyLimit
  letI : IsProbabilityMeasure
      (Classical.choose
        ((isingContourFamily_localLimit_of_exhaustion β n Θ₁ Θ₂ cutoff D).1)) :=
    ((Classical.choose_spec
      ((isingContourFamily_localLimit_of_exhaustion β n Θ₁ Θ₂ cutoff D).1)).1).1
  infer_instance

/- Statement — `ContourFamilyHeightExhaustion.familyLimit_probability`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem ContourFamilyHeightExhaustion.familyLimit_probability
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {cutoff : ℕ → ℕ}
    (D : ContourFamilyHeightExhaustion β n Θ₁ Θ₂ cutoff) :
    IsProbabilityMeasure D.familyLimit
```

- `D.familyLimit` is the contour-coordinate marginal of the unique local joint limit.
- The conclusion is its probability normalization. -/

/-- The finite-height switching estimate supplies the integrability and eventual almost-sure
bound required in `ContourKernelHeightExhaustion.localSwitching`. `switching` is the estimate
after the finite-height conditional-law identification has replaced the abstract conditional
window by the finite contour kernel (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_localSwitching_of_finiteHeightSwitching
    (P : ℕ → Measure ((Cube → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m)) (A B : Finset Cube)
    (K : Kernel (B → Bool) (A → Bool)) [IsMarkovKernel K]
    (δ ε : ℝ) (_hε : 0 < ε)
    (switching : ∀ᶠ m in atTop,
      letI := hP m
      ∀ᵐ p ∂P m,
        TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
          (K ((B.restrict) p.2)) ≤ δ + ε) :
    ∀ᶠ m in atTop,
      letI := hP m
      (Integrable
          (fun p => TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K ((B.restrict) p.2))) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K ((B.restrict) p.2)) ≤ δ + ε) := by
  filter_upwards [switching] with m hm
  letI : IsProbabilityMeasure (P m) := hP m
  letI : IsFiniteMeasure (P m) := inferInstance
  let R : Kernel (Cube → Bool) (A → Bool) :=
    K.comap (B.restrict : (Cube → Bool) → (B → Bool)) (Finset.measurable_restrict B)
  have hmcomp : Measurable (fun p : (Cube → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (R p.2)) := by
    exact (contourKernelExhaustionTV_kernel_measurable
      (TiltedIsing.Impl.jointLimitConditional (P m) A) R).comp measurable_snd
  have hi' : Integrable (fun p : (Cube → Bool) × (Cube → Bool) =>
      TiltedIsing.Impl.jointLimitTV
        ((TiltedIsing.Impl.jointLimitConditional (P m) A) p.2) (R p.2)) (P m) := by
    apply Integrable.mono' (integrable_const (2 : ℝ)) hmcomp.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg
      (contourKernelExhaustionTV_nonneg _ _)]
    exact contourKernelExhaustionTV_le_two _ _
  refine ⟨hi', ?_⟩
  filter_upwards [hm] with p hp
  simpa [R, Kernel.comap_apply] using hp

/- Statement — `isingContourKernel_localSwitching_of_finiteHeightSwitching`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_localSwitching_of_finiteHeightSwitching
    (P : ℕ → Measure ((Cube → Bool) × (Cube → Bool)))
    (hP : ∀ m, IsProbabilityMeasure (P m)) (A B : Finset Cube)
    (K : Kernel (B → Bool) (A → Bool)) [IsMarkovKernel K]
    (δ ε : ℝ) (_hε : 0 < ε)
    (switching : ∀ᶠ m in atTop,
      letI := hP m
      ∀ᵐ p ∂P m,
        TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
          (K ((B.restrict) p.2)) ≤ δ + ε) :
    ∀ᶠ m in atTop,
      letI := hP m
      (Integrable (fun p => TiltedIsing.Impl.jointLimitTV
          (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
          (K ((B.restrict) p.2))) (P m) ∧
        ∀ᵐ p ∂P m,
          TiltedIsing.Impl.jointLimitTV
            (TiltedIsing.Impl.jointLimitConditional (P m) A p.2)
            (K ((B.restrict) p.2)) ≤ δ + ε)
```

- `P`, `hP`, `A`, `B`, and `K` are the finite-height coupling and the window kernel.
- `δ + ε` is the finite-height switching bound; `switching` includes the identified
  conditional contour law.
- The conclusion supplies both fields required by `ContourKernelHeightExhaustion.localSwitching`.
- This is a transfer lemma; it does not claim the path-weight estimate or conditional-law
  identification itself. -/

/-- Conditional-law identification transfers a finite-height covariance estimate to the
conditional covariance used by `lem:joint-limit` (Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). `hident` identifies the regular conditional spin law with the concrete finite
contour kernel almost surely; `hfinite` is the finite-height covariance estimate obtained from
the path-weight switching bound. -/
theorem isingContourKernel_jointLimitConditionalCovariance_le_of_kernelIdentification
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (n : ℕ) (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (g : G)
    (K : Kernel (Cube → Bool) (Cube → Bool)) [IsMarkovKernel K] (ε : ℝ)
    (hident : letI := D.probability n; ∀ᵐ p ∂D.P n,
      TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2 = K p.2)
    (hfinite : letI := D.probability n; ∀ᵐ p ∂D.P n,
      |TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval
        (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    letI := D.probability n
    TiltedIsing.Impl.jointLimitConditionalCovariance (D.P n) f h g ≤ ε := by
  letI : IsProbabilityMeasure (D.P n) := D.probability n
  have hcov : ∀ᵐ p ∂D.P n,
      |TiltedIsing.Impl.jointLimitCovariance
        (TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2) f.eval
        (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε := by
    filter_upwards [hident, hfinite] with p hp hc
    rw [hp]
    exact hc
  exact isingContourKernel_jointLimitConditionalCovariance_le_of_ae D n f h g ε hcov

/- Statement — `isingContourKernel_jointLimitConditionalCovariance_le_of_kernelIdentification`
(Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_jointLimitConditionalCovariance_le_of_kernelIdentification
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (n : ℕ) (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (g : G)
    (K : Kernel (Cube → Bool) (Cube → Bool)) [IsMarkovKernel K] (ε : ℝ)
    (hident : letI := D.probability n; ∀ᵐ p ∂D.P n,
      TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2 = K p.2)
    (hfinite : letI := D.probability n; ∀ᵐ p ∂D.P n,
      |TiltedIsing.Impl.jointLimitCovariance (K p.2) f.eval
        (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    letI := D.probability n
    TiltedIsing.Impl.jointLimitConditionalCovariance (D.P n) f h g ≤ ε
```

- `D`, `n`, the two bounded spin windows, translation `g`, and `ε` are the binders.
- `K` is the finite-height contour reconstruction kernel.
- `hident` is the a.e. regular-conditional-law identification.
- `hfinite` is the path-weight covariance bound for that concrete finite-height kernel.
- The conclusion is the a.e.-averaged conditional covariance required by `lem:joint-limit`.
- This helper transfers the two stated inputs; it does not prove either input. -/

/-- The finite-height path-weight covariance bound and conditional-law identification give the
conditional-mixing field of `lem:joint-limit`. The rooted reference mixing remains a separate
upstream input (Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem isingContourKernel_jointLimitConditionalMixing_of_kernelIdentification
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (K : ℕ → Kernel (Cube → Bool) (Cube → Bool))
    (hK : ∀ n, IsMarkovKernel (K n))
    (hident : ∀ n, letI := D.probability n; ∀ᵐ p ∂D.P n,
      TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2 = K n p.2)
    (hfinite : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ),
      0 < ε → ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n; ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance (K n p.2) f.eval
            (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D := by
  intro f h ε hε
  filter_upwards [hfinite f h ε hε] with g hg
  filter_upwards [hg] with n hn
  letI : IsProbabilityMeasure (D.P n) := D.probability n
  exact isingContourKernel_jointLimitConditionalCovariance_le_of_kernelIdentification
    D n f h g (K n) ε (hident n) hn

/- Statement — `isingContourKernel_jointLimitConditionalMixing_of_kernelIdentification`
(Lemma 6.7 [`lem:joint-limit`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_jointLimitConditionalMixing_of_kernelIdentification
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (K : ℕ → Kernel (Cube → Bool) (Cube → Bool))
    (hK : ∀ n, IsMarkovKernel (K n))
    (hident : ∀ n, letI := D.probability n; ∀ᵐ p ∂D.P n,
      TiltedIsing.Impl.jointLimitSurfaceConditional (D.P n) p.2 = K n p.2)
    (hfinite : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n; ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance (K n p.2) f.eval
            (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D
```

- `hident` identifies the conditional law at every finite cutoff.
- `hfinite` is the asymptotic finite-height covariance estimate supplied by the path-weight
  bound after conditioning on the interface.
- The conclusion is the conditional-mixing input; rooted-reference mixing is not part of this
  lemma and remains the sole upstream hypothesis in the final joint-mixing transfer. -/

/-- A finite-height joint-law factorization derives the conditional-law identification needed to
transfer the concrete covariance estimate into `lem:joint-limit`. -/
theorem isingContourKernel_jointLimitConditionalMixing_of_compProdFactorization
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (K : ℕ → Kernel (Cube → Bool) (Cube → Bool))
    (hK : ∀ n, IsMarkovKernel (K n))
    (hfactor : ∀ n, letI := D.probability n;
      (D.P n).map (fun p => (p.2, p.1)) = ((D.P n).map Prod.snd) ⊗ₘ K n)
    (hfinite : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ),
      0 < ε → ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n; ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance (K n p.2) f.eval
            (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D := by
  apply isingContourKernel_jointLimitConditionalMixing_of_kernelIdentification
    D K hK ?_ hfinite
  intro n
  letI : IsProbabilityMeasure (D.P n) := D.probability n
  letI : IsMarkovKernel (K n) := hK n
  have h := jointLimitSurfaceConditional_ae_eq_of_compProdFactorization
    (D.P n) (K n) (hfactor n)
  exact ae_of_ae_map measurable_snd.aemeasurable h

/- Statement — `isingContourKernel_jointLimitConditionalMixing_of_compProdFactorization`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_jointLimitConditionalMixing_of_compProdFactorization
    {G : Type*} [Group G] [MulAction G Cube]
    (D : TiltedIsing.Impl.JointLimitHypotheses Cube Cube Bool Bool)
    (K : ℕ → Kernel (Cube → Bool) (Cube → Bool))
    (hK : ∀ n, IsMarkovKernel (K n))
    (hfactor : ∀ n, letI := D.probability n;
      (D.P n).map (fun p => (p.2, p.1)) = ((D.P n).map Prod.snd) ⊗ₘ K n)
    (hfinite : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ),
      0 < ε → ∀ᶠ g : G in Filter.cofinite, ∀ᶠ n in Filter.atTop,
        letI := D.probability n; ∀ᵐ p ∂D.P n,
          |TiltedIsing.Impl.jointLimitCovariance (K n p.2) f.eval
            (h.reindex (fun i => g⁻¹ • i)).eval| ≤ ε) :
    TiltedIsing.Impl.JointLimitConditionalMixing (G := G) D
```

- `hfactor` is the finite-height joint law of reconstructed spins and their reference
  configurations, factored through the reference marginal and `K`.
- `hfinite` is the concrete conditional covariance estimate; the theorem derives the
  conditional-law identification instead of taking it as a separate input. -/

/-- Exponentially small finite-height tail probabilities imply that, almost surely, every
countably indexed local observable sees no exceptional object beyond some cutoff. This is the
countable simultaneous-finiteness step used after the contour-filling tail estimate
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem ae_forall_eventually_outside_exponential_tail
    {Ω ι : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → ℕ → Set Ω) (C c : ℝ) (hc : 0 < c)
    (hbound : ∀ i m,
      μ (E i m) ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ)))) :
    ∀ᵐ ω ∂μ, ∀ i, ∃ m, ω ∉ E i m := by
  have hexp : Tendsto (fun m : ℕ => C * Real.exp (-c * (m : ℝ))) atTop (𝓝 0) := by
    have hq : 0 ≤ Real.exp (-c) ∧ Real.exp (-c) < 1 := by
      exact ⟨le_of_lt (Real.exp_pos _), Real.exp_lt_one_iff.mpr (by linarith)⟩
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2
    have hpow : ∀ m : ℕ, Real.exp (-c * (m : ℝ)) = Real.exp (-c) ^ m := by
      intro m
      rw [show -c * (m : ℝ) = (m : ℝ) * (-c) by ring, Real.exp_nat_mul]
    have hseq : (fun m : ℕ => C * Real.exp (-c * (m : ℝ))) =
        fun m => C * Real.exp (-c) ^ m := by
      funext m
      rw [hpow]
    rw [hseq]
    simpa using tendsto_const_nhds.mul hp
  have htail : Tendsto
      (fun m : ℕ => ENNReal.ofReal (C * Real.exp (-c * (m : ℝ))))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hexp
  have hlocal : ∀ i, ∀ᵐ ω ∂μ, ∃ m, ω ∉ E i m := by
    intro i
    let S : Set Ω := ⋂ m, E i m
    have hSbound (m : ℕ) : μ S ≤
        ENNReal.ofReal (C * Real.exp (-c * (m : ℝ))) := by
      exact (measure_mono (Set.iInter_subset (fun m => E i m) m)).trans (hbound i m)
    have hSzero : μ S = 0 := by
      apply le_antisymm
      · exact le_of_tendsto_of_tendsto' tendsto_const_nhds htail hSbound
      · exact bot_le
    have hSnot : ∀ᵐ ω ∂μ, ω ∉ S :=
      (measure_eq_zero_iff_ae_notMem).mp hSzero
    filter_upwards [hSnot] with ω hω
    by_contra h
    have hall : ∀ m, ω ∈ E i m := by
      simpa only [not_exists, not_not] using h
    exact hω (Set.mem_iInter.mpr hall)
  exact ae_all_iff.mpr hlocal

/- Statement — `ae_forall_eventually_outside_exponential_tail`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem ae_forall_eventually_outside_exponential_tail
    {Ω ι : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ι → ℕ → Set Ω) (C c : ℝ) (hc : 0 < c)
    (hbound : ∀ i m,
      μ (E i m) ≤ ENNReal.ofReal (C * Real.exp (-c * (m : ℝ)))) :
    ∀ᵐ ω ∂μ, ∀ i, ∃ m, ω ∉ E i m
```

- Countable family of local events: `ι` and `E i m`.
- Probability space: `μ` with `IsProbabilityMeasure μ`.
- Exponential tail constants: `C`, `c`, and the decay hypothesis `hc`.
- Per-cutoff deletion estimate: `hbound`.
- Simultaneous conclusion: almost surely, each local event family is eventually avoided.
- The source obtains the per-cube estimate from contour deletion and the filling budget; this
  lemma only performs the countable almost-sure passage. -/

/-- Application to the concrete finite-height annealed joint carrier. The common-root
history and spins are translated together, and the finite-window conditional covariance input
is the uniform fixed-reference estimate (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem isingContourKernel_commonRootJointMixing_of_cutoffEstimate
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (H : ℕ)
    (hmean : TiltedIsing.Impl.JointLimitJointConditionalMeansMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable
      (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ H))
    (hfixed : FiniteHeightAnnealedCommonRootFixedReferenceEstimate
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β H) :
    TiltedIsing.Impl.JointLimitJointProductMixingOn
      (G := ContourKernelCommonRootGroup)
      (O := TiltedIsing.Impl.JointLimitCylinder Cube Bool)
      contourKernelCylinderObservable
      (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ H) :=
  finiteHeightAnnealedContourKernelCommonRootJointMeasure_mixing β H hmean hfixed

/- Statement — `isingContourKernel_commonRootJointMixing_of_cutoffEstimate`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem isingContourKernel_commonRootJointMixing_of_cutoffEstimate
 {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (H: ℕ)
 (hmean: JointLimitJointConditionalMeansMixingOn
 (G := ContourKernelCommonRootGroup)
 (O := JointLimitCylinder Cube Bool) contourKernelCylinderObservable
 (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ H))
 (hfixed: FiniteHeightAnnealedCommonRootFixedReferenceEstimate
 (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) β H):
 JointLimitJointProductMixingOn
 (G := ContourKernelCommonRootGroup)
 (O := JointLimitCylinder Cube Bool) contourKernelCylinderObservable
 (finiteHeightAnnealedContourKernelCommonRootJointMeasure β n Θ₁ Θ₂ H)
```

- Common-root action: the carrier is history × spins and uses one shared rerooting.
- Conditional means: `hmean` is mixing of the rooted history observables after averaging spins.
- Conditional covariance: `hfixed` is the finite-window fixed-reference estimate.
- Joint conclusion: products of bounded history and spin cylinder observables are mixing. -/

end TiltedIsing.Impl.Ising
end

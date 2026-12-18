-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
public import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedBerezin
import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedScalar
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
public import TiltedIsing.Impl.RG.Elementary

/-! # The finite-source input to the HMSOS canonical-law producer

The retained coordinates are indexed by the sampled member, torus and
twist. They are shared with the empty-source normalization. The
member and coordinate types are parameters so that the side-by-side
carriers can be instantiated when their providers land.
-/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Grassmann
open scoped FirstSourceGaussianBanach

/-- Readouts on one set of retained coordinates. Source-only quantities
are increments from zero source, including those of the ultraviolet and
terminal integrations (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalStoppedSourceReadouts where
  J : ℕ
  prefactor : ℂ
  action : Algebra 2
  polynomial : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → Algebra 2
  ultraviolet : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ
  shell : ∀ E : Finset CoefficientRgEdge, ℕ → CoefficientRgFiniteSource E → ℂ
  terminal : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ
  mixed : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → Algebra 2

/-- The sampled-member readouts used by the two canonical comparisons.
The response is read from the ultraviolet and sampled source-only
shells of the supplied member. At instantiation the three vacuum
densities are the ultraviolet, causal quadratic and sampled planar
vacuum densities, with the shell index and the within-shell order
summed as in `LastModeMatchedDispersion.f54BulkScalar`
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSharedSampledStop
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet)
    (Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*)
    (Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*) where
  betaThreshold : ℝ
  sourceRadius : Finset CoefficientRgEdge → ℝ
  sourceRadius_pos : ∀ E, 0 < sourceRadius E
  Ncan : ℝ → Finset CoefficientRgEdge → ℕ
  member : ∀ β : ℝ, betaThreshold ≤ β → β ∈ ((FH K hK).slice β).betaRange →
    ∀ ξ ∈ (FH K hK).parameterRange, ∀ w ∈ W.weights, Member β ξ w
  cutoff : ∀ {β ξ w}, Member β ξ w → AdaptedInfraredCutoffData
  dispersion : ∀ {β ξ w}, Member β ξ w → AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ
  dispersion_eq : ∀ {β ξ w} (m : Member β ξ w) (k : ℝ × ℝ),
    dispersion m (k.1, k.2) = (cutoff m).shell.D k
  vacuumUltraviolet : ∀ {β ξ w}, Member β ξ w → ℂ
  quadraticBulkDensity : ∀ {β ξ w}, Member β ξ w → ℂ
  vacuumShell : ∀ {β ξ w}, Member β ξ w → ℕ → ℂ
  response : ∀ {β ξ w}, Member β ξ w → HmsosCanonicalAnalyticBulkResponse
  sampledUltraviolet : ∀ {β ξ w}, Member β ξ w → ∀ E : Finset CoefficientRgEdge,
    CoefficientRgFiniteSource E → ℂ
  sampledShell : ∀ {β ξ w}, Member β ξ w → ∀ E : Finset CoefficientRgEdge,
    ℕ → CoefficientRgFiniteSource E → ℂ
  ultraviolet_eq : ∀ {β ξ w} (m : Member β ξ w) E, ((response m).sourceFunctional E).ultraviolet = sampledUltraviolet m E
  shell_eq : ∀ {β ξ w} (m : Member β ξ w) E, ((response m).sourceFunctional E).scaleTerm = sampledShell m E
  coordinates : ∀ β hlarge hβ ξ hξ w hw
    (T : RGTorusShape) (_hT : T ∈ ((FH K hK).slice β).tori),
    Ncan β ∅ ≤ (T.scale : ℕ) → ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
      Coordinates (member β hlarge hβ ξ hξ w hw) T y
  readouts : ∀ {β ξ w} {m : Member β ξ w} {T y}, Coordinates m T y → HmsosCanonicalStoppedSourceReadouts

namespace HmsosCanonicalSharedSampledStop

variable {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
  {Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*}
    {Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*}

/-- The vacuum-plus-quadratic scalar at the common member. -/
@[expose] noncomputable def bulkScalar
    (X : HmsosCanonicalSharedSampledStop K hK W Member Coordinates) {β ξ w} (m : Member β ξ w) : ℂ :=
  X.vacuumUltraviolet m + X.quadraticBulkDensity m + ∑' j, X.vacuumShell m j

end HmsosCanonicalSharedSampledStop

/-- The reference scale of the upper and lower bounds depends on the bulk
scalar through its real part (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalSourceNormalization_eq_of_re_eq (T : RGTorusShape)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    {Δ Δ' : ℂ} (h : Δ.re = Δ'.re) :
    hmsosCanonicalSourceNormalization T D Δ = hmsosCanonicalSourceNormalization T D Δ' := by
  simp only [hmsosCanonicalSourceNormalization, hmsosCanonicalBulkExponent, h]

set_option backward.isDefEq.respectTransparency false in
/-- Remaining physical inputs at the actual common stop (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The constants are parameters of the
bundle, so its caller chooses them before the member, torus, source
amplitude and twist. `scalarPieces` is the scale-by-scale input to the
derived stopped scalar estimate. The upper stop bound includes the
endpoint supplied by the common sampled stop. -/
structure HmsosCanonicalFiniteSourceComparisonInputs
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (T : RGTorusShape) (hT : T ∈ F.tori) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (D : InfraredShellData) (M : ℝ) (S : HmsosCanonicalStoppedSourceReadouts)
    (B : HmsosCanonicalAnalyticBulkResponse) (Ncan : Finset CoefficientRgEdge → ℕ)
    (r : Finset CoefficientRgEdge → ℝ) (d lo c Cₚ Cₕ : ℝ)
    (Cₛ Cₘ Cᵦ : Finset CoefficientRgEdge → ℝ) : Prop where
  cutoffFloor : d ≤ D.dStar.val
  stopScale : lo ≤ (T.scale : ℝ) * infraredScale D (S.J + 1) ∧
    (T.scale : ℝ) * infraredScale D (S.J + 1) ≤ 2 * lo
  prefactor : ‖S.prefactor‖ ≤ Cₚ * M
  action : GrassmannEven S.action ∧ ‖S.action‖ ≤ Cₕ
  zeroSource : rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0) =
    S.prefactor * berezin 2 (NormedSpace.exp S.action)
  retainedIdentity : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
      berezin 2 (S.polynomial E A) =
        rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) ∧
      S.polynomial E A =
        (S.prefactor * Complex.exp (S.ultraviolet E A +
          (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
          NormedSpace.exp (S.action + S.mixed E A)
  scalarPieces : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
      let Bₑ := B.sourceFunctional E
      ‖A‖ ≤ Bₑ.smallerRadius ∧ Bₑ.tailConstant ≤ Cₛ E ∧
      ‖S.ultraviolet E A - Bₑ.ultraviolet A‖ ≤ Cₛ E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
      ‖S.terminal E A‖ ≤ Cₛ E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) ∧
      (∀ j < S.J, ‖S.shell E j A - Bₑ.scaleTerm j A‖ ≤
        Cₛ E * dyadicSourceTerm (1 / 2) c ((T.scale : ℝ) * D.dStar.val) j)
  mixed : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
      ‖S.mixed E A‖ ≤ Cₘ E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  bulkBound : ∀ E, ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
    ‖(B.sourceFunctional E).limit A‖ ≤ Cᵦ E

/-- The unnormalized comparison at the specified sampled family. Both
the positive empty-source bounds and the numerator use the same
dispersion and vacuum-plus-quadratic scalar. eq. (5.45) [`eq:uniform-twist-factorization`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]. -/
@[expose] def HmsosCanonicalSampledTwistedComparison
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*}
    {Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*}
    (X : HmsosCanonicalSharedSampledStop K hK W Member Coordinates) : Prop :=
  ∃ (c₀ C₀ : ℝ) (C : Finset CoefficientRgEdge → ℝ),
    0 < c₀ ∧ 0 < C₀ ∧ (∀ E, 0 < C E) ∧
    ∀ β hlarge hβ ξ hξ w hw,
      let F := (FH K hK).slice β
      let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
      let m := X.member β hlarge hβ ξ hξ w hw
      let normalization (T : RGTorusShape) :=
        hmsosCanonicalSourceNormalization T (X.dispersion m) (X.bulkScalar m)
      (∀ T (hT : T ∈ F.tori), X.Ncan β ∅ ≤ (T.scale : ℕ) →
        let Z := ∑' M : RGTorusPerfectEdgeMatching T,
          interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
        c₀ * normalization T ≤ Z ∧ Z ≤ C₀ * normalization T) ∧
      ∀ (E : Finset CoefficientRgEdge) T (hT : T ∈ F.tori),
        max (X.Ncan β ∅) (X.Ncan β E) ≤ (T.scale : ℕ) →
        ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ X.sourceRadius E →
        ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
          ‖rgBerezin F β hβ ξ hξ' T hT w y hy (torusFirstStepProjectSources T E A) -
            Complex.exp (((X.response m).sourceFunctional E).limit A) *
              rgBerezin F β hβ ξ hξ' T hT w y hy (fun _ => 0)‖ ≤
            C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * normalization T

set_option backward.isDefEq.respectTransparency false in
/-- Conditional finite-source producer at the shared stop. The winding
sum, the analytic bulk tail and the four-variable Berezin estimate give
the rate for every twist using the common normalizing scale. -/
theorem hmsosCanonicalSampledTwistedComparison_of_stoppedInputs
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {Member : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → Type*}
    {Coordinates : ∀ {β ξ w}, Member β ξ w → RGTorusShape → (Fin 3 → ℂ) → Type*}
    (X : HmsosCanonicalSharedSampledStop K hK W Member Coordinates)
    {c₀ C₀ d lo c Cₚ Cₕ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hd : 0 < d) (hlo : 0 < lo) (hc : 0 < c) (hCₚ : 0 < Cₚ)
    (Cₛ Cₘ Cᵦ : Finset CoefficientRgEdge → ℝ)
    (hCₛ : ∀ E, 0 ≤ Cₛ E) (hCₘ : ∀ E, 0 ≤ Cₘ E)
    (normalization : ∀ β hlarge hβ ξ hξ w hw T
        (hT : T ∈ ((FH K hK).slice β).tori), X.Ncan β ∅ ≤ (T.scale : ℕ) →
      let m := X.member β hlarge hβ ξ hξ w hw
      let M := hmsosCanonicalSourceNormalization T (X.dispersion m) (X.bulkScalar m)
      let Z := ∑' P : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w P
      c₀ * M ≤ Z ∧ Z ≤ C₀ * M)
    (inputs : ∀ β hlarge hβ ξ hξ w hw T (hT : T ∈ ((FH K hK).slice β).tori)
        (hN : X.Ncan β ∅ ≤ (T.scale : ℕ)) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (hyunit : ∀ i, ‖y i‖ = 1),
      let F := (FH K hK).slice β
      let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
      let m := X.member β hlarge hβ ξ hξ w hw
      let s := X.coordinates β hlarge hβ ξ hξ w hw T hT hN y hy hyunit
      let M := hmsosCanonicalSourceNormalization T (X.dispersion m) (X.bulkScalar m)
      HmsosCanonicalFiniteSourceComparisonInputs F hβ hξ' w T hT y hy
        (X.cutoff m).shell M (X.readouts s) (X.response m) (X.Ncan β) X.sourceRadius
        d lo c Cₚ Cₕ Cₛ Cₘ Cᵦ) :
    HmsosCanonicalSampledTwistedComparison X := by
  obtain ⟨L, hL, hscalar⟩ := hmsosStoppedScalar_sub_le_of_shells d (4 * lo) c hd (by positivity) hc
  let V (E : Finset CoefficientRgEdge) := Cₛ E * L
  let C (E : Finset CoefficientRgEdge) :=
    1 + Cₚ * (Real.exp (Cᵦ E + Cₕ + V E + Cₘ E) *
      ‖(berezin 2).toContinuousLinearMap‖ * (V E + Cₘ E))
  have hV (E : Finset CoefficientRgEdge) : 0 ≤ V E := mul_nonneg (hCₛ E) hL.le
  refine ⟨c₀, C₀, C, hc₀, hC₀, fun E => ?_, ?_⟩
  · dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hCₚ.le (mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (add_nonneg (hV E) (hCₘ E))))
  intro β hlarge hβ ξ hξ w hw
  refine ⟨normalization β hlarge hβ ξ hξ w hw, ?_⟩
  intro E T hT hN A hA y hy hyunit
  let m := X.member β hlarge hβ ξ hξ w hw
  let M := hmsosCanonicalSourceNormalization T (X.dispersion m) (X.bulkScalar m)
  let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  let S := X.readouts (X.coordinates β hlarge hβ ξ hξ w hw T hT
    ((le_max_left _ _).trans hN) y hy hyunit)
  let B := X.response m
  let Bₑ := B.sourceFunctional E
  have h := inputs β hlarge hβ ξ hξ w hw T hT ((le_max_left _ _).trans hN) y hy hyunit
  have hT₁ : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hT₀ : 0 < (T.scale : ℝ) := zero_lt_one.trans_le hT₁
  have hx : 0 ≤ x := Real.rpow_nonneg hT₀.le _
  have hx₁ : x ≤ 1 := by
    dsimp only [x]
    exact (Real.rpow_le_rpow_of_exponent_le hT₁ (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq
      (Real.rpow_zero _)
  obtain ⟨hr, htail, hU, hlast, hshell⟩ := h.scalarPieces E hN A hA
  have hstop := h.stopScale.2
  rw [infraredScale_succ] at hstop
  have hstop' : (T.scale : ℝ) * infraredScale (X.cutoff m).shell S.J ≤ 4 * lo := by
    linarith
  let Fₑ := S.ultraviolet E A + (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A
  have hε : ‖Fₑ - Bₑ.limit A‖ ≤ V E * x :=
    hscalar (X.cutoff m).shell (T.scale : ℝ) S.J h.cutoffFloor hT₀ hstop' Bₑ A hr
      (S.ultraviolet E A) (S.terminal E A) (fun j => S.shell E j A) (Cₛ E) (hCₛ E)
      htail hU hlast hshell
  obtain ⟨hread, hpoly⟩ := h.retainedIdentity E hN A hA
  rw [← hread, hpoly, map_smul, smul_eq_mul, h.zeroSource]
  change ‖S.prefactor * Complex.exp Fₑ * berezin 2 (NormedSpace.exp (S.action + S.mixed E A)) -
    Complex.exp (Bₑ.limit A) * (S.prefactor * berezin 2 (NormedSpace.exp S.action))‖ ≤ C E * x * M
  have heq : Fₑ = Bₑ.limit A + (Fₑ - Bₑ.limit A) := by ring
  rw [heq]
  let q := Real.exp (Cᵦ E + Cₕ + V E + Cₘ E) * ‖(berezin 2).toContinuousLinearMap‖ *
    (V E + Cₘ E)
  have hq : 0 ≤ q :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (add_nonneg (hV E) (hCₘ E))
  have hM : 0 ≤ M := (Real.exp_pos _).le
  calc
    _ ≤ ‖S.prefactor‖ * q * x :=
      hmsosStoppedBerezin_sub_le_of_remainders _ _ _ _ _ h.action.1 hx hx₁ h.action.2
        (h.bulkBound E A hA) (hV E) hε (hCₘ E) (h.mixed E hN A hA)
    _ ≤ (Cₚ * M) * q * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.prefactor hq) hx
    _ = (Cₚ * q) * x * M := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C, q]; linarith) hx) hM

end TiltedIsing.Impl.Transfer

end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessTailCanonical
public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezin
public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezinLog
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import Mathlib.Tactic

/-! # The first integration of a witness insertion: the exact part

`prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]), exact part: "At fixed matched parameters, the moving first integration of `lem:moving-first-integration` with the witness insertion gives
`e^{C_N^θ+U_N^θ}(1+tQ_{x,s})`, where the exponential is the zero-source output."

Objects (all at the actual torus carrier, with the first-step conventions):

* `witnessZeroSourceOutput`: the zero-source first-step output, the Gaussian-convolution partial
  `G(Y₀)` of `Y₀ = lift(Fourier(e^{U₀}))` with the actual fast covariance; this is the `Y` of
  `TorusFirstStepFiniteConclusion` at zero source, where `G(Y₀) = e^{C₀ + S V}`;
* `witnessFirstIntegratedInsertion`: the Gaussian-convolution partial `G(Y_B)` of
  `Y_B = lift(Fourier(B_{x,s} e^{U₀}))`, with `B_{x,s}` the merged witness polynomial
  `overlappingWitnessInsertionPolynomialEnv` of `witnessInsertionBerezin`;
* `witnessFirstIntegrationQ`: `Q_{x,s} = G(Y₀)⁻¹ G(Y_B)` (`Ring.inverse`), determined by the
  zero-source output alone, with no choice of the exponent `C₀ + S V`.

Proved here:

* `witnessExponent_exp_split`: `e^{V₀} = e^{U₀} e^{K}` (free quadratic part split off; the argument
  of `torusFirstStep_rgBerezin_actual_freeInteraction_factorization`, at zero edge source);
* `witnessInsertionBerezin_eq_firstIntegration`: at every unit twist, singular ones included,
  `[t]𝔷_N^θ[t] = J⁻¹ 𝒩 ∫ dψ_slow G(Y_B) e^{(ψ, K_slow ψ)}`, the exact first integration of the
  witness insertion (the same Fourier change, Gaussian factorization and fast restriction as the
  zero-source chain `torusFirstStep_singularTwist_iteratedBerezin`,
  `torusFirstStep_normalizedFast_restrict`, `firstStepGaussianConvolutionPartial_mul_slow`);
* `witnessFirstIntegration_output`: if the zero-source output is a unit (in particular if it equals
  `e^{C₀ + S V}`, `witnessFirstIntegration_output_of_exp`), then for every `t ∈ ℂ` the first
  integration of `(1 + t B_{x,s}) e^{U₀}` is `G(Y₀)(1 + t Q_{x,s})`. Since only the coefficient of `t`
  is used, this is the source's computation modulo `t²` (§5.6 [`sec:interacting-witnesses`]), here exact in `t`.

NOT proved here: the bound `eq:witness-insertion-smallness` (Proposition 5.46 [`prop:witness-first-integration`]). See
`WitnessFirstIntegrationNorm.lean` for the norm and the statement.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- The free quadratic factor splits off the zero-edge-source exponent of `witnessInsertionBerezin`:
`e^{V₀} = e^{U₀} e^{(ψ, Kψ)}` with `U₀ = torusFirstStepRGInsertion … 0`. -/
theorem witnessExponent_exp_split {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    IsNilpotent.exp
        (rgBerezinFreeSource T w y (fun _ => 0) +
          rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0)) =
      IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (fun _ => 0)) *
        bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel w y) := by
  let A : RGTorusEdgeOrbit T → ℂ := fun _ => 0
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let K : Matrix (Fin n) (Fin n) ℂ := rgBerezinTorusKernel (T := T) w y
  let B := bilinearForm n K
  let V := rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A
  let U := torusFirstStepRGInsertion D β ξ T hT w y A
  have hB : rgBerezinFreeSource T w y (fun _ => 0) = B := by
    change rgBerezinFreeSource T w y (fun _ => 0) = bilinearForm n (rgBerezinTorusKernel w y)
    exact rgBerezinFreeSource_eq_bilinearForm w y
  have hsplit : V = B + U := by
    dsimp [V, U, B, torusFirstStepRGInsertion]
    rw [hB]
    abel
  have hV := rgBerezinExponent_even_scalar D β ξ T hT w y A
  have hU : GrassmannEven U ∧ grassmannScalarPart n U = 0 := by
    rcases hV with ⟨hVE, hVS⟩
    have hbase := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
    have hUE : GrassmannEven U := by
      intro s hs
      have hsum :
          ((monomialBasis n).repr (rgBerezinFreeSource T w y A)) s +
            ((monomialBasis n).repr (rgBerezinPatternPotential D β ξ T hT w y A)) s = 0 := by
        simpa only [map_add, Finsupp.add_apply] using hVE s hs
      dsimp [U, torusFirstStepRGInsertion]
      simp only [map_sub, Finsupp.sub_apply]
      simp only [map_add, Finsupp.add_apply]
      rw [hsum, hbase.1 s hs]
      simp
    have hUS : grassmannScalarPart n U = 0 := by
      dsimp [U, torusFirstStepRGInsertion]
      rw [map_sub, hVS, hbase.2]
      simp
    exact ⟨hUE, hUS⟩
  have hBEven : GrassmannEven B := by
    rw [← hB]
    exact (rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)).1
  have hBScalar : grassmannScalarPart n B = 0 := by
    rw [← hB]
    exact (rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)).2
  have hexp := grassmannExp_add_of_commute B U hBEven hBScalar hU.1 hU.2
    (bilinearForm_commute_with_even K U hU.1)
  have hfree : grassmannExp B hBEven hBScalar = bilinearExp n K := by
    rw [grassmannExp_eq_nilpotent_exp]
    rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
    unfold bilinearExp finiteExp
    apply Finset.sum_congr rfl
    intro k hk
    symm
    calc
      ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
          ((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm n K ^ k := by
            congr 1
      _ = _ := by rw [← Rat.cast_inv]; exact grassmann_rat_smul _ _
  change IsNilpotent.exp V = IsNilpotent.exp U * bilinearExp n K
  calc
    IsNilpotent.exp V = grassmannExp (B + U)
        (GrassmannEven.add hBEven hU.1)
        (grassmannScalarPart_add_eq_zero hBScalar hU.2) := by
          rw [hsplit, grassmannExp_eq_nilpotent_exp]
    _ = grassmannExp B hBEven hBScalar * grassmannExp U hU.1 hU.2 := hexp
    _ = bilinearExp n K * IsNilpotent.exp U := by
          rw [hfree, ← grassmannExp_eq_nilpotent_exp U hU.1 hU.2]
    _ = IsNilpotent.exp U * bilinearExp n K :=
          (bilinearExp_commute K (IsNilpotent.exp U)).eq

/-- The Fourier-and-lift image `lift(Fourier(X))` of a site-coordinate integrand, in the field
coordinates of the actual fast/slow split (the `Y` of `TorusFirstStepFiniteConclusion`). -/
def witnessFirstStepLift (T : RGTorusShape) (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) +
      Fintype.card (TorusFirstTreesSlowModeIndex T C y)) :=
  ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift C y)
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap X)

/-- The first integration (Gaussian-convolution partial over the fast modes, actual covariance) of a
site-coordinate integrand. -/
def witnessFirstStepIntegration (T : RGTorusShape) (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) :=
  firstStepGaussianConvolutionPartial (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
    (Fintype.card (TorusFirstTreesSlowModeIndex T C y))
    (torusFirstTreesActualFastModeCovariance C y) (witnessFirstStepLift T C y X)

/-- The zero-source first-step output `G(Y₀)`, `Y₀ = lift(Fourier(e^{U₀}))` (the left side of the
first identity of `TorusFirstStepFiniteConclusion` at zero source, `= e^{C₀ + S V}` there). -/
def witnessZeroSourceOutput {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori) (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) :=
  witnessFirstStepIntegration T C y
    (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y (fun _ => 0)))

/-- The first integration `G(Y_B)` of the witness insertion times the zero-source interaction,
`Y_B = lift(Fourier(B_{x,s} e^{U₀}))`. -/
def witnessFirstIntegratedInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) :=
  witnessFirstStepIntegration T C y
    (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs C.weights y *
      IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y (fun _ => 0)))

/-- The first-integrated insertion `Q_{x,s} = G(Y₀)⁻¹ G(Y_B)` of `prop:witness-first-integration`
(Proposition 5.46 [`prop:witness-first-integration`]). -/
def witnessFirstIntegrationQ {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) :=
  Ring.inverse (witnessZeroSourceOutput D β ξ T hT C y) *
    witnessFirstIntegratedInsertion D marked β hβ ξ hξ T hT x s hs C y

/-- The first integration is linear in the integrand. -/
theorem witnessFirstStepIntegration_add_smul (T : RGTorusShape) (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (X Z : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (t : ℂ) :
    witnessFirstStepIntegration T C y (X + t • Z) =
      witnessFirstStepIntegration T C y X + t • witnessFirstStepIntegration T C y Z := by
  unfold witnessFirstStepIntegration witnessFirstStepLift
  simp only [map_add, map_smul]

/-- The torus output of `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]): if the zero-source
output `G(Y₀)` is a unit, the first integration of `(1 + t B_{x,s}) e^{U₀}` is `G(Y₀)(1 + t Q_{x,s})`,
for every `t ∈ ℂ`. -/
theorem witnessFirstIntegration_output {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hunit : IsUnit (witnessZeroSourceOutput D β ξ T hT C y)) (t : ℂ) :
    witnessFirstStepIntegration T C y
        ((1 + t • overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs
            C.weights y) *
          IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y (fun _ => 0))) =
      witnessZeroSourceOutput D β ξ T hT C y *
        (1 + t • witnessFirstIntegrationQ D marked β hβ ξ hξ T hT x s hs C y) := by
  rw [add_mul, one_mul, smul_mul_assoc, witnessFirstStepIntegration_add_smul]
  unfold witnessFirstIntegrationQ
  rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, Ring.mul_inverse_cancel _ hunit, one_mul]
  rfl

/-- An algebra map sends the finite bilinear exponential to the nilpotent exponential of the image
of the bilinear form (a local copy of the private lemma of `TorusFirstStepSingularTwistNode`). -/
theorem witness_map_bilinearExp {n m : ℕ} (f : Algebra n →ₐ[ℂ] Algebra m)
    (K : Matrix (Fin n) (Fin n) ℂ) :
    f (bilinearExp n K) = IsNilpotent.exp (f (bilinearForm n K)) := by
  rw [← IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero K⟩ f]
  congr 1
  rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
  unfold bilinearExp finiteExp
  apply Finset.sum_congr rfl
  intro k _
  calc
    ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
        (↑((Nat.factorial k : ℚ)⁻¹) : ℂ) • bilinearForm n K ^ k := by
          rw [Rat.cast_inv, Rat.cast_natCast]
    _ = _ := grassmann_rat_smul _ _

/-- The exact first integration of the witness insertion (Proposition 5.46 [`prop:witness-first-integration`],
which applies the moving first integration of Lemma 5.27 [`lem:moving-first-integration`] with the witness
insertion): at every unit twist, singular ones
included, the coefficient of `t` of the unnormalized twisted Berezin integral is
`J⁻¹ 𝒩 ∫ dψ_slow G(Y_B) e^{(ψ, K_slow ψ)}`, with the Fourier Jacobian `J`, the free fast normalization
`𝒩` and the retained slow quadratic form of the zero-source chain
(`torusFirstStep_singularTwist_iteratedBerezin`). No inverse of a slow eigenvalue occurs. -/
theorem witnessInsertionBerezin_eq_firstIntegration {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs C.weights y =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
            (torusFirstStepConvolutionCutoff T C y)) *
        berezin (Fintype.card (TorusFirstTreesSlowModeIndex T C y))
          (witnessFirstIntegratedInsertion D marked β hβ ξ hξ T hT x s hs C y *
            bilinearExp (Fintype.card (TorusFirstTreesSlowModeIndex T C y))
              (torusFirstTreesActualSlowModeKernel C y)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
  let χ := torusFirstStepConvolutionCutoff T C y
  let μ := torusFirstStepConvolutionSymbol T C y
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let X := overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs C.weights y *
    IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y (fun _ => 0))
  have hχ (i : Fin n) : χ i ∈ Set.Icc (0 : ℝ) 1 :=
    C.chi_range _
  have hμ (i : Fin n) (hi : χ i < 1) : μ i ≠ 0 := by
    let η := (torusFirstStepCharacterModeIndex T).symm i
    change rgBerezinModeSymbol C.weights y η ≠ 0
    rw [rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂]
    exact singularTwist_symbol_ne_zero_of_cutoff_lt_one C _
      (torusFirstStepActualModeMomentum_mem y η) hi
  have hJ : torusFirstStepConvolutionFourierJacobian T y ≠ 0 := by
    rw [torusFirstStepConvolutionFourierJacobian, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hw : witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs C.weights y =
      berezin n (X * bilinearExp n (rgBerezinTorusKernel C.weights y)) := by
    unfold witnessInsertionBerezin
    rw [witnessExponent_exp_split, ← mul_assoc]
  have hmode : berezin n (ExteriorAlgebra.map f X * bilinearExp n (Matrix.diagonal μ)) =
      torusFirstStepConvolutionFourierJacobian T y *
        witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs C.weights y := by
    have h := diracBerezin_map_linear f (X * bilinearExp n (rgBerezinTorusKernel C.weights y))
    have hexp : bilinearExp n (Matrix.diagonal μ) =
        IsNilpotent.exp (bilinearForm n (Matrix.diagonal μ)) := by
      simpa using witness_map_bilinearExp (AlgHom.id ℂ (Algebra n)) (Matrix.diagonal μ)
    rw [map_mul, witness_map_bilinearExp, torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal,
      LinearMap.det_toMatrix] at h
    rw [hexp, hw]
    exact h
  have hgauss := firstStepConvolution_gaussian μ χ hχ hμ (ExteriorAlgebra.map f X)
  dsimp only at hgauss
  rw [hmode] at hgauss
  have hrestrict := torusFirstStep_normalizedFast_restrict (T := T) C y hy hy₁ hy₂
    (ExteriorAlgebra.map f X)
  dsimp only at hrestrict
  have hG : (torusFirstTreesActualFastModeCovariance (T := T) C y).transpose =
      torusFirstTreesActualFastModeCovariance C y := by
    unfold torusFirstTreesActualFastModeCovariance
    exact Matrix.diagonal_transpose _
  have hslow := firstStepGaussianConvolutionPartial_mul_slow
    (torusFirstTreesActualFastModeCovariance (T := T) C y) hG
    (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift C y) (ExteriorAlgebra.map f X))
    (bilinearExp k (torusFirstTreesActualSlowModeKernel C y))
  have key := hgauss.trans (congrArg (fun z : Algebra k =>
      firstStepConvolutionNormalization μ χ * berezin k z) (hrestrict.trans hslow))
  apply mul_left_cancel₀ hJ
  rw [key, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]
  rfl

/-! ### Statements

* `witnessInsertionBerezin_eq_firstIntegration` (PROVEN). Source: Proposition 5.46 [`prop:witness-first-integration`],
  the moving first integration of Lemma 5.27 [`lem:moving-first-integration`], applied
  to the insertion of `lem:overlapping-witness-insertion` (the integrand of `witnessInsertionBerezin`,
  Lemma 5.45 [`lem:overlapping-witness-insertion`]). Statement: for every RG torus `T ∈ D.tori`, `x`, `s ≥ 1`, cutoff `C` and every
  unit twist `y` (`y 0 = 1`, `‖y 1‖ = ‖y 2‖ = 1`; singular characters included),
  `witnessInsertionBerezin … C.weights y = (J⁻¹ 𝒩) · berezin_k (G(Y_B) · e^{(ψ, K_slow ψ)})`.
  No premise beyond the unit twist; constants: none (an identity).
* `witnessFirstIntegration_output` (PROVEN; premise: the zero-source output `G(Y₀)` is a unit). Source:
  the moving first integration with the witness insertion gives `e^{C_N^θ + U_N^θ}(1 + tQ_{x,s})`, the
  exponential being the zero-source output (Proposition 5.46 [`prop:witness-first-integration`]). Statement: for every
  `t ∈ ℂ`, `G(lift(Fourier((1 + t B_{x,s}) e^{U₀}))) = G(Y₀) (1 + t Q_{x,s})`. The premise is discharged
  by `witnessZeroSourceOutput_isUnit_of_finiteConclusion` (`WitnessFirstIntegrationNorm.lean`) from the
  `TorusFirstStepFiniteConclusion`, where `G(Y₀) = e^{C₀ + S V}`.
* What is reused (not re-proved): `firstStepConvolution_gaussian` (Gaussian factorization, any integrand),
  `torusFirstStep_normalizedFast_restrict` (fast restriction, any integrand),
  `firstStepGaussianConvolutionPartial_mul_slow`, `diracBerezin_map_linear`,
  `torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal`, `rgBerezinModeSymbol_eq_kasteleyn`,
  `singularTwist_symbol_ne_zero_of_cutoff_lt_one`; and, copied with the same proof, the free/interaction
  exponent split of `torusFirstStep_rgBerezin_actual_freeInteraction_factorization` (stated there only
  under the Berezin integral) and the private `map_bilinearExp` of `TorusFirstStepSingularTwistNode`.
-/

end

end TiltedIsing.Impl.Transfer

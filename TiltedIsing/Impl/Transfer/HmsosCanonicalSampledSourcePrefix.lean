-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourceSeed
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSource
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Exact finite sampled prefix with a fixed edge source -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- Source-independent data for the finite sampled integration. On the
physical shifted grid the covariance, kinetic correction and field scale
are read from the vacuum history, and `active` is its cutoff support
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledShells (d : ℕ) where
  active : ℕ → Finset (Fin d)
  eigenvalue : ℕ → Fin d → ℂ
  fieldScale : ℕ → ℂ
  kinetic : ℕ → Matrix (Fin d) (Fin d) ℂ

namespace HmsosCanonicalSampledShells

variable {d : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The Gaussian contractions and surviving field rescaling at a single
shell, read only on the active outgoing fields. -/
@[expose] noncomputable def expectation (G : HmsosCanonicalSampledShells d) (j : ℕ) :
    Algebra d →L[ℂ] Algebra d :=
  let C := Matrix.diagonal (G.eigenvalue j)
  let f := G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1))
  ((externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod f)).toLinearMap).toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- Exact unnormalized Gaussian integration with the same quadratic
counterterm at each source, including zero. No translation symmetry of
`U` is required. -/
@[expose] noncomputable def moments (G : HmsosCanonicalSampledShells d) (U : Algebra d) :
    ℕ → Algebra d
  | 0 => U
  | j + 1 => G.expectation j (G.moments U j * NormedSpace.exp (bilinearForm d (G.kinetic j)))

/-- The connected series of an actual finite shell. Keeping the whole
exterior polynomial preserves nonconserving momentum terms of fixed
sources, in particular off-diagonal flavor pairs (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def logOrder (G : HmsosCanonicalSampledShells d)
    (j : ℕ) (V : Algebra d) (r : ℕ) : Algebra d :=
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    (G.expectation j).toLinearMap (V + bilinearForm d (G.kinetic j))) r

/-- Scalar increments and the positive-degree interaction of the sampled
prefix, starting from the compensated ultraviolet action. -/
@[expose] noncomputable def action (G : HmsosCanonicalSampledShells d) (V : Algebra d) :
    ℕ → Algebra d
  | 0 => V
  | j + 1 =>
      let L := ∑' r, G.logOrder j (G.action V j) r
      L - grassmannScalarPart d L • 1

/-- The vacuum coefficient removed from the connected output of shell
`j`, at the specified sourced or source-free seed. -/
@[expose] noncomputable def shellLog (G : HmsosCanonicalSampledShells d)
    (V : Algebra d) (j : ℕ) : ℂ :=
  grassmannScalarPart d (∑' r, G.logOrder j (G.action V j) r)

set_option backward.isDefEq.respectTransparency false in
private theorem expectation_one (G : HmsosCanonicalSampledShells d) (j : ℕ) :
    G.expectation j 1 = 1 := by
  change externalCovarianceFunctional (Matrix.diagonal (G.eigenvalue j))
    (ExteriorAlgebra.map (LinearMap.id.prod
      (G.fieldScale j • finiteVolumeActiveModeProjection (G.active (j + 1)))) 1) = 1
  rw [map_one]
  simp [← externalCovarianceFunctional_doubled]

set_option backward.isDefEq.respectTransparency false in
/-- The connected coefficients on the active sampled output recover the
exact unnormalized shell moments throughout the finite prefix. The
scalar at each step is kept in the product of vacuum factors. -/
theorem moments_exp_eq_of_summable (G : HmsosCanonicalSampledShells d)
    (V : Algebra d) (J : ℕ)
    (hsum : ∀ j < J, Summable (fun r => ‖G.logOrder j (G.action V j) r‖)) :
    G.moments (NormedSpace.exp V) J =
      Complex.exp (∑ j ∈ Finset.range J, G.shellLog V j) • NormedSpace.exp (G.action V J) := by
  let rationalNormedAlgebra : NormedAlgebra ℚ (Algebra d) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  induction J with
  | zero => simp [moments, action]
  | succ j ih =>
    let U := G.action V j
    let B := bilinearForm d (G.kinetic j)
    let L := ∑' r, G.logOrder j U r
    let z := grassmannScalarPart d L
    let W := L - z • 1
    let s := ∑ k ∈ Finset.range j, G.shellLog V k
    have hlog := firstSourceFunctional_exp_log_of_summable (G.expectation j)
      (G.expectation_one j) (U + B) (hsum j (Nat.lt_succ_self j))
    change NormedSpace.exp L = G.expectation j (NormedSpace.exp (U + B)) at hlog
    have hsplit : L = z • 1 + W := by dsimp only [W]; abel
    have hz : Commute (z • 1 : Algebra d) W := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes _ _
    have hscalar : NormedSpace.exp (z • 1 : Algebra d) = Complex.exp z • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
    have hUB : Commute U B := ((bilinearForm_even (G.kinetic j)).commute U).symm
    rw [hsplit, NormedSpace.exp_add_of_commute hz, hscalar, smul_mul_assoc, one_mul,
      NormedSpace.exp_add_of_commute hUB] at hlog
    rw [moments, ih (fun k hk => hsum k (Nat.lt_succ_of_lt hk)), smul_mul_assoc, map_smul,
      Finset.sum_range_succ]
    change Complex.exp s • G.expectation j (NormedSpace.exp U * NormedSpace.exp B) =
      Complex.exp (s + z) • NormedSpace.exp W
    rw [← hlog, smul_smul, Complex.exp_add]

set_option backward.isDefEq.respectTransparency false in
/-- Dropping the inactive incoming generators commutes with the shell
expectation when its covariance is supported on the active modes. This
holds for sourced polynomials as well as the translation-invariant chart. -/
theorem expectation_project (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (hactive : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0) (U : Algebra d) :
    G.expectation j (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j)) U) =
      G.expectation j U := by
  let P := finiteVolumeActiveModeProjection (G.active j)
  let Q := finiteVolumeActiveModeProjection (G.active (j + 1))
  let f := G.fieldScale j • Q
  let C := Matrix.diagonal (G.eigenvalue j)
  have hf : f.comp P = f := by
    rw [LinearMap.smul_comp, finiteVolumeActiveModeProjection_comp _ _ hactive]
  change finiteVolumeShellMoment C LinearMap.id f (ExteriorAlgebra.map P U) =
    finiteVolumeShellMoment C LinearMap.id f U
  rw [← finiteVolumeShellMoment_restrict, LinearMap.id_comp, hf]
  exact finiteVolumeShellMoment_diagonal_project_noise _ _ hcov f U

end HmsosCanonicalSampledShells

/-- Physical data at the shared stop, after selecting the frame and
realizing the source-independent Gaussian factors. The same terminal
Gaussian map and retained quadratic action are applied to every sourced
prefix. -/
structure HmsosCanonicalSampledSourcePrefix (d m : ℕ) where
  shells : HmsosCanonicalSampledShells d
  J : ℕ
  gaussianScalar : ℂ
  covariance : Matrix (Fin m) (Fin m) ℂ
  integrated : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m
  retained : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2
  quadratic : Algebra 2
  quadratic_even : GrassmannEven quadratic

namespace HmsosCanonicalSampledSourcePrefix

variable {d m : ℕ}

/-- Specialize the shared finite prefix and terminal Gaussian to the
physical sourced ultraviolet seed. The source-only shell values are
read from the same connected outputs as the remaining interaction. -/
@[expose] noncomputable def terminalMoments {T : RGTorusShape}
    (G : HmsosCanonicalSampledSourcePrefix d m)
    (uv : (RGTorusEdgeOrbit T → ℂ) → ℂ)
    (seed : (RGTorusEdgeOrbit T → ℂ) → Algebra d) : HmsosCanonicalSampledTerminalMoments T d m where
  J := G.J
  gaussianScalar := G.gaussianScalar
  ultravioletLog := uv
  shellLog j A := G.shells.shellLog (seed A) j
  incoming A := G.shells.action (seed A) G.J
  covariance := G.covariance
  integrated := G.integrated
  retained := G.retained
  quadratic := G.quadratic
  quadratic_even := G.quadratic_even

end HmsosCanonicalSampledSourcePrefix

set_option backward.isDefEq.respectTransparency false in
/-- Open inputs for the exact sourced prefix on the actual moving grid.
`gaussian` compares the two Gaussian operators on the same frame, before
inserting any source. It accounts for the ratio of the Gaussian factors,
including the field-change Jacobian, and does not divide by a partition.
The two summability fields concern the actual sourced connected series.
The cutoff and amplitude guard are chosen by the caller before fixing
this frame (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledSourcePrefixInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {n m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m)
    (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ) : Prop where
  gaussian : ∀ U : Algebra (Fintype.card (hmsosStoppedSlow T y P)),
    let p := hmsosStoppedMomentum T y
    let χ := physicalDispersionCutoff P ∘ p
    let μ := P.mu ∘ p
    let D := physicalDressedDispersion P ∘ p
    let b := Pi.basisFun ℂ (Fin (2 * (n + 2)))
    let jac := (LinearMap.toMatrix b b e.toLinearMap).det
    (((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
      firstStepConvolutionNormalization μ χ) * jac⁻¹) •
      firstStepFastBerezinPartial n 2 (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h)
        (U * bilinearExp _ (firstStepConvolutionSlowKernel D χ)))) =
      G.gaussianScalar • (finiteVolumeShellMoment G.covariance G.integrated G.retained
        (G.shells.moments U G.J) * NormedSpace.exp G.quadratic)
  ultravioletSummable : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
      Summable (fun r => ‖hmsosSampledSourceUVOrder F β ξ T hT w y P
        (torusFirstStepProjectSources T E A) r‖)
  shellSummable : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
      let B := torusFirstStepProjectSources T E A
      let L := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P B r
      let V := L - grassmannScalarPart _ L • 1 + bilinearForm _ (hmsosSampledSourceCompensation T y P)
      ∀ j < G.J, Summable (fun r => ‖G.shells.logOrder j (G.shells.action V j) r‖)

set_option backward.isDefEq.respectTransparency false in
/-- The physical finite-prefix moment before the terminal logarithm.
The exact sourced ultraviolet seed, Gaussian operator identity and
sampled-shell summability give the `HasExactMomentAt` input to the
retained source formula on the common stop (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalSampledSourcePrefix_of_inputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {n m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = n + 2)
    (e : GeneratorSpace (n + 2) ≃ₗ[ℂ] GeneratorSpace (n + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m)
    (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ)
    (inputs : HmsosCanonicalSampledSourcePrefixInputs F β ξ T hT w y P h e G Ncan radius) :
    let L (A : RGTorusEdgeOrbit T → ℂ) := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P A r
    let v A := grassmannScalarPart _ (L A)
    let V A := L A - v A • 1 + bilinearForm _ (hmsosSampledSourceCompensation T y P)
    let M := G.terminalMoments v V
    ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
        M.HasExactMomentAt (hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y P h e)
          (torusFirstStepProjectSources T E A) := by
  intro L v V M E hN A hA
  let B := torusFirstStepProjectSources T E A
  have huv := hmsosCanonicalStoppedTorusPolynomial_eq_of_uvSummable F β ξ T hT w y P h e B
    (inputs.ultravioletSummable E hN A hA)
  have hg := inputs.gaussian (NormedSpace.exp (V B))
  have hp := G.shells.moments_exp_eq_of_summable (V B) G.J (inputs.shellSummable E hN A hA)
  let p := hmsosStoppedMomentum T y
  let χ := physicalDispersionCutoff P ∘ p
  let μ := P.mu ∘ p
  let D := physicalDressedDispersion P ∘ p
  let b := Pi.basisFun ℂ (Fin (2 * (n + 2)))
  let jac := (LinearMap.toMatrix b b e.toLinearMap).det
  let c := ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization μ χ) * jac⁻¹
  let U := firstStepFastBerezinPartial n 2 (ExteriorAlgebra.map e.toLinearMap (cast (congrArg Algebra h)
    (NormedSpace.exp (V B) * bilinearExp _ (firstStepConvolutionSlowKernel D χ))))
  change hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y P h e B =
    (c * Complex.exp (v B)) • U at huv
  change c • U = G.gaussianScalar • (finiteVolumeShellMoment G.covariance G.integrated G.retained
    (G.shells.moments (NormedSpace.exp (V B)) G.J) * NormedSpace.exp G.quadratic) at hg
  change hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y P h e B =
    (G.gaussianScalar * Complex.exp (v B + ∑ j ∈ Finset.range G.J, G.shells.shellLog (V B) j)) •
      (finiteVolumeShellMoment G.covariance G.integrated G.retained
        (NormedSpace.exp (G.shells.action (V B) G.J)) * NormedSpace.exp G.quadratic)
  rw [huv, mul_comm c, ← smul_smul, hg, hp]
  simp only [finiteVolumeShellMoment, map_smul, smul_mul_assoc, smul_smul, Complex.exp_add]
  congr 1
  ring

end TiltedIsing.Impl.Transfer

end

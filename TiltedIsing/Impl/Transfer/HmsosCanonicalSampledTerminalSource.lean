-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalFiniteSourceComparison
public import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedTorus
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Algebra.Exponential
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Source increments of the actual terminal Gaussian moment -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- Data read at one finite sampled stop. The ultraviolet, shell and incoming
terminal action are evaluated at the projected edge source. The terminal
Gaussian map and the remaining bare quadratic action are common to all
sources (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosCanonicalSampledTerminalMoments (T : RGTorusShape) (d m : ℕ) where
  J : ℕ
  gaussianScalar : ℂ
  ultravioletLog : (RGTorusEdgeOrbit T → ℂ) → ℂ
  shellLog : ℕ → (RGTorusEdgeOrbit T → ℂ) → ℂ
  incoming : (RGTorusEdgeOrbit T → ℂ) → Algebra d
  covariance : Matrix (Fin m) (Fin m) ℂ
  integrated : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m
  retained : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2
  quadratic : Algebra 2
  quadratic_even : GrassmannEven quadratic

namespace HmsosCanonicalSampledTerminalMoments

variable {T : RGTorusShape} {d m : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The actual normalized Gaussian operator integrating just the discarded
modes of the terminal input. The two selected modes are read by `retained`. -/
@[expose] noncomputable def expectation (M : HmsosCanonicalSampledTerminalMoments T d m) :
    Algebra d →L[ℂ] Algebra 2 :=
  let E : Algebra d →ₗ[ℂ] Algebra 2 := (externalCovarianceFunctional M.covariance).comp
    (ExteriorAlgebra.map (M.integrated.prod M.retained)).toLinearMap
  E.toContinuousLinearMap

/-- The terminal Taylor coefficients, formed from moments of the supplied
sampled terminal input in the same field coordinates as the vacuum. -/
@[expose] noncomputable def logCoefficient (M : HmsosCanonicalSampledTerminalMoments T d m)
    (A : RGTorusEdgeOrbit T → ℂ) (n : ℕ) : Algebra 2 :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries M.expectation.toLinearMap (M.incoming A)) n

set_option backward.isDefEq.respectTransparency false in
private theorem expectation_one (M : HmsosCanonicalSampledTerminalMoments T d m) :
    M.expectation.toLinearMap 1 = 1 := by
  change externalCovarianceFunctional M.covariance
    (ExteriorAlgebra.map (M.integrated.prod M.retained) 1) = 1
  rw [map_one]
  simp [← externalCovarianceFunctional_doubled]

/-- The scalar and the retained-field parts of the resummed terminal log.
The Gaussian quadratic term on the two retained modes enters the action. -/
@[expose] noncomputable def terminalLog (M : HmsosCanonicalSampledTerminalMoments T d m)
    (A : RGTorusEdgeOrbit T → ℂ) : ℂ :=
  grassmannScalarPart 2 (∑' n, M.logCoefficient A n)

/-- The retained-field action at the specified amplitude. -/
@[expose] noncomputable def actionAt (M : HmsosCanonicalSampledTerminalMoments T d m)
    (A : RGTorusEdgeOrbit T → ℂ) : Algebra 2 :=
  (∑' n, M.logCoefficient A n) - M.terminalLog A • 1 + M.quadratic

/-- The accumulated scalar from the ultraviolet integration, the sampled
prefix and the terminal bounded-mode integration. -/
@[expose] noncomputable def vacuumAt (M : HmsosCanonicalSampledTerminalMoments T d m)
    (A : RGTorusEdgeOrbit T → ℂ) : ℂ :=
  M.ultravioletLog A + (∑ j ∈ Finset.range M.J, M.shellLog j A) + M.terminalLog A

/-- Source readouts at the given stop, with the scalar and action increments
taken from the same zero-source polynomial. -/
@[expose] noncomputable def toReadouts (M : HmsosCanonicalSampledTerminalMoments T d m)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) : HmsosCanonicalStoppedSourceReadouts where
  J := M.J
  prefactor := M.gaussianScalar * Complex.exp (M.vacuumAt 0)
  action := M.actionAt 0
  polynomial E A := P (torusFirstStepProjectSources T E A)
  ultraviolet E A := M.ultravioletLog (torusFirstStepProjectSources T E A) - M.ultravioletLog 0
  shell E j A := M.shellLog j (torusFirstStepProjectSources T E A) - M.shellLog j 0
  terminal E A := M.terminalLog (torusFirstStepProjectSources T E A) - M.terminalLog 0
  mixed E A := M.actionAt (torusFirstStepProjectSources T E A) - M.actionAt 0

set_option backward.isDefEq.respectTransparency false in
/-- The finite sampled prefix identity before resumming the terminal gas.
The outer factor collects the exact ultraviolet and shell vacuum factors.
The scale-dependent Gaussian maps and field substitutions have already
transported the incoming polynomial to the supplied terminal map. -/
@[expose] def HasExactMomentAt (M : HmsosCanonicalSampledTerminalMoments T d m)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (A : RGTorusEdgeOrbit T → ℂ) : Prop :=
  P A = (M.gaussianScalar *
      Complex.exp (M.ultravioletLog A + ∑ j ∈ Finset.range M.J, M.shellLog j A)) •
    (finiteVolumeShellMoment M.covariance M.integrated M.retained
      (NormedSpace.exp (M.incoming A)) * NormedSpace.exp M.quadratic)

set_option backward.isDefEq.respectTransparency false in
/-- The finite prefix identity and the absolute terminal log recover the
full retained polynomial, with the vacuum separated from the field action.
The argument never divides by a moment or a twisted partition. -/
theorem polynomial_eq_of_exactMoment_and_summable
    (M : HmsosCanonicalSampledTerminalMoments T d m)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2) (A : RGTorusEdgeOrbit T → ℂ)
    (hP : M.HasExactMomentAt P A) (hsum : Summable (fun n => ‖M.logCoefficient A n‖)) :
    P A = (M.gaussianScalar * Complex.exp (M.vacuumAt A)) • NormedSpace.exp (M.actionAt A) := by
  let L := ∑' n, M.logCoefficient A n
  let v := M.terminalLog A
  let H := L - v • 1
  let Q := M.quadratic
  have hL : L = v • 1 + H := by dsimp only [H]; abel
  have hcomm : Commute (v • 1 : Algebra 2) H := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hv : NormedSpace.exp (v • 1 : Algebra 2) =
      (Complex.exp v) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
  have hmoment := firstSourceFunctional_exp_log_of_summable
    M.expectation M.expectation_one (M.incoming A) hsum
  change NormedSpace.exp L = finiteVolumeShellMoment M.covariance M.integrated M.retained
    (NormedSpace.exp (M.incoming A)) at hmoment
  let rationalNormedAlgebra : NormedAlgebra ℚ (Algebra 2) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hL, NormedSpace.exp_add_of_commute hcomm, hv, smul_mul_assoc, one_mul] at hmoment
  have hHQ : Commute H Q := (M.quadratic_even.commute H).symm
  unfold HasExactMomentAt at hP
  rw [hP, ← hmoment, smul_mul_assoc, ← NormedSpace.exp_add_of_commute hHQ, smul_smul]
  change ((M.gaussianScalar *
    Complex.exp (M.ultravioletLog A + ∑ j ∈ Finset.range M.J, M.shellLog j A)) *
    Complex.exp v) • NormedSpace.exp (H + Q) = _
  rw [mul_assoc, ← Complex.exp_add]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The finite-source increment identity in the form consumed by the
canonical comparison (Proposition 5.37 [`prop:last-mode-source-formula`]). Its analytic input is the
terminal connected series at the specified source. -/
theorem sourcePolynomial_eq_of_exactMoment_and_summable
    (M : HmsosCanonicalSampledTerminalMoments T d m)
    (P : (RGTorusEdgeOrbit T → ℂ) → Algebra 2)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hP : M.HasExactMomentAt P (torusFirstStepProjectSources T E A))
    (hsum : Summable (fun n => ‖M.logCoefficient (torusFirstStepProjectSources T E A) n‖)) :
    let S := M.toReadouts P
    S.polynomial E A =
      (S.prefactor * Complex.exp (S.ultraviolet E A +
        (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
        NormedSpace.exp (S.action + S.mixed E A) := by
  let B := torusFirstStepProjectSources T E A
  intro S
  change P B = (M.gaussianScalar * Complex.exp (M.vacuumAt 0) *
    Complex.exp (M.ultravioletLog B - M.ultravioletLog 0 +
      (∑ j ∈ Finset.range M.J, (M.shellLog j B - M.shellLog j 0)) +
      (M.terminalLog B - M.terminalLog 0))) •
      NormedSpace.exp (M.actionAt 0 + (M.actionAt B - M.actionAt 0))
  rw [M.polynomial_eq_of_exactMoment_and_summable P B hP hsum,
    mul_assoc, ← Complex.exp_add, Finset.sum_sub_distrib]
  have haction : M.actionAt 0 + (M.actionAt B - M.actionAt 0) = M.actionAt B := by abel
  have hvac : M.vacuumAt 0 +
      (M.ultravioletLog B - M.ultravioletLog 0 +
        ((∑ j ∈ Finset.range M.J, M.shellLog j B) -
          ∑ j ∈ Finset.range M.J, M.shellLog j 0) +
        (M.terminalLog B - M.terminalLog 0)) = M.vacuumAt B := by
    unfold vacuumAt
    abel
  rw [haction, hvac]

end HmsosCanonicalSampledTerminalMoments

set_option backward.isDefEq.respectTransparency false in
/-- The `zeroSource` and `retainedIdentity` clauses of the canonical comparison
on one source-independent moving frame. The physical hypotheses are the
finite sampled prefix identity and absolute summability of the terminal
connected series, guarded by the same cutoffs as the comparison
(Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalRetainedIdentity_of_sampledMoments
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (T : RGTorusShape) (hT : T ∈ F.tori) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hyunit : ∀ i, ‖y i‖ = 1)
    (L : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter L.toSmall.s₀.1 L.toSmall.bStar)
    (hw : (sourceFastSetup L z).mu = kasteleynSymbol w)
    {k d m : ℕ} (h : Fintype.card (hmsosStoppedSlow T y (sourceFastSetup L z)) = k + 2)
    (e : GeneratorSpace (k + 2) ≃ₗ[ℂ] GeneratorSpace (k + 2))
    (M : HmsosCanonicalSampledTerminalMoments T d m)
    (Ncan : Finset CoefficientRgEdge → ℕ) (r : Finset CoefficientRgEdge → ℝ)
    (hN : Ncan ∅ ≤ (T.scale : ℕ)) :
    let P := hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y (sourceFastSetup L z) h e
    let S := M.toReadouts P
    ((Ncan ∅ ≤ (T.scale : ℕ)) →
      M.HasExactMomentAt P 0 ∧ Summable (fun n => ‖M.logCoefficient 0 n‖)) →
    (∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
        let B := torusFirstStepProjectSources T E A
        M.HasExactMomentAt P B ∧ Summable (fun n => ‖M.logCoefficient B n‖)) →
    (rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0) =
      S.prefactor * berezin 2 (NormedSpace.exp S.action)) ∧
    ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r E →
        berezin 2 (S.polynomial E A) =
          rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) ∧
        S.polynomial E A =
          (S.prefactor * Complex.exp (S.ultraviolet E A +
            (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
            NormedSpace.exp (S.action + S.mixed E A) := by
  intro P S hempty hsourced
  obtain ⟨hzero, hsum⟩ := hempty hN
  have hread (A : RGTorusEdgeOrbit T → ℂ) :
      berezin 2 (P A) = rgBerezin F β hβ ξ hξ T hT w y hy A :=
    hmsosCanonicalStoppedTorusPolynomial_berezin_of_bareSymbol
      F β hβ ξ hξ T hT w y hy hyunit L z hw h e A
  refine ⟨?_, ?_⟩
  · change rgBerezin F β hβ ξ hξ T hT w y hy 0 =
      (M.gaussianScalar * Complex.exp (M.vacuumAt 0)) * berezin 2 (NormedSpace.exp (M.actionAt 0))
    rw [← hread 0, M.polynomial_eq_of_exactMoment_and_summable P 0 hzero hsum, map_smul, smul_eq_mul]
  · intro E hNE A hA
    obtain ⟨hP, hlog⟩ := hsourced E hNE A hA
    exact ⟨hread _, M.sourcePolynomial_eq_of_exactMoment_and_summable P E A hP hlog⟩

end TiltedIsing.Impl.Transfer

end

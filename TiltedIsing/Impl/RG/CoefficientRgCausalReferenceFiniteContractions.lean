-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceNormalSeries
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import TiltedIsing.Impl.RG.TruncatedExpectationPhysical
import Mathlib.Analysis.Analytic.Constructions

/-! # Analyticity of complete signed reference contractions

Lemma 5.22 [`lem:reference-history-derivatives`]. At fixed positions a complete Wick coefficient uses
finitely many actual reference pairings and incoming coefficients.
The finite polynomial retains the signs of the canonical one-step data.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Metric

private theorem reference_replica_analyticAt {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : E → Matrix (Fin q) (Fin q) ℂ) (x : E)
    (hC : ∀ i j, AnalyticAt ℂ (fun u => C u i j) x) :
    AnalyticAt ℂ (fun u => gaussianReplicaConnectedMoment b w (C u)) x := by
  classical
  simp only [gaussianReplicaConnectedMoment, Complex.real_smul, Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro P _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_sum
  intro σ _
  refine analyticAt_const.mul ?_
  apply Finset.analyticAt_fun_prod
  intro i _
  by_cases h : P (b (σ i)) (w i)
  · simpa only [gaussianReplicaMatrix, ite_eq_left h] using hC (σ i) i
  · simpa only [gaussianReplicaMatrix, ite_eq_right h] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) x)

/-- The complete spatial summand of the actual canonical Wick
contraction is analytic for analytic local histories and incoming
coefficients. The shell is the actual complex reference shell. -/
theorem coefficientRgReferenceCompleteWick_analyticAt_of_history
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : AdaptedInfraredCutoffData) (k : ℕ) {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (K : E → (i : Fin s) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (z : E → ℕ → ℂ) (x : E) (hz : AnalyticAt ℂ (fun u => z u k) x) (hsmall : ‖z x k‖ < 1)
    (hK : ∀ i l p, AnalyticAt ℂ (fun u => K u i l p) x) :
    let positions (i : Fin (q + q)) := y (Fin.castAdd n i)
    let g (u : E) := (sourceRGShellPairing D (criticalComplexShells D (z u) true k)).value
    AnalyticAt ℂ (fun u => jetKernelOneStepInputProduct a (K u) y *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) positions)) x := by
  classical
  intro positions g
  let C (u : E) := jetKernelOneStepCovariance (g u) positions
  have hC (i j : Fin q) : AnalyticAt ℂ (fun u => C u i j) x :=
    criticalComplexReferencePairing_analyticAt_of_history D k _ _ z x hz hsmall
  have hW (A : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexCumulant a A = a.wickSign * gaussianReplicaConnectedMoment
        a.blackVertex a.whiteVertex A := by
    rw [renormalizedVertexCumulant, a.physical_cumulant id id (renormalizedExternalVectors n) A heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul]
    change (a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex A) *
      (monomialBasis n).coord (renormalizedExternalMonomial n)
        (monomialBasis n (renormalizedExternalMonomial n)) = _
    simp [Module.Basis.coord_apply]
  simp_rw [hW]
  apply AnalyticAt.mul
  · unfold jetKernelOneStepInputProduct
    exact Finset.analyticAt_fun_prod _ (fun i _ => hK i _ _)
  · exact analyticAt_const.mul (reference_replica_analyticAt a.blackVertex a.whiteVertex C x hC)

/-- A uniform bound on the absolute internal sum on the circle gives
analyticity of the actual selected contraction on the inner disc.
Both the incoming coefficients and the reference propagator may vary
along the path. The absolute bound is the input to be supplied by
the pinned tree estimate for the chosen datum. -/
theorem coefficientRgReferenceContraction_analytic_of_circle
    (D : AdaptedInfraredCutoffData) (k : ℕ) {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (K : ℂ → (i : Fin s) →
      (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (z : ℂ → ℕ → ℂ) (c : ℂ) {r B : ℝ} (hr : 0 < r)
    (hz : ∀ u ∈ closedBall c r, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hK : ∀ u ∈ closedBall c r, ∀ i l p, AnalyticAt ℂ (fun t => K t i l p) u) :
    let g (u : ℂ) := (sourceRGShellPairing D (criticalComplexShells D (z u) true k)).value
    (∀ u ∈ sphere c r, ∀ T : Finset (Fin (q + q) → JetLeg × (ℤ × ℤ)),
      ∑ v ∈ T, ‖jetKernelOneStepInputProduct a (K u) (jetKernelOneStepOccurrences v α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) v)‖ ≤ B) →
    AnalyticOnNhd ℂ (fun u => jetKernelOneStepContraction a (g u) (K u) α x) (ball c (r / 2)) := by
  intro g habs
  let F (v : Fin (q + q) → JetLeg × (ℤ × ℤ)) (u : ℂ) :=
    jetKernelOneStepInputProduct a (K u) (jetKernelOneStepOccurrences v α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (g u) v)
  have hF (v : Fin (q + q) → JetLeg × (ℤ × ℤ)) :
      DifferentiableOn ℂ (F v) (closedBall c r) := by
    intro u hu
    have hw := coefficientRgReferenceCompleteWick_analyticAt_of_history
      D k a heven (jetKernelOneStepOccurrences v α x) K z u
      (hz u hu).1 (hz u hu).2 (hK u hu)
    have hterm : AnalyticAt ℂ (F v) u := by
      simpa only [F, g, jetKernelOneStepOccurrences, Fin.append_left] using hw
    exact hterm.differentiableAt.differentiableWithinAt
  exact coefficientRgReference_series_analytic_of_circle F c hr hF habs

end TiltedIsing.Impl.RG

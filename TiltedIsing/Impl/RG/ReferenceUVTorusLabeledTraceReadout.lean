-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourcePotential
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientSourceOperations
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # The marked trace in the uncentered, labeled source chart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Trace the appended opposite-chirality sources before choosing the
outgoing anchor. The factor converts the two extra source labels to
the (q!) normalization of the surviving labeled coefficient. -/
@[expose] noncomputable def referenceUV_restoredLabeledSourceTrace
    {f q : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  let D := fun x => (((q+2)*(q+1) : ℕ) : ℂ) * v (referenceUV_sourcePairDisplacement L x)
  ((μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => x ∘ referenceUV_keepSourcePair))

private theorem labeledTrace_factorial (r q : ℕ) :
    ((((q+2)*(q+1) : ℕ) : ℂ) * ((r.factorial : ℂ)*((q+2).factorial : ℂ))⁻¹) =
      ((r.factorial : ℂ)*(q.factorial : ℂ))⁻¹ := by
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  rw [show (q+2).factorial = (q+2)*(q+1)*q.factorial by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ac_rfl]
  push_cast
  have h1 : (q : ℂ)+1 ≠ 0 := by exact_mod_cast (show q+1 ≠ 0 by omega)
  have h2 : (q : ℂ)+2 ≠ 0 := by exact_mod_cast (show q+2 ≠ 0 by omega)
  field_simp [hr,hq,h1,h2]
  <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The pinned trace's uncentered representative has the exact
coupling and surviving-source factorials when paired with an exterior
test. The two marked point densities are integrated against (v). -/
theorem referenceUV_torusRestoredLabeledSourceTrace_pair
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoredLabeledSourceTrace L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j)]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, v (z.1-z.2) • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q
  let A := Fin u.card → Bool × Bool
  let Y := (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ
  let X := (Fin u.card ⊕ Fin q) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let H (β : A) := referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j
  let keep (x : Y) : X := x ∘ referenceUV_keepSourcePair
  let F (x : Y) := v (referenceUV_sourcePairDisplacement L x)
  let c := (((q+2)*(q+1) : ℕ) : ℂ)
  let U (β : A) := referenceUV_exteriorCoefficientTest u β Q φ
  let potential (z : T × T) := v (z.1-z.2)
  have hp : Continuous potential := hv.comp (continuous_fst.sub continuous_snd)
  obtain ⟨K₀,hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  haveI (β : A) : IsFiniteMeasure (H β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ' β M h n j
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have hF : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hF₀ (x : Y) : ‖F x‖ ≤ K₀ := hK₀ _ (Set.mem_univ _)
  have hI (β : A) : (H β).Integrable (fun x => c*F x) :=
    (Integrable.of_bound hF.aestronglyMeasurable K₀ (Filter.Eventually.of_forall hF₀)).const_mul c
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have hU (β : A) := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
  have hsingle (β : A) :
      (∫ᵛ x, U β x ∂[B; referenceUV_restoredLabeledSourceTrace L v (H β)]) =
      c * ∫ᵛ x, F x * U β (keep x) ∂[B; H β] := by
    obtain ⟨K,hK⟩ := (hU β).2
    change (∫ᵛ x, U β x ∂[B; (((H β).withDensity (fun x => c*F x) B).map keep)]) = _
    rw [referenceUV_pair_weightedPushforward (H β) _ (hI β) keep hkeep (U β) (hU β).1 K hK,
      ← referenceUV_pair_const_mul]
    · apply VectorMeasure.integral_congr_ae
      filter_upwards [] with x
      ring
    · apply Integrable.of_bound (hF.mul ((hU β).1.comp hkeep)).aestronglyMeasurable (K₀*K)
      filter_upwards [] with x
      change ‖F x * U β (keep x)‖ ≤ K₀*K
      rw [norm_mul]
      exact mul_le_mul (hF₀ x) (hK _) (norm_nonneg _) ((norm_nonneg _).trans (hF₀ x))
  have he (x : Y) : F x = potential
      (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1) := by
    unfold F potential referenceUV_sourcePairDisplacement referenceUV_appendedSourcePositions
    exact congrArg v (Prod.ext (AddCircle.coe_sub L _ _) (AddCircle.coe_sub L _ _))
  have h := referenceUV_torusRestoredCoefficient_pair_markedSourcePotential (r := r) L hL M h n
    v hv hev χ φ hφ hb u j P potential hp
  dsimp only at h
  change (∑ β, ∫ᵛ x, potential
      (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1) *
      U β (keep x) ∂[B; H β]) =
     ((r.factorial : ℂ)*((q+2).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
       (∫ z : T × T, potential z • K z) at h
  simp_rw [← he] at h
  change (∑ β, ∫ᵛ x, U β x ∂[B; referenceUV_restoredLabeledSourceTrace L v (H β)]) = _
  simp_rw [hsingle]
  rw [← Finset.mul_sum, h, ← mul_assoc]
  exact congrArg (fun z : ℂ => z * (monomialBasis d).coord u (∫ z : T × T, potential z • K z))
    (labeledTrace_factorial r q)

end TiltedIsing.Impl.RG

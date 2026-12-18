-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourceTests
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Reading one marked source insertion of the restored family -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The restored coefficient tested at one marked source equals the
integrated cumulant with the corresponding pointwise source density. -/
theorem referenceUV_torusRestoredCoefficient_pair_oneMarkedSource
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (ψ : ReferenceUVSquareTorus L → ℂ) (hψ : Continuous ψ)
    (hψb : ∀ z, ‖ψ z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
    let φ₀ := Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun (z : T) => gaussianCovarianceJointCumulant C (Function.update W mark (D ω z))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 1)))
    (∑ β, ∫ᵛ x, (ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1))) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
    ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T, ψ z • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q G
  let φ' : Fin (q+1) → ℝ × ℝ → ℂ := Fin.addCases φ (fun _ x => ψ (referenceUV_toSquareTorus L x))
  have hcL : Continuous (referenceUV_toSquareTorus L) :=
    ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)
  have hφ' (i : Fin (q+1)) : Continuous (φ' i) := by
    refine Fin.addCases (motive := fun i => Continuous (φ' i)) ?_ ?_ i
    · intro i; simpa [φ'] using hφ i
    · intro i; simpa [φ', Function.comp_def] using hψ.comp hcL
  have hb' (i : Fin (q+1)) (x : ℝ × ℝ) : ‖φ' i x‖ ≤ 1 := by
    refine Fin.addCases (motive := fun i => ‖φ' i x‖ ≤ 1) ?_ ?_ i
    · intro i; simpa [φ'] using hb i x
    · intro i; simpa [φ'] using hψb (referenceUV_toSquareTorus L x)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htests (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ'
      (fun i => (hφ' i).measurable) hb'
  haveI : Nonempty (Fin (r+(q+1))) := ⟨⟨0,by omega⟩⟩
  have hRead := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant (r := r)
    L hL M h n v hv χ' φ' hφ' u j P (fun β => (htests β).1) (fun β => (htests β).2)
  let Z (i : Fin (r+(q+1))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x ∂μ i)
  let V := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let F : Algebra V →L[ℂ] GaussianExternalAlgebra V d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hmark : Z mark = ∫ z : T, ψ z • D ω z := by
    unfold Z mark
    rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ' (fun i => (hφ' i).measurable)]
    let A (z : T) := ψ z • referenceUV_densityOnTorus L hL M ω z
    have hA : Continuous A := (hψ).smul (referenceUV_densityOnTorus_continuous L hL M _)
    have hi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq (z : T) : φ' (Fin.natAdd q (0 : Fin 1)) (referenceUV_squareCellLift L z) •
        referenceUV_densityOnTorus L hL M (χ' (Fin.natAdd q (0 : Fin 1))) z = A z := by
      simp only [φ', χ', A, Fin.addCases_right, referenceUV_squareCellLift_quotient]
    simp_rw [hEq]
    change F (∫ z : T, A z) = _
    rw [← F.integral_comp_comm hi]
    simp only [Function.comp_def, A, map_smul, F, D, LinearMap.coe_toContinuousLinearMap,
      AlgHom.toLinearMap_apply]
    rfl
  have hOther (i : Fin (r+(q+1))) (hi : i ≠ mark) : Z i = W i := by
    let e : Fin r ⊕ Fin (q+1) ≃ Fin (r+(q+1)) := finSumFinEquiv
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases a with a | a
    · unfold Z W e
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ' a,
        referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ₀ a]
    · refine Fin.addCases (motive := fun a => e (.inr a) ≠ mark →
          Z (e (.inr a)) = W (e (.inr a))) ?_ ?_ a hi
      · intro b _
        unfold Z W e
        have hφ₀ (i : Fin (q+1)) : Measurable (φ₀ i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ₀ i)) ?_ ?_ i
          · intro i; simpa [φ₀] using (hφ i).measurable
          · intro i; simp [φ₀]
        rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ' (fun i => (hφ' i).measurable),
          referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ₀ hφ₀]
        simp only [φ', φ₀, Fin.addCases_left]
      · intro b hi
        fin_cases b
        exact (hi rfl).elim
  have hZ : Z = Function.update W mark (∫ z : T, ψ z • D ω z) := by
    funext i
    by_cases hi : i = mark
    · subst i
      rw [Function.update_self]
      exact hmark
    · rw [Function.update_of_ne hi]
      exact hOther i hi
  have hD : Continuous (D ω) :=
    F.continuous.comp (referenceUV_densityOnTorus_continuous L hL M ω)
  have hi : Integrable (fun z : T => ψ z • D ω z) :=
    (hψ.smul hD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F₀ := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C)
    (V := Fin (r+(q+1)))
  let J := (F₀.toLinearMap W mark).toContinuousLinearMap
  have hJ (A : GaussianExternalAlgebra V d) :
      J A = gaussianCovarianceJointCumulant C (Function.update W mark A) :=
    firstSourceCumulantMultilinear_gaussian _ _
  have hk : gaussianCovarianceJointCumulant C (Function.update W mark (∫ z : T, ψ z • D ω z)) =
      ∫ z : T, ψ z • K z := by
    rw [← hJ, ← J.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [] with z
    change J (ψ z • D ω z) = ψ z • K z
    rw [map_smul, hJ]
  dsimp only at hRead
  change (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ' x
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
      ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C Z) at hRead
  rw [hZ, hk] at hRead
  refine Eq.trans ?_ hRead
  refine Finset.sum_congr rfl fun β _ => ?_
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  simpa only [Fin.prod_univ_one] using
    (referenceUV_exteriorCoefficientTest_appendSources L u β Q φ (fun _ : Fin 1 => ψ) x).symm

end TiltedIsing.Impl.RG

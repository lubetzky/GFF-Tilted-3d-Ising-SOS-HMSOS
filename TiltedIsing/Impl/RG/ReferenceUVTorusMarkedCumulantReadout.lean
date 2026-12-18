-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourceTests
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Reading the two marked source insertions of the restored family -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem cumulant_twoMarked_smul
    {n d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ) (W : V → GaussianExternalAlgebra n d)
    (p m : V) (hpm : p ≠ m) (A B : GaussianExternalAlgebra n d) (a b : ℂ) :
    gaussianCovarianceJointCumulant C (Function.update (Function.update W p (a • A)) m (b • B)) =
      (a*b) • gaussianCovarianceJointCumulant C (Function.update (Function.update W p A) m B) := by
  classical
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := V)
  rw [← firstSourceCumulantMultilinear_gaussian, ← firstSourceCumulantMultilinear_gaussian]
  change F _ = (a*b) • F _
  have h (X Y : GaussianExternalAlgebra n d) :
      Function.update (Function.update W p X) m Y = Function.update (Function.update W m Y) p X :=
    Function.update_comm hpm X Y W
  calc
    _ = (F.toLinearMap (Function.update W p (a • A)) m) (b • B) := rfl
    _ = b • F (Function.update (Function.update W p (a • A)) m B) := map_smul _ _ _
    _ = b • (F.toLinearMap (Function.update W m B) p) (a • A) := by rw [h]; rfl
    _ = b • (a • F (Function.update (Function.update W m B) p A)) := by rw [map_smul]; rfl
    _ = _ := by rw [← h, smul_smul, mul_comm b a]

set_option backward.isDefEq.respectTransparency false in
/-- The actual restored coefficient tested in both appended source
positions equals the independent integral of the corresponding two
pointwise density insertions. The outgoing fermion test is an
exterior coefficient, so its sign is fixed before this readout. -/
theorem referenceUV_torusRestoredCoefficient_pair_twoMarkedSources_of_colors
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, (ψ 0 z.1 * ψ 1 z.2) • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q G
  let φ' : Fin (q+2) → ℝ × ℝ → ℂ := Fin.addCases φ (fun i x => ψ i (referenceUV_toSquareTorus L x))
  have hcL : Continuous (referenceUV_toSquareTorus L) :=
    ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)
  have hφ' (i : Fin (q+2)) : Continuous (φ' i) := by
    refine Fin.addCases (motive := fun i => Continuous (φ' i)) ?_ ?_ i
    · intro i; simpa [φ'] using hφ i
    · intro i; simpa [φ', Function.comp_def] using (hψ i).comp hcL
  have hb' (i : Fin (q+2)) (x : ℝ × ℝ) : ‖φ' i x‖ ≤ 1 := by
    refine Fin.addCases (motive := fun i => ‖φ' i x‖ ≤ 1) ?_ ?_ i
    · intro i; simpa [φ'] using hb i x
    · intro i; simpa [φ'] using hψb i (referenceUV_toSquareTorus L x)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htests (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ'
      (fun i => (hφ' i).measurable) hb'
  haveI : Nonempty (Fin (r+(q+2))) := ⟨⟨0,by omega⟩⟩
  have hRead := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant (r := r)
    L hL M h n v hv χ' φ' hφ' u j P (fun β => (htests β).1) (fun β => (htests β).2)
  let Z (i : Fin (r+(q+2))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x ∂μ i)
  let V := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let F : Algebra V →L[ℂ] GaussianExternalAlgebra V d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hmark (i : Fin 2) : Z (mark i) =
      ∫ z : T, ψ i z • D (colors i) z := by
    unfold Z mark
    rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ' (fun i => (hφ' i).measurable)]
    let A (z : T) := ψ i z • referenceUV_densityOnTorus L hL M (colors i) z
    have hA : Continuous A := (hψ i).smul (referenceUV_densityOnTorus_continuous L hL M _)
    have hi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq (z : T) : φ' (Fin.natAdd q i) (referenceUV_squareCellLift L z) •
        referenceUV_densityOnTorus L hL M (χ' (Fin.natAdd q i)) z = A z := by
      simp only [φ', χ', A, Fin.addCases_right, referenceUV_squareCellLift_quotient]
    simp_rw [hEq]
    change F (∫ z : T, A z) = _
    rw [← F.integral_comp_comm hi]
    simp only [Function.comp_def, A, map_smul, F, D, LinearMap.coe_toContinuousLinearMap,
      AlgHom.toLinearMap_apply]
    rfl
  have hne : mark 0 ≠ mark 1 := by
    intro he
    unfold mark at he
    have hh := Sum.inr.inj (finSumFinEquiv.injective he)
    have he := congrArg Fin.val hh
    change q+0 = q+1 at he
    omega
  have hOther (i : Fin (r+(q+2))) (h₀ : i ≠ mark 0) (h₁ : i ≠ mark 1) : Z i = W i := by
    let e : Fin r ⊕ Fin (q+2) ≃ Fin (r+(q+2)) := finSumFinEquiv
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases a with a | a
    · unfold Z W e
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ' a,
        referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ' φ₀ a]
    · refine Fin.addCases (motive := fun a => e (.inr a) ≠ mark 0 → e (.inr a) ≠ mark 1 →
          Z (e (.inr a)) = W (e (.inr a))) ?_ ?_ a h₀ h₁
      · intro b _ _
        unfold Z W e
        have hφ₀ (i : Fin (q+2)) : Measurable (φ₀ i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ₀ i)) ?_ ?_ i
          · intro i; simpa [φ₀] using (hφ i).measurable
          · intro i; simp [φ₀]
        rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ' (fun i => (hφ' i).measurable),
          referenceUV_bareSpatialVertex_integral_source (r := r) L hL M v χ' φ₀ hφ₀]
        simp only [φ', φ₀, Fin.addCases_left]
      · intro b h₀ h₁
        fin_cases b
        · exact (h₀ rfl).elim
        · exact (h₁ rfl).elim
  have hZ :
      Z = Function.update (Function.update W (mark 0) (∫ z : T, ψ 0 z • D (colors 0) z))
        (mark 1) (∫ z : T, ψ 1 z • D (colors 1) z) := by
    funext i
    by_cases h₁ : i = mark 1
    · subst i
      simp only [Function.update_self]
      simpa using hmark 1
    · rw [Function.update_of_ne h₁]
      by_cases h₀ : i = mark 0
      · subst i
        simp only [Function.update_self]
        simpa using hmark 0
      · rw [Function.update_of_ne h₀]
        exact hOther i h₀ h₁
  have hD (ω : Bool) : Continuous (D ω) :=
    F.continuous.comp (referenceUV_densityOnTorus_continuous L hL M ω)
  have hk := referenceUV_gaussianCumulant_integral_twoMarked volume volume C W
    (mark 0) (mark 1) hne (fun z : T => ψ 0 z • D (colors 0) z) (fun z : T => ψ 1 z • D (colors 1) z)
    ((hψ 0).smul (hD (colors 0))) ((hψ 1).smul (hD (colors 1)))
  dsimp only at hRead hk
  change (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ' x
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
      ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C Z) at hRead
  rw [hZ, hk] at hRead
  simp_rw [cumulant_twoMarked_smul C W _ _ hne] at hRead
  refine Eq.trans ?_ hRead
  refine Finset.sum_congr rfl fun β _ => ?_
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  exact (referenceUV_exteriorCoefficientTest_appendSources L u β Q φ ψ x).symm

set_option backward.isDefEq.respectTransparency false in
/-- The two-mark readout for the opposite chiralities of the interaction. -/
theorem referenceUV_torusRestoredCoefficient_pair_twoMarkedSources
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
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
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, (ψ 0 z.1 * ψ 1 z.2) • K z) :=
  referenceUV_torusRestoredCoefficient_pair_twoMarkedSources_of_colors (r := r) L hL M h n v hv hev χ φ hφ hb u j P
    (fun i => decide (i = 0)) ψ hψ hψb

end TiltedIsing.Impl.RG

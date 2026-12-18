-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceVanishing
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedBlocks
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.RG.ReferenceUVTorusMarkedScalarVanishing
import TiltedIsing.Impl.RG.ReferenceUVTorusSingleMarkedReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # Pointwise source cancellation for the actual transported covariance -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The full-cell coupling and source coefficient, in arbitrary
continuous separated source tests, is the full-label Gaussian
cumulant with its coupling and source factorials. -/
theorem nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let V := referenceUV_bareSpatialVertex L hL ambient v χ φ
    let X := fun i => ∫ z, V i z ∂μ i
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ K : ℝ, ∀ y, ‖T α y‖ ≤ K) →
    (∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i))) := by
  intro m μ V X C Q T hT hK
  let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
  let heven (i : Fin (r+q)) : GrassmannEven (X i) := (H i).2

  have hp := nativeUVC3TopFormalLog_coord_eq_restoredPairings (r := r)
    L hL top h M ambient hh hambient v hv χ φ hφ u j P hT hK
  have hc := nativeUVFormalLog_coeff_labels_eq_cumulant C P
    (fun i => ⟨X i, heven i⟩) (Finset.univ : Finset (Fin (r+q)))
  let U := (Finset.univ : Finset (Fin (r+q)))
  let E : U ≃ Fin (r+q) := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
  have he := referenceUV_gaussianCovarianceJointCumulant_equiv C
    (fun i => referenceUV_externalSubstitution P (X i))
    (fun i j => ((heven i).commute (X j)).map (referenceUV_externalSubstitution P)) E
  exact hp.symm.trans (congrArg (fun z : Algebra d => ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
    (monomialBasis d).coord u z) (hc.trans he))

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_eq_bareCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let V := referenceUV_bareSpatialVertex L hL (M+1) v χ φ
    let X := fun i => ∫ z, V i z ∂μ i
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ K : ℝ, ∀ y, ‖T α y‖ ≤ K) →
    (∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (X i))) :=
  nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv χ φ hφ u j P

/-- The restored coefficient tested at one marked source equals the
integrated cumulant with the corresponding pointwise source density. -/
theorem nativeUVC3TopFullCoefficient_pair_oneMarkedSource_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (ψ : ReferenceUVSquareTorus L → ℂ) (hψ : Continuous ψ)
    (hψb : ∀ z, ‖ψ z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
    let φ₀ := Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T) => gaussianCovarianceJointCumulant C (Function.update W mark (D ω z))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 1)))
    (∑ β, ∫ᵛ x, (ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1))) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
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
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htests (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ'
      (fun i => (hφ' i).measurable) hb'
  haveI : Nonempty (Fin (r+(q+1))) := ⟨⟨0,by omega⟩⟩
  have hRead := nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on (r := r)
    L hL top h M ambient hh hambient v hv χ' φ' hφ' u j P (fun β => (htests β).1) (fun β => (htests β).2)
  let Z (i : Fin (r+(q+1))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ' i x ∂μ i)
  let V := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra V) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra V d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra V) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra V d) := algebraContinuousSMul _
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  let F : Algebra V →L[ℂ] GaussianExternalAlgebra V d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hmark : Z mark = ∫ z : T, ψ z • D ω z := by
    unfold Z mark
    rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ' (fun i => (hφ' i).measurable)]
    let A (z : T) := ψ z • referenceUV_densityOnTorus L hL ambient ω z
    have hA : Continuous A := (hψ).smul (referenceUV_densityOnTorus_continuous L hL ambient _)
    have hi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq (z : T) : φ' (Fin.natAdd q (0 : Fin 1)) (referenceUV_squareCellLift L z) •
        referenceUV_densityOnTorus L hL ambient (χ' (Fin.natAdd q (0 : Fin 1))) z = A z := by
      simp only [φ', χ', A, Fin.addCases_right, referenceUV_squareCellLift_quotient]
    simp_rw [hEq]
    change F (∫ z : T, A z) = _
    refine (F.integral_comp_comm hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [] with z
    exact F.map_smul (ψ z) (referenceUV_densityOnTorus L hL ambient ω z)
  have hOther (i : Fin (r+(q+1))) (hi : i ≠ mark) : Z i = W i := by
    let e : Fin r ⊕ Fin (q+1) ≃ Fin (r+(q+1)) := finSumFinEquiv
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases a with a | a
    · unfold Z W e
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ' φ' a,
        referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ' φ₀ a]
    · refine Fin.addCases (motive := fun a => e (.inr a) ≠ mark →
          Z (e (.inr a)) = W (e (.inr a))) ?_ ?_ a hi
      · intro b _
        unfold Z W e
        have hφ₀ (i : Fin (q+1)) : Measurable (φ₀ i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ₀ i)) ?_ ?_ i
          · intro i; simpa [φ₀] using (hφ i).measurable
          · intro i; simp [φ₀]
        rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ' (fun i => (hφ' i).measurable),
          referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ₀ hφ₀]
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
    F.continuous.comp (referenceUV_densityOnTorus_continuous L hL ambient ω)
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
    rw [← hJ]
    refine (J.integral_comp_comm hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [] with z
    change J (ψ z • D ω z) = ψ z • K z
    rw [map_smul, hJ]
  dsimp only at hRead
  change (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ' x
    ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
      ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C Z) at hRead
  rw [hZ, hk] at hRead
  refine Eq.trans ?_ hRead
  refine Finset.sum_congr rfl fun β _ => ?_
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  simpa only [Fin.prod_univ_one] using
    (referenceUV_exteriorCoefficientTest_appendSources L u β Q φ (fun _ : Fin 1 => ψ) x).symm

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_oneMarkedSource_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_oneMarkedSource
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (ψ : ReferenceUVSquareTorus L → ℂ) (hψ : Continuous ψ)
    (hψb : ∀ z, ‖ψ z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
    let φ₀ := Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T) => gaussianCovarianceJointCumulant C (Function.update W mark (D ω z))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 1)))
    (∑ β, ∫ᵛ x, (ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1))) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T, ψ z • K z) :=
  nativeUVC3TopFullCoefficient_pair_oneMarkedSource_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P ω ψ hψ hψb

/-- The scalar exterior component of a single pointwise marked
source is zero. This is the (W_{0,1}) cancellation needed before
forming the product part of the coupling derivative. -/
theorem nativeUVC3TopMarkedOneSource_scalar_eq_zero_on
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    let T := ReferenceUVSquareTorus L
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω)
    let φ := Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(0+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (0+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ φ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := 0+1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
    let D := fun z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun z : T => gaussianCovarianceJointCumulant C (Function.update W mark (D z))
    ∀ z : T, (monomialBasis d).coord ∅ (K z) = 0 := by
  classical
  intro T χ φ C m μ W mark D K
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n d) := algebraContinuousSMul _
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  let read := ((monomialBasis d).coord ∅).toContinuousLinearMap
  let s (z : T) := read (K z)
  have hD : Continuous D := (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
    (referenceUV_densityOnTorus_continuous L hL ambient ω)
  have hK : Continuous K := by
    unfold K
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    by_cases h : i = mark
    · subst i
      simpa using hD
    · simpa only [Function.update_of_ne h] using (continuous_const : Continuous fun _ : T => W i)
  have hs : Continuous s := read.continuous.comp hK
  have h₀ : referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 = 0 := by
    let Z : VectorMeasure ((Fin 0 ⊕ Fin 1) → ℝ × ℝ) ℂ := 0
    haveI : IsFiniteMeasure Z.variation := ⟨by simp [Z]⟩
    have h := referenceUV_restoreCoefficient_add L Z Z
    change referenceUV_restoreCoefficient (f := 0) (q := 1) L (0+0) =
      referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 +
        referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 at h
    rw [zero_add] at h
    exact add_left_cancel (show referenceUV_restoreCoefficient L 0 + 0 =
      referenceUV_restoreCoefficient (f := 0) (q := 1) L 0 +
        referenceUV_restoreCoefficient L 0 from (add_zero _).trans h) |>.symm
  haveI : Nonempty (Fin (r+1)) := ⟨⟨0, by omega⟩⟩
  have hW (β : Fin 0 → Bool × Bool) :
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (.inr 0) = 0 := by
    unfold nativeUVC3TopFullCoefficient referenceUV_symmetrizeCoefficient
    simp only [nativeUVC3TopFullOrderedCoefficient_eq_restoreCoefficient L hL v hv,
      nativeUVC3TopOrderedCoefficient_oneSourceScalar_eq_zero L hL v hv hev, h₀,
      VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]
  have h (ψ : T → ℂ) (hψ : Continuous ψ) (hb : ∀ z, ‖ψ z‖ ≤ 1) : (∫ z, ψ z*s z) = 0 := by
    have H := nativeUVC3TopFullCoefficient_pair_oneMarkedSource_on (r := r) L hL top h M ambient hh hambient
      v hv hev (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (∅ : Finset (Fin (2*d))) (.inr 0) P ω ψ hψ hb
    dsimp only at H
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x,
      ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1)) *
        referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q
          (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun i : Fin 0 ⊕ Fin 0 => x (i.map id (Fin.castAdd 1)))
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (Sum.inr 0)]) =
      ((r.factorial : ℂ)*((0+1).factorial : ℂ))⁻¹ * read (∫ z : T, ψ z • K z) at H
    simp only [hW, VectorMeasure.integral_zero_vectorMeasure, Finset.sum_const_zero] at H
    have hr : ((r.factorial : ℂ)*((0+1).factorial : ℂ))⁻¹ ≠ 0 := by
      apply inv_ne_zero
      exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
        (by exact_mod_cast Nat.factorial_ne_zero (0+1))
    have hzero := (mul_eq_zero.mp H.symm).resolve_left hr
    have hi : Integrable (fun z : T => ψ z • K z) :=
      (hψ.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntegral := (read.integral_comp_comm hi).trans hzero
    refine Eq.trans (integral_congr_ae ?_) hIntegral
    filter_upwards [] with z
    exact (read.map_smul (ψ z) (K z)).symm
  exact fun z => congrFun (continuous_eq_zero_of_boundedComplexTests s hs h) z

/-- Specialization of `nativeUVC3TopMarkedOneSource_scalar_eq_zero_on` to the transported band's carrier. -/
theorem nativeUVC3TopMarkedOneSource_scalar_eq_zero
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    let T := ReferenceUVSquareTorus L
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω)
    let φ := Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(0+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (0+1) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ φ i x ∂μ i)
    let mark := (finSumFinEquiv (m := r) (n := 0+1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
    let D := fun z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun z : T => gaussianCovarianceJointCumulant C (Function.update W mark (D z))
    ∀ z : T, (monomialBasis d).coord ∅ (K z) = 0 :=
  nativeUVC3TopMarkedOneSource_scalar_eq_zero_on
    r L hL top h M (M+1) hh le_rfl v hv hev P ω

end TiltedIsing.Impl.Reference

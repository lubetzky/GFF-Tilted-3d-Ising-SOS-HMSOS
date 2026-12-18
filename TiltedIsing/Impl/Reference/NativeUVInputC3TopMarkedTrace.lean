-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import all TiltedIsing.Impl.RG.ReferenceUVTorusMarkedCumulantReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTraceReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedSourcePotential
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Two distinguished source positions of the transported C.3 coefficient -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual restored coefficient tested in both appended source
positions equals the independent integral of the corresponding two
pointwise density insertions. The outgoing fermion test is an
exterior coefficient, so its sign is fixed before this readout. -/
theorem nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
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
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htests (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ'
      (fun i => (hφ' i).measurable) hb'
  haveI : Nonempty (Fin (r+(q+2))) := ⟨⟨0,by omega⟩⟩
  have hRead := nativeUVC3TopFullCoefficient_pair_eq_bareCumulant_on (r := r)
    L hL top h M ambient hh hambient v hv χ' φ' hφ' u j P (fun β => (htests β).1) (fun β => (htests β).2)
  let Z (i : Fin (r+(q+2))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ' i x ∂μ i)
  let V := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra V) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra V d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra V) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra V d) := algebraContinuousSMul _
  let F : Algebra V →L[ℂ] GaussianExternalAlgebra V d :=
    (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
  have hmark (i : Fin 2) : Z (mark i) =
      ∫ z : T, ψ i z • D (colors i) z := by
    unfold Z mark
    rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ' (fun i => (hφ' i).measurable)]
    let A (z : T) := ψ i z • referenceUV_densityOnTorus L hL ambient (colors i) z
    have hA : Continuous A := (hψ i).smul (referenceUV_densityOnTorus_continuous L hL ambient _)
    have hi : Integrable A := hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hEq (z : T) : φ' (Fin.natAdd q i) (referenceUV_squareCellLift L z) •
        referenceUV_densityOnTorus L hL ambient (χ' (Fin.natAdd q i)) z = A z := by
      simp only [φ', χ', A, Fin.addCases_right, referenceUV_squareCellLift_quotient]
    simp_rw [hEq]
    change F (∫ z : T, A z) = _
    refine (F.integral_comp_comm hi).symm.trans ?_
    apply integral_congr_ae
    filter_upwards [] with z
    exact F.map_smul (ψ i z) (referenceUV_densityOnTorus L hL ambient (colors i) z)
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
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ' φ' a,
        referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ' φ₀ a]
    · refine Fin.addCases (motive := fun a => e (.inr a) ≠ mark 0 → e (.inr a) ≠ mark 1 →
          Z (e (.inr a)) = W (e (.inr a))) ?_ ?_ a h₀ h₁
      · intro b _ _
        unfold Z W e
        have hφ₀ (i : Fin (q+2)) : Measurable (φ₀ i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ₀ i)) ?_ ?_ i
          · intro i; simpa [φ₀] using (hφ i).measurable
          · intro i; simp [φ₀]
        rw [referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ' (fun i => (hφ' i).measurable),
          referenceUV_bareSpatialVertex_integral_source (r := r) L hL ambient v χ' φ₀ hφ₀]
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
    F.continuous.comp (referenceUV_densityOnTorus_continuous L hL ambient ω)
  have hk := referenceUV_gaussianCumulant_integral_twoMarked volume volume C W
    (mark 0) (mark 1) hne (fun z : T => ψ 0 z • D (colors 0) z) (fun z : T => ψ 1 z • D (colors 1) z)
    ((hψ 0).smul (hD (colors 0))) ((hψ 1).smul (hD (colors 1)))
  dsimp only at hRead hk
  change (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ' x
    ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
      ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ * (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant C Z) at hRead
  rw [hZ, hk] at hRead
  simp_rw [cumulant_twoMarked_smul C W _ _ hne] at hRead
  refine Eq.trans ?_ hRead
  refine Finset.sum_congr rfl fun β _ => ?_
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with x
  exact (referenceUV_exteriorCoefficientTest_appendSources L u β Q φ ψ x).symm

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, (ψ 0 z.1 * ψ 1 z.2) • K z) :=
  nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P colors ψ hψ hψb

/-- The two-mark readout for the opposite chiralities of the interaction. -/
theorem nativeUVC3TopFullCoefficient_pair_twoMarkedSources_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, (ψ 0 z.1 * ψ 1 z.2) • K z) :=
  nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors_on (r := r) L hL top h M ambient hh hambient v hv hev χ φ hφ hb u j P
    (fun i => decide (i = 0)) ψ hψ hψb

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_twoMarkedSources_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_twoMarkedSources
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (ψ : Fin 2 → ReferenceUVSquareTorus L → ℂ) (hψ : ∀ i, Continuous (ψ i))
    (hψb : ∀ i z, ‖ψ i z‖ ≤ 1) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (∏ i, ψ i (referenceUV_appendedSourcePositions L x i)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, (ψ 0 z.1 * ψ 1 z.2) • K z) :=
  nativeUVC3TopFullCoefficient_pair_twoMarkedSources_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P ψ hψ hψb

/-- Testing the actual two marked sources with a joint potential is
the positionwise two-density cumulant integrated with that potential.
The marked marginal is determined by separated bounded source tests. -/
theorem nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q G
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra n) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra n) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra n d) := algebraContinuousSMul _
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  let A := Fin u.card → Bool × Bool
  let X := (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let H (β : A) := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  let c := ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹
  let parse (z : Fin 2 → T) : T × T := (z 0,z 1)
  let F (z : Fin 2 → T) := c * read (K (parse z))
  let marks := referenceUV_appendedSourcePositions (f := u.card) (q := q) (k := 2) L
  have hparse : Continuous parse := (continuous_apply _).prodMk (continuous_apply _)
  have hm := referenceUV_appendedSourcePositions_measurable (f := u.card) (q := q) (k := 2) L
  let pot (z : Fin 2 → T) := w (parse z)
  have hPot : Continuous pot := hw.comp hparse
  obtain ⟨K₀,hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hbound (z : Fin 2 → T) : ‖pot z‖ ≤ K₀ := hK₀ _ (Set.mem_univ _)
  haveI (β : A) : IsFiniteMeasure (H β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ' β j
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have hG (β : A) : (H β).Integrable (G β) := by
    have h := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
    obtain ⟨K,hK⟩ := h.2
    let keep (x : X) (i : Fin u.card ⊕ Fin q) := x (i.map id (Fin.castAdd 2))
    have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
    exact Integrable.of_bound (h.1.comp hkeep).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK (keep x))
  have hD (ω : Bool) : Continuous (D ω) :=
    (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
      (referenceUV_densityOnTorus_continuous L hL ambient ω)
  have hK : Continuous K := by
    unfold K
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    by_cases h₁ : i = mark 1
    · subst i
      simp only [Function.update_self]
      exact (hD (colors 1)).comp continuous_snd
    · simp only [Function.update_of_ne h₁]
      by_cases h₀ : i = mark 0
      · subst i
        simp only [Function.update_self]
        exact (hD (colors 0)).comp continuous_fst
      · simpa only [Function.update_of_ne h₀] using
          (continuous_const : Continuous fun _ : T × T => W i)
  have hF : Integrable F := ((read.continuous.comp (hK.comp hparse)).const_mul c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have integrate (U : T × T → ℂ) (hU : Continuous U) :
      (∫ z : Fin 2 → T, U (parse z) * F z) =
        c * read (∫ z : T × T, U z • K z) := by
    have hi : Integrable (fun z : T × T => U z • K z) :=
      (hU.smul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ z : T × T, U z * (c * read (K z)) :=
        (volume_preserving_finTwoArrow (α := T)).integral_comp' _
      _ = ∫ z : T × T, c * read (U z • K z) := by
        apply integral_congr_ae
        filter_upwards [] with z
        rw [read.map_smul, smul_eq_mul]
        ring
      _ = c * read (∫ z : T × T, U z • K z) :=
        (integral_const_mul _ _).trans (congrArg (c * ·) (read.integral_comp_comm hi))
  have hprod (φm : Fin 2 → T → ℝ) (hφm : ∀ i, Continuous (φm i))
      (hbm : ∀ i z, 0 ≤ φm i z ∧ φm i z ≤ 1) :
      (∑ a, ∫ᵛ x, ((∏ i, φm i (marks x i) : ℝ) : ℂ) * G a x ∂[B; H a]) =
      ∫ z : Fin 2 → T, ((∏ i, φm i (z i) : ℝ) : ℂ) * F z := by
    let ψ (i : Fin 2) (z : T) := (φm i z : ℂ)
    have hψ (i : Fin 2) : Continuous (ψ i) := Complex.continuous_ofReal.comp (hφm i)
    have hbψ (i : Fin 2) (z : T) : ‖ψ i z‖ ≤ 1 := by
      simp [ψ, Real.norm_eq_abs, abs_of_nonneg (hbm i z).1, (hbm i z).2]
    let U (z : T × T) := ψ 0 z.1 * ψ 1 z.2
    have hU : Continuous U := ((hψ 0).comp continuous_fst).mul ((hψ 1).comp continuous_snd)
    have h := nativeUVC3TopFullCoefficient_pair_twoMarkedSources_of_colors_on (r := r) L hL top h M ambient hh hambient v hv hev
      χ φ hφ hb u j P colors ψ hψ hbψ
    dsimp only at h
    have h' := integrate U hU
    simp only [Fin.prod_univ_two, Complex.ofReal_mul] at h ⊢
    change _ = c * read (∫ z : T × T, U z • K z) at h
    exact h.trans h'.symm
  exact (referenceUV_sum_pair_markedDensity_of_productTests H volume F hF marks hm G hG hprod pot
    hPot.measurable K₀ hbound).trans (integrate w hw)

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (colors : Fin 2 → Bool)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ colors
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D (colors 0) z.1)) (mark 1) (D (colors 1) z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) :=
  nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P colors w hw

/-- The joint spatial readout for the opposite chiralities of the interaction. -/
theorem nativeUVC3TopFullCoefficient_pair_markedSourcePotential_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) :=
  nativeUVC3TopFullCoefficient_pair_markedSourcePotential_of_colors_on (r := r) L hL top h M ambient hh hambient v hv hev χ φ hφ hb u j P
    (fun i => decide (i = 0)) w hw

/-- Specialization of `nativeUVC3TopFullCoefficient_pair_markedSourcePotential_on` to the transported band's carrier. -/
theorem nativeUVC3TopFullCoefficient_pair_markedSourcePotential
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    (w : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L → ℂ) (hw : Continuous w) :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    let G := fun β (x : (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ) =>
      referenceUV_exteriorCoefficientTest u β Q φ (fun i : Fin u.card ⊕ Fin q =>
        x (i.map id (Fin.castAdd 2)))
    (∑ β, ∫ᵛ x, (w (referenceUV_appendedSourcePositions L x 0, referenceUV_appendedSourcePositions L x 1)) * G β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j]) =
    ((r.factorial : ℂ) * ((q+2).factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, w z • K z) :=
  nativeUVC3TopFullCoefficient_pair_markedSourcePotential_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P w hw

/-- The pinned trace's uncentered representative has the exact
coupling and surviving-source factorials when paired with an exterior
test. The two marked point densities are integrated against (v). -/
theorem nativeUVC3TopRestoredLabeledSourceTrace_pair_on
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j)]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, v (z.1-z.2) • K z) := by
  classical
  intro T χ' φ₀ C m μ W mark D K Q
  let A := Fin u.card → Bool × Bool
  let Y := (Fin u.card ⊕ Fin (q+2)) → ℝ × ℝ
  let X := (Fin u.card ⊕ Fin q) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let H (β : A) := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j
  let keep (x : Y) : X := x ∘ referenceUV_keepSourcePair
  let F (x : Y) := v (referenceUV_sourcePairDisplacement L x)
  let c := (((q+2)*(q+1) : ℕ) : ℂ)
  let U (β : A) := referenceUV_exteriorCoefficientTest u β Q φ
  let potential (z : T × T) := v (z.1-z.2)
  have hp : Continuous potential := hv.comp (continuous_fst.sub continuous_snd)
  obtain ⟨K₀,hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  haveI (β : A) : IsFiniteMeasure (H β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ' β j
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  have hF : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hF₀ (x : Y) : ‖F x‖ ≤ K₀ := hK₀ _ (Set.mem_univ _)
  have hI (β : A) : (H β).Integrable (fun x => c*F x) :=
    (Integrable.of_bound hF.aestronglyMeasurable K₀ (Filter.Eventually.of_forall hF₀)).const_mul c
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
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
  have h := nativeUVC3TopFullCoefficient_pair_markedSourcePotential_on (r := r) L hL top h M ambient hh hambient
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

/-- Specialization of `nativeUVC3TopRestoredLabeledSourceTrace_pair_on` to the transported band's carrier. -/
theorem nativeUVC3TopRestoredLabeledSourceTrace_pair
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+2))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL (M+1))) →ₗ[ℂ]
      GeneratorSpace d)
    :
    let T := ReferenceUVSquareTorus L
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let φ₀ := Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => (1 : ℂ))
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M (M+1)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+(q+2)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i => m
    let W := fun i => referenceUV_externalSubstitution P
      (∫ x, referenceUV_bareSpatialVertex L hL (M+1) v χ' φ₀ i x ∂μ i)
    let mark := fun i : Fin 2 => (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
    let D := fun ω z => referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL (M+1) ω z)
    let K := fun (z : T × T) => gaussianCovarianceJointCumulant C
      (Function.update (Function.update W (mark 0) (D true z.1)) (mark 1) (D false z.2))
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL (M+1) a.1 a.2 x)
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j)]) =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (∫ z : T × T, v (z.1-z.2) • K z) :=
  nativeUVC3TopRestoredLabeledSourceTrace_pair_on (r := r)
    L hL top h M (M+1) hh le_rfl v hv hev χ φ hφ hb u j P

end TiltedIsing.Impl.Reference

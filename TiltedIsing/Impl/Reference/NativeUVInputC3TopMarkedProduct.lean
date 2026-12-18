-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductExterior
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Marked products for the transported C.3 top band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The pointwise appended-source cumulant of the transported band, retaining
the ambient Fourier carrier independently of the upper cutoff. -/
@[expose] noncomputable def nativeUVC3TopOneMarkedCumulant
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation)
    (h : ℤ) (M ambient : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) : Algebra d :=
  let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
  let φ₀ := Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
  let W := fun i => referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ₀ i x ∂μ i)
  let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
  gaussianCovarianceJointCumulant C (Function.update W mark D)

/-- At fixed order each pointwise insertion depends continuously on its mark. -/
theorem nativeUVC3TopOneMarkedCumulant_continuous
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation)
    (h : ℤ) (M ambient : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    Continuous (nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v χ φ P ω) := by
  unfold nativeUVC3TopOneMarkedCumulant
  dsimp only
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  let k := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  letI domainAddGroup : IsTopologicalAddGroup (Algebra k) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI jointAddGroup : IsTopologicalAddGroup (GaussianExternalAlgebra k d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI domainSMul : ContinuousSMul ℂ (Algebra k) := algebraContinuousSMul _
  letI jointSMul : ContinuousSMul ℂ (GaussianExternalAlgebra k d) := algebraContinuousSMul _
  let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  by_cases hi : i = mark
  · subst i
    simp only [mark, Function.update_self]
    exact (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
      (referenceUV_densityOnTorus_continuous L hL ambient ω)
  · dsimp only [mark] at hi
    simp only [Function.update_of_ne hi]
    exact continuous_const

/-- A tested incoming coefficient has an explicit marginal on the
marked source. The sum over fermion words and the normalized cumulant
density agree as measures, including on the coincidence sets. -/
theorem nativeUVC3TopOneMarkedSource_marginal
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
    let mark := fun x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ =>
      referenceUV_toSquareTorus L (x (.inr (Fin.last q)))
    let F := nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v χ φ P ω
    let c := ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹
    (∑ β, ((nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j).withDensity
      (fun x => (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x))
      (ContinuousLinearMap.mul ℝ ℂ)).map mark) =
      (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ
        (fun z => c * (monomialBasis d).coord u (F z)) := by
  classical
  intro Q χ' mark F c
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  let X := (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ
  let W (β : Fin u.card → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β j
  let keep (x : X) (i : Fin u.card ⊕ Fin q) := x (i.map id (Fin.castAdd 1))
  let A (β : Fin u.card → Bool × Bool) (x : X) :=
    (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x)
  have hA (β : Fin u.card → Bool × Bool) (x : X) :
      A β x = referenceUV_exteriorCoefficientTest u β Q φ (keep x) := by
    simp only [A, keep, referenceUV_exteriorMarkedWord, referenceUV_exteriorCoefficientTest,
      map_smul, smul_eq_mul, Sum.map_inl, Sum.map_inr, id_eq]
  have hmark : Measurable mark := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let B := P.toContinuousLinearMap
    exact ⟨‖B‖*K, fun x => (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have (β : Fin u.card → Bool × Bool) : IsFiniteMeasure (W β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ' β j
  have hi β : (W β).Integrable (A β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb (W β)
  let B := ((monomialBasis d).coord u).toContinuousLinearMap
  have hF : Continuous F := nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v χ φ P ω
  have hF' : Integrable (fun z => c * B (F z)) :=
    (continuous_const.mul (B.continuous.comp hF)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∑ β, ((W β).withDensity (A β) (ContinuousLinearMap.mul ℝ ℂ)).map mark) =
    volume.withDensityᵥ (fun z => c * B (F z))
  apply referenceUV_markedMeasure_eq_density_of_tests W mark hmark A hi _ _ hF'
  intro t ht htb
  let ψ (z : ReferenceUVSquareTorus L) := (t z : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp ht
  have hψb (z : ReferenceUVSquareTorus L) : ‖ψ z‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (htb z).1]
    exact (htb z).2
  have H := nativeUVC3TopFullCoefficient_pair_oneMarkedSource_on (r := r)
    L hL top h M ambient hh hambient v hv hev χ φ hφ hb u j P ω ψ hψ hψb
  change (∑ β, ∫ᵛ x, ψ (referenceUV_appendedSourcePositions L x (0 : Fin 1)) * referenceUV_exteriorCoefficientTest u β Q φ (keep x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) =
    c * B (∫ z, ψ z • F z) at H
  have hm (x : X) : referenceUV_appendedSourcePositions L x (0 : Fin 1) = mark x := by
    unfold referenceUV_appendedSourcePositions mark
    rfl
  change (∑ β, ∫ᵛ x, ψ (mark x) * A β x
      ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) = _
  simp_rw [hm, ← hA] at H
  refine H.trans ?_
  have hInt : Integrable (fun z => ψ z • F z) :=
    (hψ.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (congrArg (c * ·) (B.integral_comp_comm hInt).symm).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  change c * B (ψ z • F z) = ψ z * (c * B (F z))
  rw [map_smul, smul_eq_mul]
  ring

/-- A product of two exterior coordinates of actual source kernels
has the joint-potential pairing of their two marked cumulants.
The normalization is the product of the two incoming factorials. -/
theorem nativeUVC3TopMarkedSourceProduct_pair_coords
    {r₁ r₂ q₁ q₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1)
    (u₁ u₂ : Finset (Fin (2*d)))
    (j₁ : Fin u₁.card ⊕ Fin (q₁+1)) (j₂ : Fin u₂.card ⊕ Fin (q₂+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ₁' := Fin.addCases χ₁ (fun _ : Fin 1 => true)
    let χ₂' := Fin.addCases χ₂ (fun _ : Fin 1 => false)
    let W₁ := fun β => nativeUVC3TopFullCoefficient (r := r₁) L hL v top h M χ₁' β j₁
    let W₂ := fun β => nativeUVC3TopFullCoefficient (r := r₂) L hL v top h M χ₂' β j₂
    let a₁ := fun (β : Fin u₁.card → Bool × Bool) x => (monomialBasis d).coord u₁ (referenceUV_exteriorMarkedWord β Q φ₁ x)
    let a₂ := fun (β : Fin u₂.card → Bool × Bool) x => (monomialBasis d).coord u₂ (referenceUV_exteriorMarkedWord β Q φ₂ x)
    let F := nativeUVC3TopOneMarkedCumulant (r := r₁) L hL top h M ambient v χ₁ φ₁ P true
    let G := nativeUVC3TopOneMarkedCumulant (r := r₂) L hL top h M ambient v χ₂ φ₂ P false
    let c₁ := ((r₁.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹
    let c₂ := ((r₂.factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹
    (∑ β₁, ∑ β₂, ∫ᵛ z, w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁))) -
                           referenceUV_toSquareTorus L (z.2 (.inr (Fin.last q₂)))) *
      (a₁ β₁ z.1 * a₂ β₂ z.2) ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, w (z.1-z.2) * ((c₁ * (monomialBasis d).coord u₁ (F z.1)) *
                                   (c₂ * (monomialBasis d).coord u₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ a₁ a₂ F G c₁ c₂
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  let X := (Fin u₁.card ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin u₂.card ⊕ Fin (q₂+1)) → ℝ × ℝ
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let v' (z : S × S) := w (z.1-z.2)
  let F' (z : S) := c₁ * (monomialBasis d).coord u₁ (F z)
  let G' (z : S) := c₂ * (monomialBasis d).coord u₂ (G z)
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hv' : Measurable v' := hw.measurable.comp (measurable_fst.sub measurable_snd)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hB (z : S × S) : ‖v' z‖ ≤ C := hC _ (Set.mem_univ _)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let D := P.toContinuousLinearMap
    exact ⟨‖D‖*K, fun x => (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have (β : Fin u₁.card → Bool × Bool) : IsFiniteMeasure (W₁ β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ₁' β j₁
  have (β : Fin u₂.card → Bool × Bool) : IsFiniteMeasure (W₂ β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ₂' β j₂
  have h₁ (β : Fin u₁.card → Bool × Bool) : (W₁ β).Integrable (a₁ β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u₁ β Q hQ hQB φ₁
      (fun i => (hφ₁ i).measurable) hb₁ (W₁ β)
  have h₂ (β : Fin u₂.card → Bool × Bool) : (W₂ β).Integrable (a₂ β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u₂ β Q hQ hQB φ₂
      (fun i => (hφ₂ i).measurable) hb₂ (W₂ β)
  have hF₀ : Continuous F := nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v χ₁ φ₁ P true
  have hG₀ : Continuous G := nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v χ₂ φ₂ P false
  have hF : Integrable F' :=
    (continuous_const.mul (((monomialBasis d).coord u₁).continuous_of_finiteDimensional.comp hF₀)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : Integrable G' :=
    (continuous_const.mul (((monomialBasis d).coord u₂).continuous_of_finiteDimensional.comp hG₀)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW₁ := nativeUVC3TopOneMarkedSource_marginal (r := r₁)
    L hL top h M ambient hh hambient v hv hev χ₁ φ₁ hφ₁ hb₁ u₁ j₁ P true
  have hW₂ := nativeUVC3TopOneMarkedSource_marginal (r := r₂)
    L hL top h M ambient hh hambient v hv hev χ₂ φ₂ hφ₂ hb₂ u₂ j₂ P false
  have H := referenceUV_pair_markedProduct_of_marginals W₁ W₂ p q hp hq a₁ a₂ h₁ h₂
    volume volume F' G' hF hG v' hv' C hB hW₁ hW₂
  exact H

/-- The fixed-degree exterior pairing of the restored product is
the product of the two marked exterior components, integrated against
the potential. Both independent incoming measures retain their atoms. -/
theorem nativeUVC3TopRestoredMarkedProduct_pair_exterior
    {r₁ r₂ q₁ q₂ f₁ f₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1)
    (u : Finset (Fin (2*d)))
    (j₁ : Fin f₁ ⊕ Fin (q₁+1)) (j₂ : Fin f₂ ⊕ Fin (q₂+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ₁' := Fin.addCases χ₁ (fun _ : Fin 1 => true)
    let χ₂' := Fin.addCases χ₂ (fun _ : Fin 1 => false)
    let W₁ := fun β => nativeUVC3TopFullCoefficient (r := r₁) L hL v top h M χ₁' β j₁
    let W₂ := fun β => nativeUVC3TopFullCoefficient (r := r₂) L hL v top h M χ₂' β j₂
    let F := nativeUVC3TopOneMarkedCumulant (r := r₁) L hL top h M ambient v χ₁ φ₁ P true
    let G := nativeUVC3TopOneMarkedCumulant (r := r₂) L hL top h M ambient v χ₂ φ₂ P false
    let E (f : ℕ) (A : Algebra d) :=
      ∑ i : {i : Finset (Fin (2*d)) // i.card = f}, (monomialBasis d).coord i.val A • (monomialBasis d) i.val
    let c₁ := ((r₁.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹
    let c₂ := ((r₂.factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹
    (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
      (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L w (W₁ β₁) (W₂ β₂)]) =
      c₁*c₂ * (monomialBasis d).coord u (∫ z : S × S, w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ F G E c₁ c₂
  letI outputAddGroup : IsTopologicalAddGroup (Algebra d) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  letI outputSMul : ContinuousSMul ℂ (Algebra d) := algebraContinuousSMul _
  letI outputRing : IsTopologicalRing (Algebra d) :=
    NonUnitalSeminormedRing.toIsTopologicalRing
  let A := Fin f₁ → Bool × Bool
  let D := Fin f₂ → Bool × Bool
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let I := {i : Finset (Fin (2*d)) // i.card = f₁}
  let J := {j : Finset (Fin (2*d)) // j.card = f₂}
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let V (z : X × Y) := w (p z.1-q z.2)
  let b := monomialBasis d
  let e (i : I) (j : J) := b.coord u (b i.val * b j.val)
  let a₁ (i : I) (β : A) (x : X) := b.coord i.val (referenceUV_exteriorMarkedWord β Q φ₁ x)
  let a₂ (j : J) (β : D) (x : Y) := b.coord j.val (referenceUV_exteriorMarkedWord β Q φ₂ x)
  let test (i : I) (j : J) (β₁ : A) (β₂ : D) (z : X × Y) :=
    V z * (a₁ i β₁ z.1 * a₂ j β₂ z.2)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let T := P.toContinuousLinearMap
    exact ⟨‖T‖*K, fun x => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have (β : A) : IsFiniteMeasure (W₁ β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ₁' β j₁
  have (β : D) : IsFiniteMeasure (W₂ β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ₂' β j₂
  have h₁ (i : I) (β : A) : (W₁ β).Integrable (a₁ i β) := by
    obtain ⟨i, hi⟩ := i
    subst f₁
    exact referenceUV_exteriorMarkedWord_coord_integrable i β Q hQ hQB φ₁
      (fun k => (hφ₁ k).measurable) hb₁ _
  have h₂ (j : J) (β : D) : (W₂ β).Integrable (a₂ j β) := by
    obtain ⟨j, hj⟩ := j
    subst f₂
    exact referenceUV_exteriorMarkedWord_coord_integrable j β Q hQ hQB φ₂
      (fun k => (hφ₂ k).measurable) hb₂ _
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hV : Measurable V := hw.measurable.comp ((hp.comp measurable_fst).sub (hq.comp measurable_snd))
  have hi (i : I) (j : J) (β₁ : A) (β₂ : D) : ((W₁ β₁).prod (W₂ β₂) B).Integrable (test i j β₁ β₂) := by
    apply (((h₁ i β₁).mul_prod (h₂ j β₂)).bdd_mul hV.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => hK (p z.1-q z.2) (Set.mem_univ _)))).prod_vectorMeasure
  have hpair (β₁ : A) (β₂ : D) :
      (∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
        (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L w (W₁ β₁) (W₂ β₂)]) =
      ∑ i : I, ∑ j : J, e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
    rw [referenceUV_restoredSourceProduct_pair_exterior L w hw _ _ u β₁ β₂ Q hQ hQB φ₁ φ₂
      (fun k => (hφ₁ k).measurable) (fun k => (hφ₂ k).measurable) hb₁ hb₂]
    have hEq (z : X × Y) :
        b.coord u (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
         w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂)))) =
         ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z := by
      rw [referenceUV_exteriorMarkedWord_mul_coord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv' (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x-y) =
          referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
        Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)
      rw [hv']
      dsimp only [e, test, V, p, q, a₁, a₂, b]
      ring
    change (∫ᵛ z : X × Y, b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))
        ∂[B; (W₁ β₁).prod (W₂ β₂) B]) = _
    rw [show (fun z : X × Y => b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))) =
      (fun z => ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z) from funext hEq]
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun i z =>
      ∑ j : J, e i j * test i j β₁ β₂ z) Finset.univ (fun i _ =>
      VectorMeasure.Integrable.fun_finsetSum _ (fun j _ => (hi i j β₁ β₂).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun j z =>
      e i j * test i j β₁ β₂ z) Finset.univ (fun j _ => (hi i j β₁ β₂).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => referenceUV_pair_const_mul _ _ (hi i j β₁ β₂) _
  have hcoord (i : I) (j : J) :
      (∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, w (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    subst f₁
    subst f₂
    exact nativeUVC3TopMarkedSourceProduct_pair_coords (r₁ := r₁) (r₂ := r₂)
      L hL top h M ambient hh hambient v hv hev w hw χ₁ χ₂ φ₁ φ₂ hφ₁ hφ₂ hb₁ hb₂ i j j₁ j₂ P
  simp_rw [hpair]
  calc
    _ = ∑ i : I, ∑ j : J, e i j *
        ∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ β₁ : A, ∑ i : I, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ j : J, ∑ β₂ : D,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [hcoord]
      have hF : Continuous F := nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v χ₁ φ₁ P true
      have hG : Continuous G := nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v χ₂ φ₂ P false
      let zterm (i : I) (j : J) (z : S × S) :=
        e i j * (w (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))))
      have hz (i : I) (j : J) : Continuous (zterm i j) := by
        exact continuous_const.mul (((hw.comp (continuous_fst.sub continuous_snd))).mul
          ((continuous_const.mul ((b.coord i.val).continuous_of_finiteDimensional.comp (hF.comp continuous_fst))).mul
            (continuous_const.mul ((b.coord j.val).continuous_of_finiteDimensional.comp (hG.comp continuous_snd)))))
      have hzi (i : I) (j : J) : Integrable (zterm i j) :=
        (hz i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [← integral_const_mul]
      change (∑ i : I, ∑ j : J, ∫ z, zterm i j z) = _
      have hxi (i : I) : (∑ j : J, ∫ z, zterm i j z) = ∫ z, ∑ j : J, zterm i j z :=
        (integral_finsetSum _ (fun j _ => hzi i j)).symm
      simp_rw [hxi]
      rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hzi i j))]
      let T := (b.coord u).toContinuousLinearMap
      have hE (f : ℕ) : Continuous (E f) :=
        continuous_finsetSum _ (fun i _ => (b.coord i.val).continuous_of_finiteDimensional.smul continuous_const)
      have hT : Integrable (fun z : S × S => w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
        exact ((hw.comp (continuous_fst.sub continuous_snd)).smul
          (((hE f₁).comp (hF.comp continuous_fst)).mul ((hE f₂).comp (hG.comp continuous_snd)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change _ = c₁*c₂ * T (∫ z : S × S, w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2)))
      refine Eq.trans ?_ (congrArg (c₁*c₂ * ·) (T.integral_comp_comm hT))
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      change (∑ i : I, ∑ j : J, zterm i j z) =
        c₁*c₂ * b.coord u (w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2)))
      simp only [E, map_smul, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
        mul_smul_comm, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      dsimp only [zterm, e]
      ring

end TiltedIsing.Impl.Reference

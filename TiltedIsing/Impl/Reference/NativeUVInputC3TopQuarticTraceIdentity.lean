-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticProduct
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumTrace
import all TiltedIsing.Impl.Reference.NativeUVInputC3BareIntegratedLog
import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledFourierUniqueness
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusShellIdentity
import Mathlib.Tactic

/-! # Signed quartic coupling identity for the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topOneMarkedCumulant_eq_zeroSource
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v
      (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) P ω z =
      topOneMarkedCumulant (r := r) L hL top h M ambient v P ω z := by
  classical
  let k := ambient
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M k
  let V := referenceDensityTorusInteraction L hL k 1 (referenceUV_potentialFourier L v)
  let χ : Fin (0+1) → Bool := fun i => Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω) i
  let φ : Fin (0+1) → ℝ × ℝ → ℂ := fun i => Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ)
    (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(0+1)) =>
    Measure.pi fun _ : ReferenceUVBareFinVertexSites r (0+1) i => m
  let W := fun i => referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL k v χ φ i x ∂μ i)
  let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL k ω z)
  let mark := (finSumFinEquiv (m := r) (n := 0+1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
  have hm : mark = Fin.last r := by apply Fin.ext; rfl
  have hW : Function.update W mark D = Fin.lastCases D
      (fun _ : Fin r => referenceUV_externalSubstitution P V) := by
    rw [hm]
    funext i
    refine Fin.lastCases (motive := fun i => Function.update W (Fin.last r) D i =
      Fin.lastCases D (fun _ : Fin r => referenceUV_externalSubstitution P V) i) ?_ ?_ i
    · rw [Function.update_self, Fin.lastCases_last]
    · intro j
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j)), Fin.lastCases_castSucc]
      have hj : Fin.castSucc j = (finSumFinEquiv (m := r) (n := 1)) (.inl j) := by
        apply Fin.ext
        rfl
      rw [hj]
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL k v hv hev χ φ j]
  change gaussianCovarianceJointCumulant C (Function.update W mark D) =
    gaussianCovarianceJointCumulant C (Fin.lastCases D (fun _ : Fin r => referenceUV_externalSubstitution P V))
  rw [hW]

/-- The transported quartic derivative pairs against the signed product of
the restored one-source quadratic coefficients on the same band. -/
theorem nativeUVC3TopFullQuartic_couplingDerivative_signed_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (u : Finset (Fin (2*d))) (hu : u.card = 4) (j' : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
    let χ := Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))
    let B := ContinuousLinearMap.mul ℝ ℂ
    let W (k : ℕ) (ω : Bool) (β : Fin 2 → Bool × Bool) :=
      nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => ω) β (.inr 0)
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[B; nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) β j']) =
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[B; referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j'))]) +
    ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
      ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ φ) x
        ∂[B; referenceUV_restoredSourceProduct L v (W k true β₁) (W (r-k) false β₂)] := by
  classical
  intro Q φ χ B W
  have H := nativeUVC3TopFullQuartic_couplingDerivative_pair
    r L hL top h M ambient hh hambient v hv hev P u hu j'
  dsimp only at H
  refine H.trans (congrArg (_ + ·) ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod := nativeUVC3TopRestoredMarkedProduct_pair_exterior
    (r₁ := k) (r₂ := r-k) L hL top h M ambient hh hambient v hv hev v hv
    (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool) φ φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    u (.inr 0 : Fin 2 ⊕ Fin 1) (.inr 0 : Fin 2 ⊕ Fin 1) P
  have hχ (ω : Bool) : Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω) =
      fun _ => ω := by
    funext i
    refine Fin.addCases (motive := fun j =>
      Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω) j = ω) ?_ ?_ i
    · exact fun j => Fin.elim0 j
    · intro j
      exact Fin.addCases_right j
  dsimp only at hprod
  have hF (n : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L) :
      nativeUVC3TopOneMarkedCumulant (r := n) L hL top h M ambient v
        (Fin.elim0 : Fin 0 → Bool) φ P ω z =
      topOneMarkedCumulant (r := n) L hL top h M ambient v P ω z :=
    topOneMarkedCumulant_eq_zeroSource n L hL top h M ambient v hv hev P ω z
  simp only [hχ, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, hF] at hprod
  exact hprod.symm

/-- The actual quartic coupling derivative is the sum of the
opposite-source trace and the exterior-projected product. Fourier
uniqueness is applied to the same lifted measures at every probe. -/
theorem nativeUVC3TopFullQuartic_couplingDerivative
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (hh : h ≤ (M+1 : ℕ))
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let χ : Fin 2 → Bool := fun i => Fin.addCases (motive := fun _ => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun j : Fin 2 => decide (j = 0)) i
    (↑(r+1) : ℂ) • nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M (Fin.elim0 : Fin 0 → Bool) α j =
      referenceUV_restoredLabeledSourceTrace L v
        (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)) +
      nativeUVC3TopFullQuarticProduct r L hL top h M v α j := by
  classical
  intro χ
  let b : Fin 0 → Bool := Fin.elim0
  let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
  let c : ℂ := ↑(r+1)
  let W (β : Fin 4 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b β j
  let U (β : Fin 4 → Bool × Bool) :=
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ β (referenceUV_keepSourcePair j)
  let τ (β : Fin 4 → Bool × Bool) := referenceUV_restoredLabeledSourceTrace L v (U β)
  let π (β : Fin 4 → Bool × Bool) := nativeUVC3TopFullQuarticProduct r L hL top h M v β j
  have hW β : IsFiniteMeasure (W β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M b β j
  have hU β : IsFiniteMeasure (U β).variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ β (referenceUV_keepSourcePair j)
  have ht β := by
    have := hU β
    exact referenceUV_restoredLabeledSourceTrace_finite_central L v hv (U β)
      (nativeUVC3TopFullCoefficient_ae_central (r := r) L hL v hv χ β top h M _)
  have hπ β := nativeUVC3TopFullQuarticProduct_finite_central r L hL top h M v hv β j
  have htperm β (p : Equiv.Perm (Fin 4)) :
      (τ β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 0))) =
        (p.sign : ℂ) • τ (β ∘ p) := by
    have := hU β
    have := hU (β ∘ p)
    exact referenceUV_restoredLabeledSourceTrace_map_permute L v hv (U β) (U (β ∘ p)) p
      (topFullCoefficient_map_fermionPerm L hL v top h M χ β _ p)
  have hπperm β (p : Equiv.Perm (Fin 4)) :
      (π β).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin 0))) = (p.sign : ℂ) • π (β ∘ p) :=
    nativeUVC3TopFullQuarticProduct_map_fermionPerm r L hL top h M v β j p
  have : IsFiniteMeasure (W α).variation := hW α
  have : IsFiniteMeasure (c • W α).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have : IsFiniteMeasure (τ α + π α).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  have hc : ∀ᵐ x ∂(c • W α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
    rw [VectorMeasure.variation_smul]
    exact Measure.ae_smul_measure (nativeUVC3TopFullCoefficient_ae_central (r := r+1)
      L hL v hv b α top h M j) _
  have ha : ∀ᵐ x ∂(τ α + π α).variation, ∀ i,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i :=
    ae_mono VectorMeasure.variation_add_le (ae_add_measure_iff.mpr ⟨(ht α).2, (hπ α).2⟩)
  change c • W α = τ α + π α
  apply referenceUV_torusLiftKernel_ext_of_retainedFourierTests L hL (M+1) α hc ha
  intro K hMK p k
  let G (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :=
    (∏ i, φ i (x (.inr i))) * ∏ i, Complex.exp (referenceDensityTorusRawFourierPhase L
      (p i).val (if (α i).2 then x (.inl i) else -x (.inl i)))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; c • W α]) =
    ∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; τ α + π α]
  let u : Finset (Fin (2*2)) := Finset.univ
  have hu : u.card = 4 := by simp [u]
  let e := fun i => (Pi.basisFun ℂ (Fin (2*2))) (u.orderEmbOfFin rfl i)
  let P := referenceUV_fourierTestMap L hL K α p e
  let T := fun (β : Fin 4 → Bool × Bool) => referenceUV_exteriorCoefficientTest u β
    (fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL K a.1 a.2 x)) φ
  have hbare := nativeUVC3TopFullQuartic_couplingDerivative_signed_pair r L hL top h M K hh hMK v hv hev P u hu j
  have hproduct := nativeUVC3TopFullQuarticProduct_pair r L hL top h M K v hv P u j
  have h1 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u W hW
    (fun β σ => topFullCoefficient_map_fermionPerm L hL v top h M b β j σ) α p
  have h2 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u τ (fun β => (ht β).1) htperm α p
  have h3 := referenceUV_alternatingFamily_pair_fourier L hL K φ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u π (fun β => (hπ β).1) hπperm α p
  let B := ContinuousLinearMap.mul ℝ ℂ
  have H : c * (∑ β, ∫ᵛ x, T β x ∂[B; W β]) =
      (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) + (∑ β, ∫ᵛ x, T β x ∂[B; π β]) := by
    dsimp only at hbare hproduct
    rw [← hproduct] at hbare
    exact hbare
  let a : ℂ := ↑u.card.factorial
  change (∑ β, ∫ᵛ x, T β x ∂[B; W β]) = a * ∫ᵛ x, G x ∂[B; W α] at h1
  change (∑ β, ∫ᵛ x, T β x ∂[B; τ β]) = a * ∫ᵛ x, G x ∂[B; τ α] at h2
  change (∑ β, ∫ᵛ x, T β x ∂[B; π β]) = a * ∫ᵛ x, G x ∂[B; π α] at h3
  rw [h1, h2, h3, mul_left_comm c, ← mul_add] at H
  have hfac : a ≠ 0 := by
    change (u.card.factorial : ℂ) ≠ 0
    exact_mod_cast Nat.factorial_ne_zero u.card
  have H' := mul_left_cancel₀ hfac H
  have hG : Measurable G := by
    unfold G
    apply Measurable.mul (Finset.measurable_prod _ fun i _ => Fin.elim0 i)
    apply Finset.measurable_prod
    intro i _
    have hf : Continuous (referenceDensityTorusRawFourierPhase L (p i).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    split_ifs
    · exact Complex.continuous_exp.measurable.comp (hf.measurable.comp (measurable_pi_apply _))
    · exact Complex.continuous_exp.measurable.comp (hf.measurable.comp (measurable_pi_apply _).neg)
  have hbound (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) : ‖G x‖ ≤ 1 := by
    unfold G
    simp [norm_prod, Complex.norm_exp, referenceDensityTorusRawFourierPhase,
      Complex.mul_re]
  have hIG (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] : μ.Integrable G :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  have : IsFiniteMeasure (τ α).variation := (ht α).1
  have : IsFiniteMeasure (π α).variation := (hπ α).1
  have hreal : c = (((r+1 : ℕ) : ℝ) : ℂ) := by simp [c]
  rw [hreal, referenceUV_pair_real_smul_vectorMeasure, ← hreal,
    VectorMeasure.integral_add_vectorMeasure (hIG _) (hIG _)]
  exact H'

end TiltedIsing.Impl.Reference
